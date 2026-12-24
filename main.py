# -*- coding: utf-8 -*-
import io
import json
import math
import os
import random
import re
import subprocess
import threading
import time
from datetime import datetime

import chess
import chess.pgn
from kivy.app import App
from kivy.clock import Clock, mainthread
from kivy.core.clipboard import Clipboard
from kivy.core.window import Window
from kivy.graphics import Color, Ellipse, Line, Rectangle, RoundedRectangle, Triangle
from kivy.metrics import dp
from kivy.uix.boxlayout import BoxLayout
from kivy.uix.button import Button
from kivy.uix.checkbox import CheckBox
from kivy.uix.gridlayout import GridLayout
from kivy.uix.label import Label
from kivy.uix.modalview import ModalView
from kivy.uix.scrollview import ScrollView
from kivy.uix.slider import Slider
from kivy.uix.spinner import Spinner
from kivy.uix.textinput import TextInput
from kivy.uix.widget import Widget
from kivy.utils import get_color_from_hex as hexc

# ───────────── 常數與主題 ─────────────
FONT = "cjk.ttf" if os.path.exists("cjk.ttf") else "Roboto"
BG, CARD, CARD2, KEY, FG, MUTED = "#1e1e2e", "#282a36", "#323544", "#44475a", "#f8f8f2", "#6272a4"
ACCENT, GREEN, ORANGE, RED, PURPLE, PINK = "#8be9fd", "#50fa7b", "#ffb86c", "#ff5555", "#bd93f9", "#ff79c6"

HUMAN, ENGINE = "human", "engine"
THEMES = {
    "經典藍綠": ("#EAE9D2", "#4B7399"),
    "綠色賽場": ("#EEEED2", "#769656"),
    "木紋": ("#F0D9B5", "#B58863"),
    "灰黑": ("#DDDDDD", "#777777"),
    "粉彩": ("#F7E1E8", "#C48BA8"),
}
DEFAULT_THEME = THEMES["經典藍綠"]

MATE_CP = 10000
MAT_V = {chess.PAWN: 1, chess.KNIGHT: 3, chess.BISHOP: 3, chess.ROOK: 5, chess.QUEEN: 9, chess.KING: 0}
SEE_V = {chess.PAWN: 1, chess.KNIGHT: 3, chess.BISHOP: 3, chess.ROOK: 5, chess.QUEEN: 9, chess.KING: 100}
PIECE_ZH = {
    chess.KING: "國王", chess.QUEEN: "皇后", chess.ROOK: "城堡",
    chess.BISHOP: "主教", chess.KNIGHT: "騎士", chess.PAWN: "士兵",
}
JUDGE = {
    "brilliant": ("!!", "妙手", "#1baca6", "[!!]"),
    "great":     ("!", "好棋", "#749bbf", "[!]"),
    "best":      ("★", "最佳著", "#96bc4b", "[★]"),
    "good":      ("", "不錯", "#8fa88f", "[OK]"),
    "inacc":     ("?!", "不精確", "#f7c631", "[?!]"),
    "mistake":   ("?", "失誤", "#e58f2a", "[?]"),
    "blunder":   ("??", "嚴重失誤", "#ca3431", "[??]"),
}
CHAL_TYPES = {
    "將死挑戰（強制將死）": "mate",
    "將軍挑戰（關鍵將軍）": "check",
    "戰術挑戰（唯一好步）": "best",
}
RULES = {"king_win": False}


# ───────────── 純邏輯 / 評價系統（還原自 battle.py） ─────────────
def get_sf_elo(lvl):
    return int(1320 + lvl * 93.5)


def see_gain(board, a_sq, v_sq):
    pa, pv = board.piece_at(a_sq), board.piece_at(v_sq)
    if not pa or not pv:
        return 0
    att = sorted(SEE_V[board.piece_at(x).piece_type] for x in board.attackers(pa.color, v_sq) if x != a_sq)
    dfn = sorted(SEE_V[board.piece_at(x).piece_type] for x in board.attackers(pv.color, v_sq))
    gain, on_sq, turn_def = [SEE_V[pv.piece_type]], SEE_V[pa.piece_type], True
    while True:
        lst = dfn if turn_def else att
        if not lst:
            break
        nxt = lst.pop(0)
        gain.append(on_sq - gain[-1])
        on_sq, turn_def = nxt, not turn_def
    while len(gain) > 1:
        gain[-2] = -max(-gain[-2], gain[-1])
        gain.pop()
    return gain[0]


def win_pct(cp):
    cp = max(-MATE_CP, min(MATE_CP, cp))
    return 50 + 50 * (2 / (1 + math.exp(-0.00368208 * cp)) - 1)


def move_accuracy(loss):
    return max(0.0, min(100.0, 103.1668 * math.exp(-0.04354 * loss) - 3.1669))


def state_zh(w):
    return "大優" if w >= 75 else "略優" if w >= 58 else "均勢" if w >= 42 else "略劣" if w >= 25 else "大劣"


def eval_text(cp):
    if cp is None:
        return "--", 0.5
    if abs(cp) >= MATE_CP - 200:
        n = MATE_CP - abs(cp)
        if n <= 0:
            return ("1-0" if cp > 0 else "0-1"), (1.0 if cp > 0 else 0.0)
        return (f"#{n}" if cp > 0 else f"#-{n}"), (1.0 if cp > 0 else 0.0)
    return f"{cp / 100:+.1f}", 0.5 + max(-800, min(800, cp)) / 1600.0


def material(board, color):
    return sum(MAT_V[p.piece_type] * (1 if p.color == color else -1) for p in board.piece_map().values())


def king_grab_moves(board):
    ek = board.king(not board.turn)
    if ek is None:
        return []
    out = []
    for a in board.attackers(board.turn, ek):
        mv = chess.Move(a, ek)
        p = board.piece_at(a)
        if p and p.piece_type == chess.PAWN and chess.square_rank(ek) in (0, 7):
            mv.promotion = chess.QUEEN
        out.append(mv)
    return out


def is_king_grab(board, move):
    p = board.piece_at(move.to_square)
    q = board.piece_at(move.from_square)
    return bool(
        p and q and p.piece_type == chess.KING and p.color != board.turn
        and q.color == board.turn and board.is_pseudo_legal(move)
    )


def game_over_reason(board):
    if board.king(chess.WHITE) is None or board.king(chess.BLACK) is None:
        return "有一方的國王被吃掉"
    if RULES["king_win"] and king_grab_moves(board):
        return None
    if board.is_checkmate():
        return "將死"
    if board.is_stalemate():
        return "逼和"
    if board.is_insufficient_material():
        return "子力不足"
    if board.is_seventyfive_moves():
        return "七十五步規則"
    if board.is_fivefold_repetition():
        return "五次重複局面"
    if board.is_game_over():
        return "對局結束"
    return None


def game_over(board):
    return game_over_reason(board) is not None


def game_result(board, claim=True):
    wk, bk = board.king(chess.WHITE), board.king(chess.BLACK)
    if wk is None and bk is not None:
        return "0-1"
    if bk is None and wk is not None:
        return "1-0"
    if wk is None and bk is None:
        return "1/2-1/2"
    return board.result(claim_draw=claim)


def has_illegal(board):
    try:
        tmp = board.root()
        for m in board.move_stack:
            if m not in tmp.legal_moves:
                return True
            tmp.push(m)
    except Exception:
        return True
    return False


def sacrifice_amount(board_before, move, after_pv):
    mover = board_before.turn
    m0 = material(board_before, mover)
    b = board_before.copy()
    b.push(move)
    L = min(len(after_pv), 4)
    if L % 2:
        L -= 1
    for mv in after_pv[:L]:
        if mv in b.legal_moves:
            b.push(mv)
        else:
            break
    return m0 - material(b, mover)


def _is_recapture(board_before, move):
    if not board_before.move_stack:
        return False
    tmp = board_before.copy()
    prev = tmp.pop()
    return tmp.is_capture(prev) and prev.to_square == move.to_square


def _hanging_after(board_after, mover):
    opp = not mover
    if board_after.turn != opp:
        return []
    caps = {}
    for m in board_after.legal_moves:
        if board_after.is_capture(m) and not board_after.is_en_passant(m):
            caps.setdefault(m.to_square, []).append(m)
    out = []
    for sq, ms in caps.items():
        p = board_after.piece_at(sq)
        if not p or p.color != mover or p.piece_type in (chess.KING, chess.PAWN):
            continue
        defended = bool(board_after.attackers(mover, sq))
        cheapest = min(
            99 if board_after.piece_type_at(m.from_square) == chess.KING
            else MAT_V[board_after.piece_type_at(m.from_square)] for m in ms
        )
        if (not defended) or cheapest < MAT_V[p.piece_type]:
            out.append((MAT_V[p.piece_type], sq, not defended))
    out.sort(reverse=True)
    return out


def explain_bad(board_before, move, before, after, sgn, best_san, sac):
    mover = board_before.turn
    best = before["best"]
    cp_b, cp_a = sgn * before["cp"], sgn * after["cp"]
    out = []
    if cp_a <= -(MATE_CP - 200):
        n = MATE_CP - abs(cp_a)
        out.append("這步之後對方會將死你" if n <= 0 else f"對方 {n} 步內將死")
    elif cp_b >= MATE_CP - 200 and cp_a < MATE_CP - 200:
        n = MATE_CP - cp_b
        out.append(f"錯過 {n} 步將死（{best_san}）")
    b2 = board_before.copy()
    b2.push(move)
    pv = after["pv"]
    said_sq = set()
    if len(out) < 2 and pv and sac >= 2:
        txt = f"後續交換淨虧約 {sac} 分"
        if pv[0] in b2.legal_moves and b2.is_capture(pv[0]):
            victim = b2.piece_at(pv[0].to_square)
            if victim:
                said_sq.add(pv[0].to_square)
                txt = f"對方可 {b2.san(pv[0])} 吃{PIECE_ZH[victim.piece_type]}，" + txt
        out.append(txt)
    if len(out) < 2:
        for _v, sq, naked in _hanging_after(b2, mover):
            if sq in said_sq:
                continue
            pc = PIECE_ZH[b2.piece_at(sq).piece_type]
            where = chess.square_name(sq)
            out.append(f"{pc}（{where}）沒保護會被吃" if naked else f"{pc}（{where}）會被更小子吃掉")
            break
    if len(out) < 2 and best and best != move and board_before.is_capture(best):
        v = board_before.piece_at(best.to_square)
        if v:
            naked = not board_before.attackers(not mover, best.to_square)
            if MAT_V[v.piece_type] >= 3 or (naked and MAT_V[v.piece_type] >= 1):
                out.append(f"錯過 {best_san} 吃{PIECE_ZH[v.piece_type]}" + ("（無保護）" if naked else ""))
    if not out:
        s0, s1 = state_zh(win_pct(cp_b)), state_zh(win_pct(cp_a))
        out.append(f"局面從{s0}變為{s1}" if s0 != s1 else "優勢縮水，有更精準的下法")
    return "；".join(out[:2])


def judge_move(board_before, move, before, after, deep_fn=None, deep_depth=0):
    mover = board_before.turn
    sgn = 1 if mover == chess.WHITE else -1
    w0, w1 = win_pct(sgn * before["cp"]), win_pct(sgn * after["cp"])
    best = before["best"]
    played_best = (best == move)
    loss = 0.0 if played_best else max(0.0, w0 - w1)
    san = board_before.san(move)
    best_san = board_before.san(best) if best else san
    if loss >= 15:
        key = "blunder"
    elif loss >= 10:
        key = "mistake"
    elif loss >= 5:
        key = "inacc"
    elif played_best:
        key = "best"
    else:
        key = "good"
    gap = None
    if before.get("second") is not None:
        gap = w0 - win_pct(sgn * before["second"])
    sac = sacrifice_amount(board_before, move, after["pv"])
    deep_used = 0
    if key in ("best", "good") and loss <= 3 and sac >= 2 and w0 < 90 and w1 >= 40 and deep_fn:
        bd, ad = deep_fn()
        w0d, w1d = win_pct(sgn * bd["cp"]), win_pct(sgn * ad["cp"])
        lossd = 0.0 if bd["best"] == move else max(0.0, w0d - w1d)
        sacd = sacrifice_amount(board_before, move, ad["pv"])
        if lossd <= 3 and sacd >= 2 and w0d < 90 and w1d >= 40:
            key, sac, deep_used = "brilliant", sacd, deep_depth
            w0, w1, loss = w0d, w1d, lossd
    if key == "best" and gap is not None and gap >= 12 and not _is_recapture(board_before, move):
        key = "great"
    sym, name, color, icon = JUDGE[key]
    reason = ""
    if key == "brilliant":
        text = f"{icon} {name} {sym} {san}：高明棄子（讓出約{sac}分，深度{deep_used}驗證），局面仍{state_zh(w1)}"
    elif key == "great":
        text = f"{icon} {name} {sym} {san}：關鍵好棋！次佳著勝率掉約{gap:.0f}%"
    elif key == "best":
        text = f"{icon} {name} {san}：引擎認可的最佳走法"
    elif key == "good":
        text = f"{icon} {san}：不錯（與最佳 {best_san} 差約{loss:.0f}%）"
    else:
        reason = explain_bad(board_before, move, before, after, sgn, best_san, sac)
        text = f"{icon} {name} {sym} {san}：{reason}。較佳：{best_san}（掉{loss:.0f}%）"
    return {
        "key": key, "san": san, "best_san": best_san, "loss": loss, "w0": w0, "w1": w1,
        "sac": sac, "gap": gap, "text": text, "sym": sym, "color": color,
        "to": move.to_square, "deep": deep_used, "reason": reason, "white": mover == chess.WHITE,
    }


def parse_typed(board, text):
    t = text.strip().rstrip("+#!?")
    t = re.sub(r"(?i)^0-0-0$|^o-o-o$", "O-O-O", t)
    t = re.sub(r"(?i)^0-0$|^o-o$", "O-O", t)
    t = re.sub(r"=([a-zA-Z])", lambda m: "=" + m.group(1).upper(), t)
    if not t:
        return None
    cands = []
    for c in (t, t[0].upper() + t[1:], t.lower(), t.lower()[0].upper() + t.lower()[1:]):
        if c not in cands:
            cands.append(c)
    for c in cands:
        try:
            return board.parse_san(c)
        except ValueError:
            pass
    for u in (t.lower(), t.lower() + "q"):
        try:
            mv = board.parse_uci(u)
            if mv in board.legal_moves:
                return mv
        except ValueError:
            pass
    return None


def parse_free(board, text, allow_king=False):
    t = text.strip().lower().replace("-", "").replace(" ", "")
    m = re.fullmatch(r"([a-h][1-8])([a-h][1-8])([qrbn]?)", t)
    if not m:
        return None
    f, to = chess.parse_square(m.group(1)), chess.parse_square(m.group(2))
    p, q = board.piece_at(f), board.piece_at(to)
    if not p or p.color != board.turn or f == to or (q and q.color == board.turn):
        return None
    if q and q.piece_type == chess.KING and not allow_king:
        return None
    promo = None
    if p.piece_type == chess.PAWN and chess.square_rank(to) in (0, 7):
        promo = {"q": chess.QUEEN, "r": chess.ROOK, "b": chess.BISHOP, "n": chess.KNIGHT}[m.group(3) or "q"]
    return chess.Move(f, to, promo)


def parse_game_text(text):
    t = re.sub(r"\[[^\]]*\]", " ", text)
    t = re.sub(r"\{[^}]*\}", " ", t)
    t = re.sub(r";[^\n]*", " ", t)
    while True:
        n = re.sub(r"\([^()]*\)", " ", t)
        if n == t:
            break
        t = n
    t = re.sub(r"\$\d+", " ", t)
    t = re.sub(r"(?<![A-Za-z0-9=\-])\d+\s*\.+", " ", t)
    toks = [x.strip(".,;:") for x in t.split()]
    toks = [x for x in toks if x and x not in ("1-0", "0-1", "1/2-1/2", "*")]
    if not toks:
        return None, "沒有讀到任何棋步"
    board = chess.Board()
    for i, tok in enumerate(toks):
        mv = parse_typed(board, tok)
        if mv is None:
            return None, f"第 {i // 2 + 1} 手「{tok}」不是合法步"
        board.push(mv)
    return board, None


# ───────────── Stockfish UCI 引擎封裝 ─────────────
class StockfishEngine:
    def __init__(self):
        path = self._find_binary()
        self.p = subprocess.Popen(
            [path], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
            text=True, bufsize=1, stderr=subprocess.DEVNULL
        )
        self.lock = threading.Lock()
        self._send("uci")
        self._wait_for("uciok")
        self._send("isready")
        self._wait_for("readyok")

    @staticmethod
    def _find_binary():
        try:
            from jnius import autoclass
            act = autoclass("org.kivy.android.PythonActivity").mActivity
            p = os.path.join(act.getApplicationInfo().nativeLibraryDir, "libstockfish.so")
            if os.path.exists(p):
                return p
        except Exception:
            pass
        for cand in ("libs/arm64/libstockfish.so", "stockfish", "stockfish.exe"):
            if os.path.exists(cand):
                return cand
        raise RuntimeError("找不到 Stockfish 執行檔")

    def _send(self, cmd):
        self.p.stdin.write(cmd + "\n")
        self.p.stdin.flush()

    def _wait_for(self, key):
        for line in self.p.stdout:
            if line.strip().startswith(key):
                return line.strip()
        raise RuntimeError("引擎已中斷")

    def play(self, fen, skill=0, movetime_ms=250):
        with self.lock:
            self._send(f"setoption name MultiPV value 1")
            self._send(f"setoption name Skill Level value {int(skill)}")
            self._send(f"position fen {fen}")
            self._send(f"go movetime {max(50, int(movetime_ms))}")
            for line in self.p.stdout:
                if line.startswith("bestmove"):
                    parts = line.split()
                    return parts[1] if len(parts) > 1 and parts[1] != "(none)" else None
        return None

    def analyse(self, fen, multipv=1, depth=None, movetime_ms=None, root_moves=None):
        with self.lock:
            self._send(f"setoption name Skill Level value 20")
            self._send(f"setoption name MultiPV value {max(1, int(multipv))}")
            self._send(f"position fen {fen}")
            go = ["go"]
            if depth is not None:
                go += ["depth", str(int(depth))]
            elif movetime_ms is not None:
                go += ["movetime", str(max(50, int(movetime_ms)))]
            else:
                go += ["depth", "10"]
            if root_moves:
                go += ["searchmoves"] + list(root_moves)
            self._send(" ".join(go))

            board = chess.Board(fen)
            turn_white = board.turn == chess.WHITE
            results = {}
            for line in self.p.stdout:
                if line.startswith("info ") and " pv " in line and " score " in line:
                    t = line.split()
                    try:
                        mpv = int(t[t.index("multipv") + 1]) if "multipv" in t else 1
                        si = t.index("score")
                        stype, sval = t[si + 1], int(t[si + 2])
                        if stype == "mate":
                            cp_pov = (MATE_CP - abs(sval)) if sval > 0 else -(MATE_CP - abs(sval))
                            mate_pov = sval
                        else:
                            cp_pov = sval
                            mate_pov = None
                        cp_white = cp_pov if turn_white else -cp_pov
                        pi = t.index("pv")
                        pv = [chess.Move.from_uci(u) for u in t[pi + 1:]]
                        if pv:
                            results[mpv] = {
                                "cp_pov": cp_pov,
                                "cp_white": cp_white,
                                "mate_pov": mate_pov,
                                "pv": pv,
                                "uci": pv[0].uci(),
                            }
                    except Exception:
                        pass
                elif line.startswith("bestmove"):
                    break
            return [results[k] for k in sorted(results)]

    def analyse_pos(self, board, depth=12):
        if board.is_checkmate():
            return {"cp": -MATE_CP if board.turn else MATE_CP, "best": None, "pv": [], "second": None, "depth": 0}
        if board.is_game_over():
            return {"cp": 0, "best": None, "pv": [], "second": None, "depth": 0}
        infos = self.analyse(board.fen(), multipv=2, depth=depth)
        if not infos:
            return {"cp": 0, "best": None, "pv": [], "second": None, "depth": depth}
        top = infos[0]
        return {
            "cp": top["cp_white"],
            "best": top["pv"][0],
            "pv": top["pv"],
            "second": infos[1]["cp_white"] if len(infos) > 1 else None,
            "depth": depth,
        }

    def set_resources(self, threads=4, hash_mb=128):
        with self.lock:
            self._send(f"setoption name Threads value {max(1, int(threads))}")
            self._send(f"setoption name Hash value {max(16, int(hash_mb))}")
            self._send("isready")
            self._wait_for("readyok")

    def close(self):
        try:
            self._send("quit")
            self.p.terminate()
        except Exception:
            pass


# ───────────── UI 小工具 ─────────────
def paint_bg(widget, color, radius=8):
    with widget.canvas.before:
        c = Color(*hexc(color))
        r = RoundedRectangle(radius=[dp(radius)])
    widget.bind(pos=lambda w, v: setattr(r, "pos", v), size=lambda w, v: setattr(r, "size", v))
    return c, r


def mk_btn(text, fn=None, color=KEY, fg=FG, font_size="12sp", **kw):
    b = Button(
        text=text, font_name=FONT, font_size=font_size,
        background_normal="", background_down="",
        background_color=(0, 0, 0, 0), color=hexc(fg), **kw
    )
    b._bg_color, _ = paint_bg(b, color)
    if fn:
        b.bind(on_release=lambda _: fn())
    return b


def set_btn_color(btn, color, fg=FG):
    if hasattr(btn, "_bg_color"):
        btn._bg_color.rgba = hexc(color)
    btn.color = hexc(fg)


def mk_lbl(text="", color=FG, font_size="13sp", **kw):
    return Label(text=text, font_name=FONT, color=hexc(color), font_size=font_size, **kw)


def make_modal(title, height_ratio=0.88):
    mv = ModalView(size_hint=(0.96, height_ratio), background_color=(0, 0, 0, 0.72), auto_dismiss=False)
    box = BoxLayout(orientation="vertical", padding=dp(10), spacing=dp(6))
    paint_bg(box, BG, radius=12)
    hdr = BoxLayout(size_hint_y=None, height=dp(40), spacing=dp(6))
    hdr.add_widget(mk_lbl(title, ACCENT, "15sp", bold=True, halign="left"))
    close_top = mk_btn("關閉", mv.dismiss, RED, FG, "12sp", size_hint_x=None, width=dp(68))
    hdr.add_widget(close_top)
    box.add_widget(hdr)
    body = BoxLayout(orientation="vertical", spacing=dp(6))
    box.add_widget(body)
    back_btn = mk_btn("← 返回", mv.dismiss, KEY, FG, "13sp", size_hint_y=None, height=dp(42))
    box.add_widget(back_btn)
    mv.add_widget(box)
    return mv, body


# ───────────── 棋盤元件 ─────────────
class BoardView(Widget):
    def __init__(self, get_state, on_tap, **kw):
        super().__init__(**kw)
        self.get_state = get_state
        self.on_tap = on_tap
        self._draw_trigger = Clock.create_trigger(lambda *_: self._do_draw(), 0)
        self.bind(pos=self._draw_trigger, size=self._draw_trigger)

    def draw(self):
        self._draw_trigger()

    def geometry(self):
        s = min(self.width, self.height) / 8.0
        return s, self.center_x - 4 * s, self.center_y - 4 * s

    def sq_center(self, sq, flip, s, x0, y0):
        f, r = chess.square_file(sq), chess.square_rank(sq)
        x = x0 + s * (7 - f if flip else f) + s * 0.5
        y = y0 + s * (7 - r if flip else r) + s * 0.5
        return x, y

    def _draw_arrow(self, x1, y1, x2, y2, color_hex, width_dp, head_dp):
        dx, dy = x2 - x1, y2 - y1
        L = math.hypot(dx, dy) or 1
        ux, uy = dx / L, dy / L
        px, py = -uy, ux
        head = dp(head_dp)
        start_x, start_y = x1 + ux * dp(6), y1 + uy * dp(6)
        end_x, end_y = x2 - ux * (head * 0.65), y2 - uy * (head * 0.65)
        Color(*hexc(color_hex))
        Line(points=[start_x, start_y, end_x, end_y], width=dp(width_dp), cap="round")
        tip_x, tip_y = x2, y2
        left_x, left_y = end_x + px * head * 0.52, end_y + py * head * 0.52
        right_x, right_y = end_x - px * head * 0.52, end_y - py * head * 0.52
        Triangle(points=[tip_x, tip_y, left_x, left_y, right_x, right_y])

    def _do_draw(self):
        st = self.get_state()
        board = st["board"]
        flip = st["flip"]
        last = st.get("last")
        sel = st.get("sel")
        targets = st.get("targets", set())
        light, dark = st.get("light", DEFAULT_THEME[0]), st.get("dark", DEFAULT_THEME[1])
        badge = st.get("badge")
        th_arrows = st.get("th_arrows", [])
        watch = st.get("watch", {})
        hint_items = st.get("hint_items", [])
        hide_fn = st.get("hide_fn")

        s, x0, y0 = self.geometry()
        mate = board.is_checkmate()
        chk = (not mate) and board.is_check()
        ksq = board.king(board.turn) if (mate or chk) else None

        self.canvas.clear()
        with self.canvas:
            for sq in chess.SQUARES:
                f, r = chess.square_file(sq), chess.square_rank(sq)
                x = x0 + s * (7 - f if flip else f)
                y = y0 + s * (7 - r if flip else r)
                par = (f + r) % 2
                col = light if par else dark
                if last and sq in (last.from_square, last.to_square):
                    col = "#CDD26A" if par else "#AAA23A"
                if sq == sel:
                    col = "#769656"
                if sq == ksq:
                    col = "#ff2b2b" if mate else "#ff9800"
                Color(*hexc(col))
                Rectangle(pos=(x, y), size=(s, s))

                if sq in watch:
                    Color(*hexc(PINK))
                    Line(rectangle=(x + 2, y + 2, s - 4, s - 4), width=dp(2.5))

                p = board.piece_at(sq)
                if p and not (hide_fn and hide_fn(p)):
                    name = ("w" if p.color else "b") + p.symbol().upper()
                    img_path = f"pieces/{name}.png"
                    if os.path.exists(img_path):
                        Color(1, 1, 1, 1)
                        Rectangle(source=img_path, pos=(x, y), size=(s, s))

                if sq in targets:
                    Color(0.2, 0.9, 0.45, 0.55)
                    Ellipse(pos=(x + s * 0.35, y + s * 0.35), size=(s * 0.3, s * 0.3))

                if badge and sq == badge["sq"] and badge.get("sym"):
                    bx, by = x + s - dp(10), y + s - dp(10)
                    Color(*hexc(badge["color"]))
                    Ellipse(pos=(bx - dp(10), by - dp(10)), size=(dp(20), dp(20)))
                    Color(1, 1, 1, 1)
                    Line(circle=(bx, by, dp(10)), width=1)

            for a, v, col in th_arrows:
                x1, y1 = self.sq_center(a, flip, s, x0, y0)
                x2, y2 = self.sq_center(v, flip, s, x0, y0)
                self._draw_arrow(x1, y1, x2, y2, col, 3.2, 12)

            widths = [5.8, 3.2, 2.0]
            heads = [16, 12, 9]
            colors = ["#c678ff", "#9b6bcc", "#7952a3"]
            for i in reversed(range(min(3, len(hint_items)))):
                a, v = hint_items[i][0], hint_items[i][1]
                x1, y1 = self.sq_center(a, flip, s, x0, y0)
                x2, y2 = self.sq_center(v, flip, s, x0, y0)
                self._draw_arrow(x1, y1, x2, y2, colors[i], widths[i], heads[i])

    def on_touch_down(self, touch):
        s, x0, y0 = self.geometry()
        if s <= 0:
            return False
        f = int((touch.x - x0) // s)
        r = int((touch.y - y0) // s)
        if 0 <= f < 8 and 0 <= r < 8:
            if self.get_state()["flip"]:
                f, r = 7 - f, 7 - r
            self.on_tap(chess.square(f, r))
            return True
        return False


class EvalGraph(Widget):
    def __init__(self, **kw):
        super().__init__(**kw)
        self.infos = []
        self.res = []
        self.cur = 0
        self.on_pick = None
        self.bind(pos=lambda *_: self.draw(), size=lambda *_: self.draw())

    def draw(self):
        self.canvas.clear()
        w, h = self.width, self.height
        x0, y0 = self.x, self.y
        with self.canvas:
            Color(*hexc(BG))
            Rectangle(pos=self.pos, size=self.size)
            Color(*hexc(KEY))
            Line(points=[x0, y0 + h / 2, x0 + w, y0 + h / 2], width=1)
            n = max(1, len(self.infos) - 1)
            if len(self.infos) >= 2:
                pts = []
                for i, inf in enumerate(self.infos):
                    x = x0 + i * w / n
                    cp = max(-800, min(800, inf["cp"]))
                    y = y0 + h / 2 + cp / 800 * (h / 2 - dp(4))
                    pts += [x, y]
                Color(*hexc(ACCENT))
                Line(points=pts, width=dp(1.8))
                for j, r in enumerate(self.res):
                    if r["key"] in ("brilliant", "great", "mistake", "blunder"):
                        px = x0 + (j + 1) * w / n
                        cp = max(-800, min(800, self.infos[j + 1]["cp"]))
                        py = y0 + h / 2 + cp / 800 * (h / 2 - dp(4))
                        Color(*hexc(r["color"]))
                        Ellipse(pos=(px - dp(3.5), py - dp(3.5)), size=(dp(7), dp(7)))
                cx = x0 + self.cur * w / n
                Color(*hexc(RED))
                Line(points=[cx, y0, cx, y0 + h], width=dp(1.5))

    def on_touch_down(self, touch):
        if self.collide_point(*touch.pos) and self.infos and self.on_pick:
            n = max(1, len(self.infos) - 1)
            idx = int(round((touch.x - self.x) / max(1, self.width) * n))
            self.on_pick(max(0, min(n, idx)))
            return True
        return False


# ───────────── 主程式 ─────────────
class ChessRoot(BoxLayout):
    def __init__(self, data_dir, **kw):
        super().__init__(orientation="vertical", padding=[dp(6), dp(28), dp(6), dp(8)], spacing=dp(5), **kw)
        self.data_dir = data_dir
        os.makedirs(data_dir, exist_ok=True)
        self.settings_file = os.path.join(data_dir, "settings.json")
        self.records_file = os.path.join(data_dir, "records.json")
        self.games_file = os.path.join(data_dir, "games.json")

        self.lock = threading.RLock()
        self.board = chess.Board()
        self.view_ply = None
        self.last_move = None
        self.sel = None
        self.targets = set()
        self.ctrl = {chess.WHITE: HUMAN, chess.BLACK: ENGINE}
        self.sf_lvl = {chess.WHITE: 0, chess.BLACK: 0}
        self.sf_ms = 350
        self.delay = 0.3
        self.running = False
        self.paused = False
        self.gid = 0
        self.flip_manual = False
        self.cur_saved = False

        self.hint_on = False
        self.hint_busy = False
        self.hint_data = None
        self.th_on = False
        self.th_multi = False
        self.watch = {}
        self.peek = False
        self.peek_count = 0
        self.live_badge = None
        self.eval_txt = "0.0"
        self.white_ratio = 0.5
        self.pos_cache = {}
        self.review_cache = {}
        self.legal_scores = {"fen": None, "map": {}, "busy": False}

        self.load_settings()
        self.data = self.load_records()
        self.games = self.load_games()
        self.engine = None
        try:
            self.engine = StockfishEngine()
        except Exception as e:
            self.eng_err = str(e)
        else:
            self.eng_err = ""
            self.engine.set_resources(self.sf_threads, self.sf_hash)

        self._build_ui()
        self.refresh_all()

    def load_settings(self):
        cfg = {}
        try:
            with open(self.settings_file, "r", encoding="utf-8") as f:
                cfg = json.load(f)
        except Exception:
            pass
        self.light = cfg.get("light", DEFAULT_THEME[0])
        self.dark = cfg.get("dark", DEFAULT_THEME[1])
        self.live_on = bool(cfg.get("live_on", True))
        self.live_scope = cfg.get("live_scope", "human")
        self.an_depth = max(8, min(18, int(cfg.get("an_depth", 11))))
        self.an_deep = max(12, min(22, int(cfg.get("an_deep", 16))))
        self.th_side = cfg.get("th_side", "auto")
        self.th_dir = cfg.get("th_dir", "in")
        self.legal_eval = bool(cfg.get("legal_eval", False))
        self.free_moves = bool(cfg.get("free_moves", False))
        self.king_win = bool(cfg.get("king_win", False))
        RULES["king_win"] = self.king_win
        self.blind = cfg.get("blind", "off")
        self.confirm_reset = cfg.get("confirm_reset", "ingame")
        default_threads = max(1, min(6, (os.cpu_count() or 4) - 2))
        self.sf_threads = max(1, min(8, int(cfg.get("sf_threads", default_threads))))
        self.sf_hash = max(16, min(1024, int(cfg.get("sf_hash", 256))))

    def save_settings(self):
        try:
            with open(self.settings_file, "w", encoding="utf-8") as f:
                json.dump({
                    "light": self.light, "dark": self.dark,
                    "live_on": self.live_on, "live_scope": self.live_scope,
                    "an_depth": self.an_depth, "an_deep": self.an_deep,
                    "th_side": self.th_side, "th_dir": self.th_dir,
                    "legal_eval": self.legal_eval, "free_moves": self.free_moves,
                    "king_win": self.king_win, "blind": self.blind,
                    "confirm_reset": self.confirm_reset,
                    "sf_threads": self.sf_threads, "sf_hash": self.sf_hash,
                }, f, indent=2)
        except Exception:
            pass

    def load_records(self):
        try:
            with open(self.records_file, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            return {"elo": 1200, "peak": 1200, "w": 0, "l": 0, "d": 0, "hist": []}

    def save_records(self):
        try:
            with open(self.records_file, "w", encoding="utf-8") as f:
                json.dump(self.data, f, ensure_ascii=False, indent=2)
        except Exception:
            pass

    def load_games(self):
        try:
            with open(self.games_file, "r", encoding="utf-8") as f:
                g = json.load(f)
                return g if isinstance(g, list) else []
        except Exception:
            return []

    def save_games(self):
        try:
            with open(self.games_file, "w", encoding="utf-8") as f:
                json.dump(self.games, f, ensure_ascii=False, indent=1)
        except Exception:
            pass

    def _build_ui(self):
        top = BoxLayout(size_hint_y=None, height=dp(36), spacing=dp(4))
        paint_bg(top, CARD)
        self.status_lbl = mk_lbl("待機中", ACCENT, "12sp", bold=True, halign="left")
        self.status_lbl.bind(size=lambda w, v: setattr(w, "text_size", (v[0] - dp(10), None)))
        self.elo_lbl = mk_lbl("", GREEN, "11sp", bold=True, size_hint_x=0.42, halign="right")
        top.add_widget(self.status_lbl)
        top.add_widget(self.elo_lbl)
        self.add_widget(top)

        self.live_lbl = mk_lbl("", "#d0d0d8", "11sp", size_hint_y=None, height=dp(30), halign="left")
        self.live_lbl.bind(size=lambda w, v: setattr(w, "text_size", (v[0] - dp(8), None)))
        paint_bg(self.live_lbl, CARD2)
        self.add_widget(self.live_lbl)

        bar_row = BoxLayout(size_hint_y=None, height=dp(18), spacing=dp(6))
        self.score_lbl = mk_lbl("評分 0.0", ACCENT, "11sp", size_hint_x=None, width=dp(70))
        self.eval_bar = Widget()
        self.eval_bar.bind(pos=lambda *_: self.draw_bar(), size=lambda *_: self.draw_bar())
        bar_row.add_widget(self.score_lbl)
        bar_row.add_widget(self.eval_bar)
        self.add_widget(bar_row)

        self.board_view = BoardView(self.board_state, self.on_tap, size_hint_y=None)
        self.board_view.bind(width=lambda w, v: setattr(w, "height", v))
        self.add_widget(self.board_view)

        self.hint_lbl = mk_lbl("", PURPLE, "11sp", size_hint_y=None, height=dp(22), halign="left")
        self.hint_lbl.bind(size=lambda w, v: setattr(w, "text_size", (v[0] - dp(6), None)))
        self.add_widget(self.hint_lbl)

        self.branch_bar = BoxLayout(size_hint_y=None, height=dp(0), opacity=0, spacing=dp(4))
        self.branch_lbl = mk_lbl("", ORANGE, "11sp")
        self.branch_bar.add_widget(self.branch_lbl)
        self.branch_bar.add_widget(mk_btn("從此步開副局", self.branch_from_view, ORANGE, BG, "11sp", size_hint_x=0.36))
        self.branch_bar.add_widget(mk_btn("回到最新", self.exit_view, GREEN, BG, "11sp", size_hint_x=0.28))
        self.add_widget(self.branch_bar)

        self.pgn_scroll = ScrollView(size_hint_y=None, height=dp(68), do_scroll_y=True, do_scroll_x=False)
        paint_bg(self.pgn_scroll, CARD)
        self.pgn_grid = GridLayout(cols=4, size_hint_y=None, spacing=dp(3), padding=dp(4))
        self.pgn_grid.bind(minimum_height=self.pgn_grid.setter("height"))
        self.pgn_scroll.add_widget(self.pgn_grid)
        self.add_widget(self.pgn_scroll)

        in_row = BoxLayout(size_hint_y=None, height=dp(38), spacing=dp(4))
        self.move_in = TextInput(
            hint_text="輸入棋步 e4 / Nf3 / e2e4", multiline=False, font_name=FONT,
            background_color=hexc(CARD), foreground_color=hexc(FG), font_size="12sp",
            size_hint_x=0.44
        )
        self.move_in.bind(on_text_validate=lambda _: self.submit_typed())
        in_row.add_widget(self.move_in)
        in_row.add_widget(mk_btn("走棋", self.submit_typed, ACCENT, BG, "11sp", size_hint_x=0.14))
        in_row.add_widget(mk_btn("悔棋", self.undo_move, ORANGE, BG, "11sp", size_hint_x=0.14))
        in_row.add_widget(mk_btn("翻轉", self.toggle_flip, ACCENT, BG, "11sp", size_hint_x=0.14))
        self.peek_btn = mk_btn("偷看", self.do_peek, PINK, BG, "11sp", size_hint_x=0.14)
        in_row.add_widget(self.peek_btn)
        self.add_widget(in_row)

        role_row = BoxLayout(size_hint_y=None, height=dp(34), spacing=dp(4))
        self.w_role_btn = mk_btn("白: 人工", lambda: self.toggle_role(chess.WHITE), CARD2, FG, "11sp")
        self.b_role_btn = mk_btn("黑: 引擎", lambda: self.toggle_role(chess.BLACK), CARD2, FG, "11sp")
        self.lv_btn = mk_btn(f"引擎Lv.{self.sf_lvl[chess.BLACK]}", self.open_roles_modal, CARD2, ACCENT, "11sp")
        role_row.add_widget(self.w_role_btn)
        role_row.add_widget(self.b_role_btn)
        role_row.add_widget(self.lv_btn)
        self.add_widget(role_row)

        btn_row1 = BoxLayout(size_hint_y=None, height=dp(42), spacing=dp(4))
        self.play_btn = mk_btn("開始", self.on_main, GREEN, BG, "12sp")
        self.hint_btn = mk_btn("提示: 關", self.toggle_hint, KEY, FG, "12sp")
        self.th_btn = mk_btn("威脅: 關", self.toggle_threats, KEY, FG, "12sp")
        self.reset_btn = mk_btn("重置", self.on_reset, RED, FG, "12sp")
        for b in (self.play_btn, self.hint_btn, self.th_btn, self.reset_btn):
            btn_row1.add_widget(b)
        self.add_widget(btn_row1)

        btn_row2 = BoxLayout(size_hint_y=None, height=dp(38), spacing=dp(4))
        btn_row2.add_widget(mk_btn("合法步", self.open_legal, CARD2, FG, "11sp"))
        btn_row2.add_widget(mk_btn("複製FEN", self.copy_fen, CARD2, FG, "11sp"))
        btn_row2.add_widget(mk_btn("回顧", self.review_now, CARD2, FG, "11sp"))
        btn_row2.add_widget(mk_btn("挑戰", self.open_challenge, CARD2, FG, "11sp"))
        btn_row2.add_widget(mk_btn("更多選單", self.open_menu, PURPLE, BG, "11sp"))
        self.add_widget(btn_row2)

    def active_board(self):
        if self.view_ply is None:
            return self.board
        b = chess.Board()
        for m in self.board.move_stack[:self.view_ply]:
            b.push(m)
        return b

    def flipped(self):
        auto = self.ctrl[chess.BLACK] == HUMAN and self.ctrl[chess.WHITE] != HUMAN
        return auto != self.flip_manual

    def blind_hide(self, piece):
        if self.blind == "off" or self.peek:
            return False
        if self.blind == "full":
            return True
        mine = [c for c in (chess.WHITE, chess.BLACK) if self.ctrl[c] == HUMAN]
        return bool(mine) and piece.color not in mine

    def threat_arrows(self, board):
        inward = self.th_dir == "in"
        def pairs_for(sq, color):
            if inward:
                return [(a, sq) for a in board.attackers(not color, sq)]
            return [(sq, t) for t in board.attacks(sq) if board.piece_at(t) and board.piece_at(t).color != color]
        pairs = []
        if self.watch:
            for sq in self.watch:
                p = board.piece_at(sq)
                if p:
                    pairs += pairs_for(sq, p.color)
        else:
            side = board.turn if self.th_side == "auto" else (chess.WHITE if self.th_side == "white" else chess.BLACK)
            for sq, p in board.piece_map().items():
                if p.color == side:
                    pairs += pairs_for(sq, side)
        out = []
        for a, v in pairs:
            pa, pv = board.piece_at(a), board.piece_at(v)
            if not pa or not pv:
                continue
            danger = pv.piece_type == chess.KING or see_gain(board, a, v) > 0
            col = ("#ff3b3b" if danger else "#ffb86c") if inward else ("#50fa7b" if danger else "#8be9fd")
            out.append((a, v, col))
        return out

    def board_state(self):
        b = self.active_board()
        last = b.move_stack[-1] if (self.view_ply is None and self.board.move_stack) else (
            self.board.move_stack[self.view_ply - 1] if (self.view_ply and self.view_ply > 0) else None
        )
        nply = len(self.board.move_stack) if self.view_ply is None else self.view_ply
        badge = self.live_badge if (self.live_on and self.live_badge and self.live_badge["ply"] == nply) else None
        hint_items = []
        if self.hint_on and self.hint_data and self.hint_data.get("fen") == b.fen():
            hint_items = self.hint_data.get("items", [])
        return {
            "board": b, "flip": self.flipped(), "last": last,
            "sel": self.sel if self.view_ply is None else None,
            "targets": self.targets if self.view_ply is None else set(),
            "light": self.light, "dark": self.dark, "badge": badge,
            "th_arrows": self.threat_arrows(b) if self.th_on else [],
            "watch": self.watch if self.th_on else {},
            "hint_items": hint_items,
            "hide_fn": self.blind_hide if self.blind != "off" else None,
        }

    def draw_bar(self):
        self.eval_bar.canvas.clear()
        with self.eval_bar.canvas:
            Color(*hexc(KEY))
            Rectangle(pos=self.eval_bar.pos, size=self.eval_bar.size)
            Color(1, 1, 1, 1)
            Rectangle(pos=self.eval_bar.pos, size=(self.eval_bar.width * self.white_ratio, self.eval_bar.height))

    def refresh_pgn_buttons(self):
        self.pgn_grid.clear_widgets()
        tmp = chess.Board()
        moves = list(self.board.move_stack)
        if not moves:
            self.pgn_grid.add_widget(mk_lbl("尚未走棋", MUTED, "11sp", size_hint_y=None, height=dp(26)))
            return
        for i, m in enumerate(moves):
            san = tmp.san(m)
            prefix = f"{i // 2 + 1}." if i % 2 == 0 else f"{i // 2 + 1}..."
            ply = i + 1
            active = (self.view_ply == ply) or (self.view_ply is None and ply == len(moves))
            b = mk_btn(
                f"{prefix}{san}", lambda p=ply: self.jump_to_ply(p),
                PURPLE if active else CARD2, BG if active else FG, "11sp",
                size_hint_y=None, height=dp(28),
            )
            self.pgn_grid.add_widget(b)
            tmp.push(m)
        Clock.schedule_once(lambda *_: setattr(self.pgn_scroll, "scroll_y", 0.0), 0.05)

    def refresh_all(self):
        d = self.data
        self.elo_lbl.text = f"Elo {d['elo']} ({d['w']}勝{d['l']}負{d['d']}和)"
        self.w_role_btn.text = f"白: {'人工' if self.ctrl[chess.WHITE] == HUMAN else '引擎'}"
        self.b_role_btn.text = f"黑: {'人工' if self.ctrl[chess.BLACK] == HUMAN else '引擎'}"
        self.lv_btn.text = f"白Lv{self.sf_lvl[chess.WHITE]}/黑Lv{self.sf_lvl[chess.BLACK]}"
        set_btn_color(self.hint_btn, PURPLE if self.hint_on else KEY, BG if self.hint_on else FG)
        self.hint_btn.text = "提示: 開" if self.hint_on else "提示: 關"
        set_btn_color(self.th_btn, PINK if self.th_on else KEY, BG if self.th_on else FG)
        self.th_btn.text = "威脅: 開" if self.th_on else "威脅: 關"
        self.peek_btn.opacity = 1 if self.blind != "off" else 0.35

        if self.view_ply is not None:
            self.branch_bar.height = dp(34)
            self.branch_bar.opacity = 1
            self.branch_lbl.text = f"檢視第 {self.view_ply}/{len(self.board.move_stack)} 步"
        else:
            self.branch_bar.height = dp(0)
            self.branch_bar.opacity = 0

        if self.eng_err:
            self.status_lbl.text = f"引擎錯誤：{self.eng_err[:24]}"
        elif game_over(self.board):
            self.status_lbl.text = f"結束 {game_result(self.board)}（{game_over_reason(self.board)}）"
        elif self.paused:
            self.status_lbl.text = "已暫停"
        elif not self.running:
            self.status_lbl.text = "待機中，按「開始」下棋"
        else:
            who = "白方" if self.board.turn else "黑方"
            role = "你" if self.ctrl[self.board.turn] == HUMAN else "引擎"
            self.status_lbl.text = f"輪到{who}（{role}）" + (" 將軍!" if self.board.is_check() else "")

        self.score_lbl.text = f"評分 {self.eval_txt}"
        self.draw_bar()
        self.board_view.draw()
        self.refresh_pgn_buttons()

        if self.hint_on:
            ab = self.active_board()
            if not game_over(ab):
                if self.hint_data and self.hint_data.get("fen") == ab.fen():
                    items = self.hint_data.get("items", [])
                    self.hint_lbl.text = "提示: " + " | ".join(f"{x[2]}({x[3]})" for x in items[:3]) if items else "無提示"
                else:
                    self.hint_lbl.text = "提示計算中…"
                    self.start_hint(ab)
            else:
                self.hint_lbl.text = "對局已結束"
        else:
            self.hint_lbl.text = ""

    def jump_to_ply(self, ply):
        self.view_ply = None if ply == len(self.board.move_stack) else ply
        self.hint_data = None
        self.refresh_all()

    def exit_view(self):
        self.view_ply = None
        self.hint_data = None
        self.refresh_all()

    def branch_from_view(self):
        self.load_position(self.active_board(), autostart=False)

    def on_main(self):
        if not self.running:
            if game_over(self.board):
                self.status_lbl.text = "本局已結束，請按重置"
                return
            self.running = True
            self.paused = False
            self.play_btn.text = "暫停"
            set_btn_color(self.play_btn, ORANGE, BG)
            self.gid += 1
            threading.Thread(target=self.game_loop, args=(self.gid,), daemon=True).start()
        else:
            self.paused = not self.paused
            self.play_btn.text = "繼續" if self.paused else "暫停"
            set_btn_color(self.play_btn, GREEN if self.paused else ORANGE, BG)
        self.refresh_all()

    def game_loop(self, gid):
        eval_ply = -1
        while self.gid == gid:
            if self.paused:
                time.sleep(0.1)
                continue
            with self.lock:
                b = self.board.copy()
            ply = len(b.move_stack)
            if ply != eval_ply and self.engine and not game_over(b):
                eval_ply = ply
                self._update_eval_async(b.fen(), gid)
            if game_over(b):
                break
            turn = b.turn
            if self.ctrl[turn] == HUMAN:
                time.sleep(0.1)
                continue
            if not self.engine:
                time.sleep(0.2)
                continue
            if self.king_win:
                grabs = king_grab_moves(b)
                if grabs:
                    self._apply_engine_move(grabs[0], ply, gid, turn)
                    continue
            try:
                uci = self.engine.play(b.fen(), self.sf_lvl[turn], self.sf_ms)
            except Exception as e:
                self._set_err(str(e))
                return
            if not uci or self.gid != gid:
                continue
            self._apply_engine_move(chess.Move.from_uci(uci), ply, gid, turn)
            if self.ctrl[self.board.turn] != HUMAN:
                time.sleep(self.delay)

        with self.lock:
            finished = (self.gid == gid and game_over(self.board))
            b_end = self.board.copy()
        if finished:
            self._finish_game(b_end, gid)

    @mainthread
    def _apply_engine_move(self, mv, ply, gid, turn):
        if self.gid != gid or len(self.board.move_stack) != ply or self.ctrl[turn] != ENGINE:
            return
        if mv in self.board.legal_moves or (self.king_win and is_king_grab(self.board, mv)):
            b_before = self.board.copy()
            self.board.push(mv)
            self.last_move = mv
            self.sel = None
            self.targets = set()
            self.hint_data = None
            self.refresh_all()
            self.notify_live_eval(b_before, mv, len(self.board.move_stack), gid)

    @mainthread
    def _finish_game(self, board, gid):
        if self.gid != gid:
            return
        self.running = False
        self.play_btn.text = "已結束"
        set_btn_color(self.play_btn, MUTED, FG)
        res = game_result(board)
        self.record_game(res, board)
        self.archive_game(board, res)
        self.refresh_all()

    def _update_eval_async(self, fen, gid):
        def job():
            try:
                infos = self.engine.analyse(fen, multipv=1, depth=9)
                if infos and self.gid == gid:
                    txt, ratio = eval_text(infos[0]["cp_white"])
                    Clock.schedule_once(lambda *_: self._apply_eval(txt, ratio, gid))
            except Exception:
                pass
        threading.Thread(target=job, daemon=True).start()

    def _apply_eval(self, txt, ratio, gid):
        if gid == self.gid:
            self.eval_txt, self.white_ratio = txt, ratio
            self.score_lbl.text = f"評分 {txt}"
            self.draw_bar()

    @mainthread
    def _set_err(self, msg):
        self.eng_err = msg
        self.refresh_all()

    def on_tap(self, sq):
        if self.view_ply is not None:
            return
        if self.blind == "full" and not self.peek:
            self.status_lbl.text = "全盲模式：請用輸入框走棋或按偷看"
            return
        b = self.board
        moved = False
        if self.running and not self.paused and self.ctrl[b.turn] == HUMAN and not game_over(b):
            tp = b.piece_at(sq)
            free_ok = (
                self.free_moves and self.sel is not None and sq != self.sel
                and not (tp and tp.color == b.turn)
                and not (tp and tp.piece_type == chess.KING and not self.king_win)
            )
            if self.sel is not None and (sq in self.targets or free_ok):
                mv = chess.Move(self.sel, sq)
                pc = b.piece_at(self.sel)
                if pc and pc.piece_type == chess.PAWN and chess.square_rank(sq) in (0, 7):
                    mv.promotion = chess.QUEEN
                if mv in b.legal_moves or free_ok or (self.king_win and b.is_pseudo_legal(mv)):
                    b_before = b.copy()
                    b.push(mv)
                    self.last_move = mv
                    self.sel = None
                    self.targets = set()
                    self.hint_data = None
                    moved = True
                    self.notify_live_eval(b_before, mv, len(b.move_stack), self.gid)
            if not moved:
                p = b.piece_at(sq)
                if p and p.color == b.turn:
                    self.sel = sq
                    mvs = b.pseudo_legal_moves if self.king_win else b.legal_moves
                    self.targets = {m.to_square for m in mvs if m.from_square == sq}
                else:
                    self.sel = None
                    self.targets = set()
        if self.th_on and not moved:
            p = b.piece_at(sq)
            if p:
                if self.th_multi:
                    if sq in self.watch:
                        del self.watch[sq]
                    else:
                        self.watch[sq] = p.symbol()
                else:
                    self.watch = {sq: p.symbol()}
            else:
                self.watch = {}
        self.refresh_all()

    def submit_typed(self):
        txt = self.move_in.text.strip()
        if not txt or self.view_ply is not None:
            return
        if not self.running or self.paused:
            self.status_lbl.text = "請先按「開始」"
            return
        if self.ctrl[self.board.turn] != HUMAN:
            self.status_lbl.text = "現在不是人工回合"
            return
        mv = parse_typed(self.board, txt)
        if mv is None and (self.free_moves or self.king_win):
            cand = parse_free(self.board, txt, self.king_win)
            if cand and (self.free_moves or self.board.is_pseudo_legal(cand)):
                mv = cand
        if mv is None:
            self.status_lbl.text = f"「{txt}」不是合法步"
            return
        b_before = self.board.copy()
        self.board.push(mv)
        self.last_move = mv
        self.sel = None
        self.targets = set()
        self.hint_data = None
        self.move_in.text = ""
        self.refresh_all()
        self.notify_live_eval(b_before, mv, len(self.board.move_stack), self.gid)

    def toggle_role(self, color):
        self.ctrl[color] = ENGINE if self.ctrl[color] == HUMAN else HUMAN
        self.sel = None
        self.targets = set()
        self.refresh_all()

    def toggle_flip(self):
        self.flip_manual = not self.flip_manual
        self.refresh_all()

    def toggle_hint(self):
        self.hint_on = not self.hint_on
        self.hint_data = None
        self.refresh_all()

    def toggle_threats(self):
        self.th_on = not self.th_on
        if not self.th_on:
            self.watch = {}
        self.refresh_all()

    def do_peek(self):
        if self.blind == "off" or self.peek:
            return
        self.peek = True
        self.peek_count += 1
        self.status_lbl.text = f"偷看中（第 {self.peek_count} 次）"
        self.board_view.draw()
        Clock.schedule_once(lambda *_: self._end_peek(), 2.5)

    def _end_peek(self):
        self.peek = False
        self.refresh_all()

    def start_hint(self, board):
        if self.hint_busy or not self.engine:
            return
        self.hint_busy = True
        fen = board.fen()
        def job():
            items = []
            try:
                infos = self.engine.analyse(fen, multipv=3, movetime_ms=550)
                for inf in infos:
                    mv = inf["pv"][0]
                    sc_txt = f"#{inf['mate_pov']}" if inf["mate_pov"] is not None else f"{inf['cp_pov'] / 100:+.1f}"
                    items.append((mv.from_square, mv.to_square, board.san(mv), sc_txt))
            except Exception:
                pass
            Clock.schedule_once(lambda *_: self._hint_done(fen, items))
        threading.Thread(target=job, daemon=True).start()

    def _hint_done(self, fen, items):
        self.hint_busy = False
        self.hint_data = {"fen": fen, "items": items}
        self.refresh_all()

    def cached_pos(self, board, depth):
        key = (board.epd(), depth)
        if key not in self.pos_cache:
            if len(self.pos_cache) > 1500:
                self.pos_cache.clear()
            self.pos_cache[key] = self.engine.analyse_pos(board, depth)
        return self.pos_cache[key]

    def notify_live_eval(self, b_before, mv, ply, gid):
        if not self.live_on or not self.engine:
            return
        if self.live_scope == "human" and self.ctrl[b_before.turn] != HUMAN:
            return
        if mv not in b_before.legal_moves:
            self.live_lbl.text = "自由走子／非合法步：不評價"
            self.live_badge = None
            return
        self.live_lbl.text = "評價分析中…"
        self.live_lbl.color = hexc(MUTED)
        def job():
            try:
                b_after = b_before.copy()
                b_after.push(mv)
                d, dd = self.an_depth, self.an_deep
                bef = self.cached_pos(b_before, d)
                aft = self.cached_pos(b_after, d)
                deep_fn = lambda: (self.cached_pos(b_before, dd), self.cached_pos(b_after, dd))
                res = judge_move(b_before, mv, bef, aft, deep_fn, dd)
                Clock.schedule_once(lambda *_: self._show_live(res, ply, gid))
            except Exception as e:
                Clock.schedule_once(lambda *_: setattr(self.live_lbl, "text", f"評價失敗：{str(e)[:28]}"))
        threading.Thread(target=job, daemon=True).start()

    def _show_live(self, res, ply, gid):
        if gid != self.gid or not self.live_on:
            return
        self.live_lbl.text = res["text"]
        self.live_lbl.color = hexc(res["color"])
        self.live_badge = {"ply": ply, "sq": res["to"], "sym": res["sym"], "color": res["color"]} if res["sym"] else None
        self.board_view.draw()

    def undo_move(self):
        if not self.board.move_stack:
            return
        has_human = any(self.ctrl[c] == HUMAN for c in (chess.WHITE, chess.BLACK))
        self.board.pop()
        while has_human and self.board.move_stack and self.ctrl[self.board.turn] != HUMAN:
            self.board.pop()
        self.view_ply = None
        self.last_move = self.board.peek() if self.board.move_stack else None
        self.sel = None
        self.targets = set()
        self.hint_data = None
        self.live_badge = None
        self.refresh_all()

    def on_reset(self):
        n = len(self.board.move_stack)
        need = n > 0 and self.confirm_reset != "never" and (self.confirm_reset == "always" or not game_over(self.board))
        if not need:
            self.load_position(chess.Board(), autostart=False)
            return
        mv, body = make_modal("確認重置", 0.32)
        body.add_widget(mk_lbl(f"確定重置目前對局？（已走 {n} 半步，將自動存進歷史）", FG, "13sp"))
        row = BoxLayout(size_hint_y=None, height=dp(44), spacing=dp(8))
        row.add_widget(mk_btn("確定重置", lambda: (mv.dismiss(), self.load_position(chess.Board(), False)), RED, FG))
        row.add_widget(mk_btn("取消", mv.dismiss, KEY, FG))
        body.add_widget(row)
        mv.open()

    def load_position(self, board, autostart=False):
        self.archive_current()
        with self.lock:
            self.gid += 1
            self.cur_saved = False
            self.running = False
            self.paused = False
            self.board = board.copy()
            self.view_ply = None
            self.last_move = self.board.peek() if self.board.move_stack else None
            self.sel = None
            self.targets = set()
            self.hint_data = None
            self.watch = {}
            self.live_badge = None
            self.eval_txt = "0.0"
            self.white_ratio = 0.5
        self.live_lbl.text = ""
        self.play_btn.text = "開始"
        set_btn_color(self.play_btn, GREEN, BG)
        self.refresh_all()
        if autostart and not game_over(self.board):
            self.on_main()

    def copy_fen(self):
        Clipboard.copy(self.active_board().fen())
        self.status_lbl.text = "已複製 FEN 到剪貼簿"

    def tag(self, color):
        return "人工" if self.ctrl[color] == HUMAN else f"引擎 Lv.{self.sf_lvl[color]}"

    def build_pgn(self, board, res):
        g = chess.pgn.Game.from_board(board)
        g.headers["Event"] = "西洋棋對戰台"
        g.headers["Date"] = datetime.now().strftime("%Y.%m.%d")
        g.headers["White"] = self.tag(chess.WHITE)
        g.headers["Black"] = self.tag(chess.BLACK)
        g.headers["Result"] = res
        return str(g)

    def archive_game(self, board, res):
        if len(board.move_stack) < 2 or self.cur_saved:
            return
        self.cur_saved = True
        self.games.insert(0, {
            "t": datetime.now().strftime("%Y-%m-%d %H:%M"),
            "p": f"{self.tag(chess.WHITE)} vs {self.tag(chess.BLACK)}",
            "res": res,
            "n": (len(board.move_stack) + 1) // 2,
            "pgn": self.build_pgn(board, res),
        })
        del self.games[150:]
        self.save_games()

    def archive_current(self):
        res = game_result(self.board, False) if game_over(self.board) else "*"
        self.archive_game(self.board, res)

    def record_game(self, res, board):
        if has_illegal(board):
            return
        humans = [c for c in (chess.WHITE, chess.BLACK) if self.ctrl[c] == HUMAN]
        if len(humans) != 1:
            return
        hc = humans[0]
        opp_elo = get_sf_elo(self.sf_lvl[not hc])
        cur = self.data["elo"]
        exp = 1 / (1 + 10 ** ((opp_elo - cur) / 400))
        sc, out = (0.5, "和") if res == "1/2-1/2" else ((1.0, "勝") if (res == "1-0") == hc else (0.0, "負"))
        self.data["w" if sc == 1 else "l" if sc == 0 else "d"] += 1
        diff = round(32 * (sc - exp))
        self.data["elo"] = max(100, cur + diff)
        self.data["peak"] = max(self.data["peak"], self.data["elo"])
        self.data["hist"].insert(0, {
            "t": datetime.now().strftime("%m-%d %H:%M"),
            "p": f"{self.tag(chess.WHITE)} vs {self.tag(chess.BLACK)}",
            "out": out, "m": (len(board.move_stack) + 1) // 2,
            "elo": self.data["elo"], "diff": f"{diff:+d}"
        })
        self.data["hist"] = self.data["hist"][:150]
        self.save_records()

    def open_menu(self):
        mv, body = make_modal("更多功能", 0.78)
        items = [
            ("設定（評價 / 輔助 / 進階 / 娛樂）", self.open_settings, PURPLE, BG),
            ("外觀（棋盤顏色 / 重設預設）", self.open_look, ACCENT, BG),
            ("角色與引擎等級設定", self.open_roles_modal, CARD2, FG),
            ("匯入 PGN 棋譜", self.open_import, CARD2, FG),
            ("匯出目前 PGN（複製）", self.copy_pgn, CARD2, FG),
            ("歷史對局紀錄", self.open_history, CARD2, FG),
            ("Elo 戰績排行", self.open_rank, CARD2, FG),
            ("棋盤編輯器（擺盤 / 載入 FEN）", self.open_board_editor, GREEN, BG),
        ]
        for txt, fn, col, fg in items:
            body.add_widget(mk_btn(txt, lambda f=fn: (mv.dismiss(), f()), col, fg, "13sp", size_hint_y=None, height=dp(44)))
        mv.open()

    def copy_pgn(self):
        if not self.board.move_stack:
            self.status_lbl.text = "目前沒有棋步可匯出"
            return
        res = game_result(self.board) if game_over(self.board) else "*"
        Clipboard.copy(self.build_pgn(self.board, res))
        self.status_lbl.text = "已複製 PGN 到剪貼簿"

    def open_roles_modal(self):
        mv, body = make_modal("角色與引擎等級", 0.62)
        for color, name in ((chess.WHITE, "白方"), (chess.BLACK, "黑方")):
            card = BoxLayout(orientation="vertical", padding=dp(8), spacing=dp(4), size_hint_y=None, height=dp(115))
            paint_bg(card, CARD)
            card.add_widget(mk_lbl(name, ACCENT, "13sp", bold=True, size_hint_y=None, height=dp(22)))
            r_btn = mk_btn(
                f"角色：{'人工' if self.ctrl[color] == HUMAN else '引擎'}（點此切換）",
                None, KEY, FG, "12sp", size_hint_y=None, height=dp(36)
            )
            def flip_r(c=color, b=r_btn):
                self.ctrl[c] = ENGINE if self.ctrl[c] == HUMAN else HUMAN
                b.text = f"角色：{'人工' if self.ctrl[c] == HUMAN else '引擎'}（點此切換）"
                self.refresh_all()
            r_btn.bind(on_release=lambda _, fn=flip_r: fn())
            card.add_widget(r_btn)
            lv_lbl = mk_lbl(f"等級 Lv.{self.sf_lvl[color]} (~{get_sf_elo(self.sf_lvl[color])})", FG, "11sp", size_hint_y=None, height=dp(20))
            sl = Slider(min=0, max=20, step=1, value=self.sf_lvl[color])
            def on_sl(_, v, c=color, l=lv_lbl):
                self.sf_lvl[c] = int(v)
                l.text = f"等級 Lv.{int(v)} (~{get_sf_elo(int(v))})"
                self.refresh_all()
            sl.bind(value=on_sl)
            card.add_widget(lv_lbl)
            card.add_widget(sl)
            body.add_widget(card)
        t_lbl = mk_lbl(
            f"引擎思考時間：{self.sf_ms / 1000:.2f} 秒" + ("（高強度）" if self.sf_ms >= 10000 else ""),
            ORANGE if self.sf_ms >= 10000 else FG,
            "12sp", bold=(self.sf_ms >= 10000), size_hint_y=None, height=dp(24)
        )
        t_sl = Slider(
            min=350, max=30000, step=50, value=self.sf_ms,
            value_track=True,
            value_track_color=hexc(ORANGE if self.sf_ms >= 10000 else ACCENT),
            size_hint_y=None, height=dp(36)
        )
        def on_t(_, v):
            ms = int(v)
            self.sf_ms = ms
            hot = ms >= 10000
            t_lbl.text = f"引擎思考時間：{ms / 1000:.2f} 秒" + ("（高強度）" if hot else "")
            t_lbl.color = hexc(ORANGE if hot else FG)
            t_lbl.bold = hot
            t_sl.value_track_color = hexc(ORANGE if hot else ACCENT)
        t_sl.bind(value=on_t)
        body.add_widget(t_lbl)
        body.add_widget(t_sl)
        mv.open()

    def open_legal(self):
        mv, body = make_modal("合法步清單", 0.84)
        b = self.active_board()
        head = mk_lbl(f"輪到{'白方' if b.turn else '黑方'}，共 {b.legal_moves.count()} 步", ACCENT, "12sp", size_hint_y=None, height=dp(26))
        body.add_widget(head)
        sv = ScrollView()
        lbl = mk_lbl("", FG, "12sp", size_hint_y=None, halign="left", valign="top")
        lbl.bind(width=lambda w, v: setattr(w, "text_size", (v - dp(12), None)))
        lbl.bind(texture_size=lambda w, v: setattr(w, "height", max(v[1], dp(40))))
        sv.add_widget(lbl)
        body.add_widget(sv)

        def render(smap=None):
            if game_over(b):
                lbl.text = "本局已結束，沒有合法步。"
                return
            groups = {}
            for m in b.legal_moves:
                groups.setdefault(m.from_square, []).append(m)
            lines = []
            for sq in sorted(groups):
                p = b.piece_at(sq)
                ms = groups[sq]
                if smap:
                    ms = sorted(ms, key=lambda x: -smap.get(x.uci(), (-99999, ""))[0])
                else:
                    ms = sorted(ms, key=lambda x: b.san(x))
                parts = [f"{b.san(x)}({smap[x.uci()][1]})" if (smap and x.uci() in smap) else b.san(x) for x in ms]
                lines.append(f"{PIECE_ZH[p.piece_type]} {chess.square_name(sq)}: " + "  ".join(parts))
            lbl.text = "\n\n".join(lines)

        render(self.legal_scores["map"] if self.legal_scores["fen"] == b.fen() else None)
        if self.legal_eval and self.engine and not game_over(b) and self.legal_scores["fen"] != b.fen():
            head.text += "（分數計算中…）"
            def job():
                m = {}
                try:
                    n = min(b.legal_moves.count(), 40)
                    infos = self.engine.analyse(b.fen(), multipv=max(1, n), movetime_ms=1000)
                    for inf in infos:
                        sc = f"#{inf['mate_pov']}" if inf["mate_pov"] is not None else f"{inf['cp_pov'] / 100:+.1f}"
                        m[inf["uci"]] = (inf["cp_pov"], sc)
                except Exception:
                    pass
                def done():
                    self.legal_scores = {"fen": b.fen(), "map": m, "busy": False}
                    head.text = f"輪到{'白方' if b.turn else '黑方'}（已依分數排序）"
                    render(m)
                Clock.schedule_once(lambda *_: done())
            threading.Thread(target=job, daemon=True).start()
        mv.open()

    def open_import(self):
        mv, body = make_modal("匯入 PGN 棋譜", 0.72)
        ti = TextInput(hint_text="貼上 PGN 或 1. e4 e5 2. Nf3 ...", multiline=True, font_name=FONT,
                       background_color=hexc(CARD), foreground_color=hexc(FG))
        body.add_widget(ti)
        msg = mk_lbl("", RED, "11sp", size_hint_y=None, height=dp(26))
        body.add_widget(msg)
        def do_imp():
            b, err = parse_game_text(ti.text)
            if err:
                msg.text = err
                return
            mv.dismiss()
            self.load_position(b, autostart=False)
        body.add_widget(mk_btn("匯入並載入棋盤", do_imp, GREEN, BG, "13sp", size_hint_y=None, height=dp(44)))
        mv.open()

    def open_look(self):
        mv, body = make_modal("外觀設定（棋盤顏色）", 0.72)
        body.add_widget(mk_lbl("內建棋盤樣式：", ACCENT, "12sp", size_hint_y=None, height=dp(24)))
        for name, (l, d) in THEMES.items():
            def apply_t(ll=l, dd=d):
                self.light, self.dark = ll, dd
                self.save_settings()
                self.board_view.draw()
            body.add_widget(mk_btn(name, apply_t, d, FG, "12sp", size_hint_y=None, height=dp(38)))
        def reset_look():
            self.light, self.dark = DEFAULT_THEME
            self.save_settings()
            self.board_view.draw()
        body.add_widget(mk_btn("重設為預設外觀", reset_look, RED, FG, "12sp", size_hint_y=None, height=dp(42)))
        mv.open()

    def open_settings(self):
        mv, body = make_modal("設定", 0.88)
        sv = ScrollView()
        gl = BoxLayout(orientation="vertical", size_hint_y=None, spacing=dp(8), padding=dp(4))
        gl.bind(minimum_height=gl.setter("height"))
        sv.add_widget(gl)
        body.add_widget(sv)

        def section(t):
            gl.add_widget(mk_lbl(t, ACCENT, "13sp", bold=True, size_hint_y=None, height=dp(26)))

        def toggle_row(text, attr, on_extra=None):
            row = BoxLayout(size_hint_y=None, height=dp(36))
            row.add_widget(mk_lbl(text, FG, "12sp", halign="left"))
            cb = CheckBox(active=bool(getattr(self, attr)), size_hint_x=None, width=dp(44))
            def on_c(_, val):
                setattr(self, attr, bool(val))
                if on_extra:
                    on_extra(bool(val))
                self.save_settings()
                self.refresh_all()
            cb.bind(active=on_c)
            row.add_widget(cb)
            gl.add_widget(row)

        section("棋步評價")
        toggle_row("開啟賽中評價（妙手 / 失誤 / 嚴重失誤）", "live_on")
        sp_scope = Spinner(text=f"評價對象: {self.live_scope}", values=("human", "all"), font_name=FONT,
                           size_hint_y=None, height=dp(36))
        sp_scope.bind(text=lambda _, v: (setattr(self, "live_scope", v), self.save_settings()))
        gl.add_widget(sp_scope)

        d_lbl = mk_lbl(f"分析深度：{self.an_depth}（棄子驗證 {self.an_deep}）", FG, "12sp", size_hint_y=None, height=dp(22))
        d_sl = Slider(min=8, max=16, step=1, value=self.an_depth, size_hint_y=None, height=dp(32))
        d_sl.bind(value=lambda _, v: (
            setattr(self, "an_depth", int(v)),
            setattr(self, "an_deep", min(20, int(v) + 4)),
            setattr(d_lbl, "text", f"分析深度：{self.an_depth}（棄子驗證 {self.an_deep}）"),
            self.save_settings(),
        ))
        gl.add_widget(d_lbl)
        gl.add_widget(d_sl)

        section("新手輔助")
        toggle_row("合法步清單顯示每步分數", "legal_eval")
        toggle_row("威脅箭頭可多選棋子", "th_multi")
        sp_ts = Spinner(text=f"威脅對象: {self.th_side}", values=("auto", "white", "black"), font_name=FONT,
                        size_hint_y=None, height=dp(36))
        sp_ts.bind(text=lambda _, v: (setattr(self, "th_side", v), self.save_settings(), self.refresh_all()))
        gl.add_widget(sp_ts)
        sp_td = Spinner(text=f"箭頭方向: {self.th_dir}", values=("in", "out"), font_name=FONT,
                        size_hint_y=None, height=dp(36))
        sp_td.bind(text=lambda _, v: (setattr(self, "th_dir", v), self.save_settings(), self.refresh_all()))
        gl.add_widget(sp_td)

        section("進階規則")
        toggle_row("自由走子 / 忽視非法步（實驗性）", "free_moves")
        toggle_row("吃掉國王直接獲勝", "king_win", lambda v: RULES.__setitem__("king_win", v))

        section("娛樂（盲棋）")
        sp_bl = Spinner(text=f"盲棋模式: {self.blind}", values=("off", "half", "full"), font_name=FONT,
                        size_hint_y=None, height=dp(36))
        sp_bl.bind(text=lambda _, v: (setattr(self, "blind", v), self.save_settings(), self.refresh_all()))
        gl.add_widget(sp_bl)

        section("重置確認")
        sp_rs = Spinner(text=f"重置確認: {self.confirm_reset}", values=("ingame", "always", "never"), font_name=FONT,
                        size_hint_y=None, height=dp(36))
        sp_rs.bind(text=lambda _, v: (setattr(self, "confirm_reset", v), self.save_settings()))
        gl.add_widget(sp_rs)

        section("引擎效能（進階）")
        max_c = max(1, os.cpu_count() or 4)
        th_lbl = mk_lbl(f"CPU 核心數 (Threads)：{self.sf_threads} / {max_c}", FG, "12sp", size_hint_y=None, height=dp(22))
        th_sl = Slider(min=1, max=max_c, step=1, value=min(self.sf_threads, max_c), size_hint_y=None, height=dp(32))
        hs_lbl = mk_lbl(f"置換表記憶體 (Hash)：{self.sf_hash} MB", FG, "12sp", size_hint_y=None, height=dp(22))
        hs_sl = Slider(min=32, max=1024, step=32, value=self.sf_hash, size_hint_y=None, height=dp(32))

        def apply_eng_res():
            self.save_settings()
            if self.engine:
                threading.Thread(
                    target=lambda: self.engine.set_resources(self.sf_threads, self.sf_hash),
                    daemon=True,
                ).start()

        th_sl.bind(value=lambda _, v: (
            setattr(self, "sf_threads", int(v)),
            setattr(th_lbl, "text", f"CPU 核心數 (Threads)：{int(v)} / {max_c}"),
        ))
        th_sl.bind(on_touch_up=lambda *_: apply_eng_res())

        hs_sl.bind(value=lambda _, v: (
            setattr(self, "sf_hash", int(v)),
            setattr(hs_lbl, "text", f"置換表記憶體 (Hash)：{int(v)} MB"),
        ))
        hs_sl.bind(on_touch_up=lambda *_: apply_eng_res())

        gl.add_widget(th_lbl)
        gl.add_widget(th_sl)
        gl.add_widget(hs_lbl)
        gl.add_widget(hs_sl)
        mv.open()

    def open_rank(self):
        mv, body = make_modal("Elo 戰績排行", 0.78)
        d = self.data
        tot = d["w"] + d["l"] + d["d"]
        wr = (d["w"] / tot * 100) if tot else 0.0
        body.add_widget(mk_lbl(f"目前 {d['elo']} | 最高 {d['peak']} | 勝率 {wr:.1f}%", GREEN, "13sp", bold=True, size_hint_y=None, height=dp(32)))
        sv = ScrollView()
        gl = BoxLayout(orientation="vertical", size_hint_y=None, spacing=dp(4))
        gl.bind(minimum_height=gl.setter("height"))
        for it in d["hist"][:40]:
            gl.add_widget(mk_lbl(f"{it['t']} | {it['p']} | {it['out']} | Elo {it['elo']} ({it['diff']})", FG, "11sp", size_hint_y=None, height=dp(24)))
        sv.add_widget(gl)
        body.add_widget(sv)
        mv.open()

    def open_history(self):
        mv, body = make_modal("歷史對局紀錄", 0.82)
        sv = ScrollView()
        gl = BoxLayout(orientation="vertical", size_hint_y=None, spacing=dp(5))
        gl.bind(minimum_height=gl.setter("height"))
        for g in self.games:
            btn = mk_btn(
                f"{g['t']}  {g['p']}  ({g['res']}, {g['n']}手)",
                lambda pgn=g["pgn"], title=g["p"]: (mv.dismiss(), self.show_review(pgn, title)),
                CARD2, FG, "11sp", size_hint_y=None, height=dp(40)
            )
            gl.add_widget(btn)
        if not self.games:
            gl.add_widget(mk_lbl("尚無歷史紀錄", MUTED, "12sp", size_hint_y=None, height=dp(30)))
        sv.add_widget(gl)
        body.add_widget(sv)
        mv.open()

    def review_now(self):
        if not self.board.move_stack:
            self.status_lbl.text = "目前沒有棋步可回顧"
            return
        res = game_result(self.board) if game_over(self.board) else "*"
        self.show_review(self.build_pgn(self.board, res), "目前這一局")

    def show_review(self, pgn_text, title="回顧"):
        game = chess.pgn.read_game(io.StringIO(pgn_text))
        moves = list(game.mainline_moves()) if game else []
        if not moves:
            self.status_lbl.text = "PGN 讀不出棋步"
            return
        N = len(moves)
        st = {"i": 0, "infos": None, "res": None, "busy": False}
        mv, body = make_modal(f"回顧：{title}", 0.94)

        def board_at(idx):
            b = chess.Board()
            for m in moves[:idx]:
                b.push(m)
            return b

        info_lbl = mk_lbl(f"第 0 / {N} 步", ACCENT, "12sp", size_hint_y=None, height=dp(24))
        body.add_widget(info_lbl)

        bv = BoardView(
            lambda: {
                "board": board_at(st["i"]), "flip": False,
                "last": moves[st["i"] - 1] if st["i"] > 0 else None,
                "light": self.light, "dark": self.dark,
                "badge": ({"sq": moves[st["i"] - 1].to_square, "sym": st["res"][st["i"] - 1]["sym"],
                           "color": st["res"][st["i"] - 1]["color"]}
                          if st["res"] and st["i"] > 0 and st["res"][st["i"] - 1]["sym"] else None),
            },
            lambda _: None,
            size_hint_y=None,
        )
        bv.bind(width=lambda w, v: setattr(w, "height", min(v, dp(290))))
        body.add_widget(bv)

        graph = EvalGraph(size_hint_y=None, height=dp(66))
        body.add_widget(graph)

        comment = mk_lbl("按「分析整局」顯示評分曲線與每步評價", "#d0d0d8", "11sp", size_hint_y=None, height=dp(44))
        comment.bind(size=lambda w, v: setattr(w, "text_size", (v[0] - dp(6), None)))
        body.add_widget(comment)

        def show(idx):
            st["i"] = max(0, min(N, idx))
            info_lbl.text = f"第 {st['i']} / {N} 步"
            bv.draw()
            graph.cur = st["i"]
            graph.draw()
            if st["res"] and st["i"] > 0:
                r = st["res"][st["i"] - 1]
                comment.text = r["text"]
                comment.color = hexc(r["color"])

        graph.on_pick = show

        nav = BoxLayout(size_hint_y=None, height=dp(38), spacing=dp(4))
        nav.add_widget(mk_btn("⏮", lambda: show(0), CARD2, FG))
        nav.add_widget(mk_btn("◀", lambda: show(st["i"] - 1), CARD2, FG))
        nav.add_widget(mk_btn("▶", lambda: show(st["i"] + 1), CARD2, FG))
        nav.add_widget(mk_btn("⏭", lambda: show(N), CARD2, FG))
        body.add_widget(nav)

        def run_an():
            if st["busy"] or not self.engine:
                return
            st["busy"] = True
            comment.text = "分析中，請稍候…"
            def job():
                boards = [chess.Board()]
                for m in moves:
                    nb = boards[-1].copy()
                    nb.push(m)
                    boards.append(nb)
                infos = [self.cached_pos(b, self.an_depth) for b in boards]
                res = []
                for i, m in enumerate(moves):
                    bb, aa = boards[i], boards[i + 1]
                    dfn = lambda bb=bb, aa=aa: (self.cached_pos(bb, self.an_deep), self.cached_pos(aa, self.an_deep))
                    res.append(judge_move(bb, m, infos[i], infos[i + 1], dfn, self.an_deep))
                def done():
                    st["busy"] = False
                    st["infos"], st["res"] = infos, res
                    graph.infos, graph.res = infos, res
                    w_acc = [move_accuracy(r["loss"]) for r in res if r["white"]]
                    b_acc = [move_accuracy(r["loss"]) for r in res if not r["white"]]
                    wa = sum(w_acc) / len(w_acc) if w_acc else 0
                    ba = sum(b_acc) / len(b_acc) if b_acc else 0
                    comment.text = f"分析完成｜白方準確度 {wa:.0f}%　黑方準確度 {ba:.0f}%"
                    show(st["i"])
                Clock.schedule_once(lambda *_: done())
            threading.Thread(target=job, daemon=True).start()

        act = BoxLayout(size_hint_y=None, height=dp(40), spacing=dp(4))
        act.add_widget(mk_btn("分析整局", run_an, PURPLE, BG, "12sp"))
        act.add_widget(mk_btn("從此步開副局", lambda: (mv.dismiss(), self.load_position(board_at(st["i"]), False)), ORANGE, BG, "11sp"))
        body.add_widget(act)
        show(0)
        mv.open()

    def open_challenge(self):
        if not self.engine:
            self.status_lbl.text = "挑戰模式需要 Stockfish"
            return
        mv, body = make_modal("好棋挑戰", 0.92)
        st = {"board": chess.Board(), "puz": None, "sel": None, "targets": set(), "busy": False, "solved": 0, "tried": 0}
        sp_type = Spinner(text=next(iter(CHAL_TYPES)), values=tuple(CHAL_TYPES), font_name=FONT, size_hint_y=None, height=dp(36))
        body.add_widget(sp_type)
        info = mk_lbl("按「新題目」由引擎對弈自動產生挑戰題", ACCENT, "12sp", size_hint_y=None, height=dp(36))
        body.add_widget(info)

        def on_tap_puz(sq):
            puz = st["puz"]
            if not puz or st["busy"]:
                return
            b = st["board"]
            if st["sel"] is not None and sq in st["targets"]:
                m = chess.Move(st["sel"], sq)
                p = b.piece_at(st["sel"])
                if p and p.piece_type == chess.PAWN and chess.square_rank(sq) in (0, 7):
                    m.promotion = chess.QUEEN
                if m in b.legal_moves:
                    st["busy"] = True
                    pre = b.copy()
                    b.push(m)
                    st["sel"], st["targets"] = None, set()
                    bv.draw()
                    info.text = "引擎評估中…"
                    def judge():
                        infs = self.engine.analyse(pre.fen(), multipv=1, depth=10, root_moves=[m.uci()])
                        ok = False
                        if infs:
                            inf = infs[0]
                            cp = inf["cp_pov"]
                            if puz["kind"] == "mate":
                                ok = inf["mate_pov"] is not None and 0 < inf["mate_pov"] <= 2
                            elif puz["kind"] == "check":
                                ok = pre.gives_check(m) and cp >= puz["cp"] - 80
                            else:
                                ok = cp >= puz["cp"] - 60
                        def done():
                            st["busy"] = False
                            st["tried"] += 1
                            if ok:
                                st["solved"] += 1
                                info.text = f"答對！最佳解 {puz['best_san']}（{st['solved']}/{st['tried']}）"
                            else:
                                info.text = f"再試試，最佳解是 {puz['best_san']}（{st['solved']}/{st['tried']}）"
                                st["board"] = chess.Board(puz["fen"])
                                bv.draw()
                        Clock.schedule_once(lambda *_: done())
                    threading.Thread(target=judge, daemon=True).start()
                    return
            p = b.piece_at(sq)
            if p and p.color == b.turn:
                st["sel"] = sq
                st["targets"] = {x.to_square for x in b.legal_moves if x.from_square == sq}
            else:
                st["sel"], st["targets"] = None, set()
            bv.draw()

        bv = BoardView(
            lambda: {
                "board": st["board"], "flip": st["board"].turn == chess.BLACK if st["puz"] else False,
                "sel": st["sel"], "targets": st["targets"], "light": self.light, "dark": self.dark,
            },
            on_tap_puz,
            size_hint_y=None,
        )
        bv.bind(width=lambda w, v: setattr(w, "height", min(v, dp(310))))
        body.add_widget(bv)

        def gen_puz():
            if st["busy"]:
                return
            st["busy"] = True
            kind = CHAL_TYPES[sp_type.text]
            info.text = "引擎搜尋題目中…"
            def job():
                found = None
                for _ in range(4):
                    b = chess.Board()
                    for ply in range(60):
                        if b.is_game_over():
                            break
                        if ply >= 8:
                            infs = self.engine.analyse(b.fen(), multipv=2, depth=8)
                            if infs:
                                top = infs[0]
                                cp = top["cp_pov"]
                                sec = infs[1]["cp_pov"] if len(infs) > 1 else -10000
                                best = top["pv"][0]
                                ok = (
                                    (kind == "mate" and top["mate_pov"] in (1, 2))
                                    or (kind == "check" and b.gives_check(best) and cp >= 150 and cp - sec >= 100)
                                    or (kind == "best" and cp >= 150 and cp - sec >= 200)
                                )
                                if ok:
                                    found = {"fen": b.fen(), "kind": kind, "best": best.uci(), "best_san": b.san(best), "cp": cp}
                                    break
                        if ply < 6 or random.random() < 0.25:
                            b.push(random.choice(list(b.legal_moves)))
                        else:
                            u = self.engine.play(b.fen(), 2, 100)
                            if not u:
                                break
                            b.push_uci(u)
                    if found:
                        break
                def done():
                    st["busy"] = False
                    if found:
                        st["puz"] = found
                        st["board"] = chess.Board(found["fen"])
                        st["sel"], st["targets"] = None, set()
                        bv.draw()
                        info.text = f"輪到{'白方' if st['board'].turn else '黑方'}，找出最佳步！"
                    else:
                        info.text = "沒找到合適題目，請再按一次「新題目」"
                Clock.schedule_once(lambda *_: done())
            threading.Thread(target=job, daemon=True).start()

        row = BoxLayout(size_hint_y=None, height=dp(42), spacing=dp(4))
        row.add_widget(mk_btn("新題目", gen_puz, GREEN, BG, "12sp"))
        row.add_widget(mk_btn("提示", lambda: (
            st.__setitem__("sel", chess.Move.from_uci(st["puz"]["best"]).from_square),
            bv.draw()
        ) if st["puz"] else None, CARD2, FG, "12sp"))
        row.add_widget(mk_btn("看答案", lambda: (
            setattr(info, "text", f"答案：{st['puz']['best_san']}")
        ) if st["puz"] else None, ORANGE, BG, "12sp"))
        body.add_widget(row)
        mv.open()

    def open_board_editor(self):
        mv, body = make_modal("棋盤編輯器", 0.94)
        st = {
            "board": self.active_board().copy(),
            "tool": chess.Piece(chess.PAWN, chess.WHITE),  # None = 橡皮擦
            "flip": self.flipped(),
        }
        st["board"].clear_stack()

        info = mk_lbl("選好棋子後，點棋盤格子擺放", ACCENT, "12sp", size_hint_y=None, height=dp(24))
        body.add_widget(info)

        def on_tap_edit(sq):
            b = st["board"]
            tool = st["tool"]
            if tool is None:
                b.remove_piece_at(sq)
            else:
                b.set_piece_at(sq, tool)
            bv.draw()
            sync_fen()

        bv = BoardView(
            lambda: {
                "board": st["board"], "flip": st["flip"],
                "light": self.light, "dark": self.dark,
            },
            on_tap_edit,
            size_hint_y=None,
        )
        bv.bind(width=lambda w, v: setattr(w, "height", min(v, dp(290))))
        body.add_widget(bv)

        # 棋子工具列（白方 / 黑方 / 橡皮擦）
        palette_btns = []

        def select_tool(tool, label):
            st["tool"] = tool
            info.text = f"目前工具：{label}"
            for btn, t in palette_btns:
                is_sel = (btn_t == tool) if (btn_t := t) is not None or tool is not None else True
                if t == tool:
                    set_btn_color(btn, PURPLE, BG)
                else:
                    set_btn_color(btn, CARD2, FG)

        w_row = BoxLayout(size_hint_y=None, height=dp(34), spacing=dp(3))
        b_row = BoxLayout(size_hint_y=None, height=dp(34), spacing=dp(3))
        pieces_def = [
            (chess.KING, "王"), (chess.QUEEN, "后"), (chess.ROOK, "車"),
            (chess.BISHOP, "象"), (chess.KNIGHT, "馬"), (chess.PAWN, "兵"),
        ]
        for pt, name in pieces_def:
            wp = chess.Piece(pt, chess.WHITE)
            wb = mk_btn(f"白{name}", lambda p=wp, n=name: select_tool(p, f"白{n}"), CARD2, FG, "11sp")
            palette_btns.append((wb, wp))
            w_row.add_widget(wb)

            bp = chess.Piece(pt, chess.BLACK)
            bb = mk_btn(f"黑{name}", lambda p=bp, n=name: select_tool(p, f"黑{n}"), CARD2, FG, "11sp")
            palette_btns.append((bb, bp))
            b_row.add_widget(bb)
        body.add_widget(w_row)
        body.add_widget(b_row)

        # 工具控制列（橡皮擦 / 輪到誰 / 翻轉 / 清空 / 初始）
        ctrl_row = BoxLayout(size_hint_y=None, height=dp(34), spacing=dp(3))
        eraser_btn = mk_btn("橡皮擦", lambda: select_tool(None, "橡皮擦（點擊移除棋子）"), CARD2, FG, "11sp")
        palette_btns.append((eraser_btn, None))
        ctrl_row.add_widget(eraser_btn)

        turn_btn = mk_btn("", None, CARD2, ACCENT, "11sp")

        def refresh_turn():
            turn_btn.text = f"輪到：{'白' if st['board'].turn else '黑'}"

        def toggle_turn():
            st["board"].turn = not st["board"].turn
            refresh_turn()
            sync_fen()

        turn_btn.bind(on_release=lambda _: toggle_turn())
        ctrl_row.add_widget(turn_btn)

        def flip_view():
            st["flip"] = not st["flip"]
            bv.draw()

        def clear_board():
            st["board"].clear_board()
            st["board"].castling_rights = 0
            st["board"].ep_square = None
            bv.draw()
            refresh_castling()
            sync_fen()

        def reset_start():
            st["board"] = chess.Board()
            bv.draw()
            refresh_turn()
            refresh_castling()
            sync_fen()

        ctrl_row.add_widget(mk_btn("翻轉", flip_view, CARD2, FG, "11sp"))
        ctrl_row.add_widget(mk_btn("清空", clear_board, RED, FG, "11sp"))
        ctrl_row.add_widget(mk_btn("初始", reset_start, CARD2, FG, "11sp"))
        body.add_widget(ctrl_row)

        # 王車易位權設定
        castle_row = BoxLayout(size_hint_y=None, height=dp(30), spacing=dp(3))
        castle_row.add_widget(mk_lbl("易位：", FG, "11sp", size_hint_x=None, width=dp(42)))
        castle_btns = {}
        castle_defs = [
            ("K", "白短", chess.BB_H1),
            ("Q", "白長", chess.BB_A1),
            ("k", "黑短", chess.BB_H8),
            ("q", "黑長", chess.BB_A8),
        ]

        def refresh_castling():
            cr = st["board"].castling_rights
            for key, (_k, _lbl, mask) in zip([d[0] for d in castle_defs], castle_defs):
                active = bool(cr & mask)
                set_btn_color(castle_btns[key], ACCENT if active else CARD2, BG if active else FG)

        def toggle_castle(mask):
            st["board"].castling_rights ^= mask
            refresh_castling()
            sync_fen()

        for key, lbl_txt, mask in castle_defs:
            cb = mk_btn(lbl_txt, lambda m=mask: toggle_castle(m), CARD2, FG, "10sp")
            castle_btns[key] = cb
            castle_row.add_widget(cb)
        body.add_widget(castle_row)

        # FEN 顯示與貼上載入
        fen_row = BoxLayout(size_hint_y=None, height=dp(34), spacing=dp(3))
        fen_in = TextInput(
            text=st["board"].fen(), multiline=False, font_name=FONT,
            background_color=hexc(CARD), foreground_color=hexc(FG), font_size="10sp",
        )

        def sync_fen():
            fen_in.text = st["board"].fen()

        def load_fen():
            txt = fen_in.text.strip()
            try:
                nb = chess.Board(txt)
                st["board"] = nb
                bv.draw()
                refresh_turn()
                refresh_castling()
                info.text = "已載入 FEN"
            except Exception:
                info.text = "FEN 格式錯誤，請檢查後再試"

        def copy_ed_fen():
            Clipboard.copy(st["board"].fen())
            info.text = "已複製目前 FEN"

        fen_row.add_widget(fen_in)
        fen_row.add_widget(mk_btn("載入", load_fen, CARD2, ACCENT, "10sp", size_hint_x=None, width=dp(44)))
        fen_row.add_widget(mk_btn("複製", copy_ed_fen, CARD2, FG, "10sp", size_hint_x=None, width=dp(44)))
        body.add_widget(fen_row)

        # 套用到主棋盤
        def apply_board():
            b = st["board"].copy()
            # 自動清掉不符合棋子位置的易位權，避免 Stockfish 報錯
            b.castling_rights = b.clean_castling_rights()
            wk = len(b.pieces(chess.KING, chess.WHITE))
            bk = len(b.pieces(chess.KING, chess.BLACK))
            if wk != 1 or bk != 1:
                info.text = "白方與黑方都必須剛好有 1 個國王"
                return
            bad_pawns = any(
                chess.square_rank(sq) in (0, 7)
                for sq in list(b.pieces(chess.PAWN, chess.WHITE)) + list(b.pieces(chess.PAWN, chess.BLACK))
            )
            if bad_pawns:
                info.text = "士兵不能放在第 1 橫排或第 8 橫排"
                return
            if not b.is_valid():
                info.text = "局面不合法（例如非走子方國王正在被將軍）"
                return
            mv.dismiss()
            self.load_position(b, autostart=False)
            self.status_lbl.text = "已套用編輯器局面，按「開始」對戰"

        body.add_widget(mk_btn("套用到主棋盤", apply_board, GREEN, BG, "13sp", size_hint_y=None, height=dp(42)))

        refresh_turn()
        refresh_castling()
        select_tool(st["tool"], "白兵")
        mv.open()

class ChessApp(App):
    def build(self):
        Window.clearcolor = hexc(BG)
        return ChessRoot(self.user_data_dir)

    def on_stop(self):
        if hasattr(self.root, "archive_current"):
            self.root.archive_current()
        if hasattr(self.root, "engine") and self.root.engine:
            self.root.engine.close()


if __name__ == "__main__":
    ChessApp().run()
