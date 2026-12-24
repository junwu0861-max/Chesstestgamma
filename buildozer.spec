[app]
title = 西洋棋對戰台
package.name = chessbattle
package.domain = org.example
source.dir = .
source.include_exts = py,ttf,png,json
version = 0.3
requirements = python3,kivy,pyjnius,chess
orientation = portrait
icon.filename = %(source.dir)s/icon.png
android.presplash_color = #1e1e2e
android.api = 34
android.minapi = 29
android.archs = arm64-v8a
android.add_libs_arm64_v8a = libs/arm64/*.so
android.accept_sdk_license = True

[buildozer]
log_level = 2
