# Illustra Mobile

## ফাইল কোথায় থাকবে (GitHub রিপোর root-এ)
index.html, app.js, manifest.webmanifest, sw.js, icon-192.png, icon-512.png, icon-maskable.png, icon-1024.png, package.json, capacitor.config.json, .gitignore

## .github/workflows/ ফোল্ডারে
android.yml (Debug APK বানায়, artifact নাম Illustra-APK), pages.yml (ওয়েব অ্যাপ)

## APK বানানো
GitHub রিপো → Actions → "Build Android APK" → Run workflow। শেষ হলে নিচে Artifacts-এ `Illustra-APK` নামান।
APK-র পথ: android/app/build/outputs/apk/debug/app-debug.apk
