@echo off
REM ==========================================================
REM  Builds MCManager.exe - a native Windows app (no console).
REM  Put this file in the same folder as mcmanager.py, then
REM  double-click it. Needs Python 3.9+ from python.org.
REM ==========================================================
cd /d "%~dp0"

echo Installing build tools and dependencies...
py -m pip install --upgrade pip
py -m pip install --upgrade pywebview psutil Pillow pyinstaller
if errorlevel 1 goto failed

set ICON=
if exist mcmanager.ico set ICON=--icon mcmanager.ico

echo.
echo Building MCManager.exe...
py -m PyInstaller --noconsole --onefile --clean --name MCManager %ICON% mcmanager.py
if errorlevel 1 goto failed

echo.
echo ==========================================================
echo  Done!  Your app is at:  dist\MCManager.exe
echo  Copy that single file anywhere and double-click it.
echo ==========================================================
if exist packs xcopy /E /I /Y packs dist\packs >nul
if exist runtime xcopy /E /I /Y runtime dist\runtime >nul
pause
exit /b 0

:failed
echo.
echo Build failed. Scroll up to see the error.
pause
exit /b 1
