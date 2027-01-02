#!/bin/sh
# Sets the iMac up to run the macOS tests at night (tools/imac/macos_tests.py):
#
#     sudo sh tools/imac/install_tests.sh              # install, or update
#     sudo sh tools/imac/install_tests.sh --uninstall  # remove all of it
#
# It makes a hidden account, `pia-ci`, that is not an administrator; keeps it
# out of everyone's home folder with an access-control entry on each; asks for
# the two keys the tests use and keeps them in that account; clones the
# repository there; and starts a launchd job, dev.pia-lang.macos-tests, that
# runs as that account, whoever is logged in.
set -eu

name=pia-ci
home=/Users/$name
label=dev.pia-lang.macos-tests
plist=/Library/LaunchDaemons/$label.plist
queue=/Users/Shared/pia-bazelq
here=$(cd "$(dirname "$0")" && pwd)

[ "$(uname)" = Darwin ] || { echo "this is for the iMac" >&2; exit 1; }
[ "$(id -u)" = 0 ] || { echo "run it with sudo" >&2; exit 1; }
owner=${SUDO_USER:?run it with sudo from your own account}
# pia-ci cannot read the folder this was started from, and git needs to.
cd /

deny="user:$name deny list,search"
# The home folder of every other account, one a line.
homes() {
  for folder in /Users/*/; do
    case "$folder" in
      /Users/Shared/|/Users/Guest/|"$home/") ;;
      *) echo "$folder" ;;
    esac
  done
}

if [ "${1:-}" = --uninstall ]; then
  launchctl bootout "system/$label" 2>/dev/null || true
  rm -f "$plist"
  # Only the account this script made: it names itself in RealName.
  if dscl . -read "/Users/$name" RealName 2>/dev/null | grep -q "Pia CI"; then
    for folder in $(homes); do
      chmod -a "$deny" "$folder" 2>/dev/null || true
    done
    sysadminctl -deleteUser "$name"
  fi
  dseditgroup -o delete "$name" 2>/dev/null || true
  echo "Removed. $queue is left: the build queue of your own account uses it."
  exit 0
fi

if ! id "$name" >/dev/null 2>&1; then
  dseditgroup -o create -r "Pia CI" "$name"
  gid=$(dscl . -read "/Groups/$name" PrimaryGroupID | awk '{print $2}')
  # Nobody logs in to it, so nobody needs the password.
  sysadminctl -addUser "$name" -fullName "Pia CI" -GID "$gid" -home "$home" \
    -shell /bin/zsh -password "$(openssl rand -base64 30)"
  dscl . -create "/Users/$name" IsHidden 1
fi
mkdir -p "$home/.config" "$home/state" "$home/scratch" "$home/bin"
chown -R "$name:$name" "$home/.config" "$home/state" "$home/scratch" "$home/bin"
chown "$name:$name" "$home"
chmod 700 "$home"

# macOS counts every local account in `staff`, whatever its own group, and home
# folders are open to staff. So each one gets an entry that keeps this account
# out, and the install stops if it can still list one.
for folder in $(homes); do
  chmod +a "$deny" "$folder"
  if sudo -u "$name" ls "$folder" >/dev/null 2>&1; then
    echo "$name can still list $folder, so nothing was started." >&2
    exit 1
  fi
done

# One build queue for both accounts (tools/imac/bazelq).
mkdir -p "$queue/tickets"
chmod 1777 "$queue"
chmod 777 "$queue/tickets"
for f in lock counter slots; do
  [ -e "$queue/$f" ] || : > "$queue/$f"
  chmod 666 "$queue/$f"
done
[ -s "$queue/slots" ] || echo 1 > "$queue/slots"
sudo -u "$owner" sh "$here/install.sh"
install -o "$name" -g "$name" -m 755 "$here/bazelq" "$home/bin/bazelq"

secrets=$home/.config/pia-ci.json
if [ ! -s "$secrets" ]; then
  trap 'stty echo' EXIT
  stty -echo
  printf 'GitHub token (fine-grained, this repository only, commit statuses: read and write): '
  read -r github; echo
  printf 'BuildBuddy API key, read-only, for the results page (Enter for none): '
  read -r buildbuddy; echo
  stty echo
  trap - EXIT
  [ -n "$github" ] || { echo "a GitHub token is needed to report results" >&2; exit 1; }
  # Through the environment, so that neither key is in a process's arguments.
  (umask 077; GITHUB_KEY=$github BUILDBUDDY_KEY=$buildbuddy /usr/bin/python3 -c '
import json, os
print(json.dumps({"github": os.environ["GITHUB_KEY"], "buildbuddy": os.environ["BUILDBUDDY_KEY"]}))' > "$secrets")
  chown "$name:$name" "$secrets"
fi

[ -d "$home/pia-lang/.git" ] ||
  sudo -u "$name" -H git clone --quiet https://github.com/pia-language/pia-lang.git "$home/pia-lang"
install -o "$name" -g "$name" -m 644 "$here/macos_tests.py" "$home/macos_tests.py"

cat > "$plist" <<EOF
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0">
<dict>
  <key>Label</key><string>$label</string>
  <key>UserName</key><string>$name</string>
  <key>GroupName</key><string>$name</string>
  <key>ProgramArguments</key>
  <array><string>/usr/bin/python3</string><string>$home/macos_tests.py</string></array>
  <key>EnvironmentVariables</key>
  <dict>
    <key>HOME</key><string>$home</string>
    <key>USER</key><string>$name</string>
    <key>PATH</key><string>$home/bin:/opt/homebrew/bin:/usr/bin:/bin:/usr/sbin:/sbin</string>
  </dict>
  <key>WorkingDirectory</key><string>$home</string>
  <key>StartInterval</key><integer>600</integer>
  <key>StandardOutPath</key><string>$home/state/runs.log</string>
  <key>StandardErrorPath</key><string>$home/state/runs.log</string>
</dict>
</plist>
EOF
chown root:wheel "$plist"
chmod 644 "$plist"

echo "What it would do now:"
sudo -u "$name" -H /usr/bin/python3 "$home/macos_tests.py" --dry-run
launchctl bootout "system/$label" 2>/dev/null || true
launchctl bootstrap system "$plist"
echo "Installed. It starts between 11 PM and 6 AM once the iMac has been idle for 15 minutes."
