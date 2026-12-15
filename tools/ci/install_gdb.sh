#!/usr/bin/env bash
# Installs gdb on a Linux CI runner for the debugger test (#658), without
# letting a flaky package mirror fail the job (#1451).
#
#   tools/ci/install_gdb.sh <deb dir>
#
# <deb dir> holds the .deb files gdb needs on this runner image, kept by
# the actions cache between runs. When it has them, gdb installs from them
# with no network. Otherwise the packages are downloaded, with retries, from
# the Ubuntu archive alone: the runner also lists packages.microsoft.com and
# other vendors' repositories, whose 403s and timeouts once failed the whole
# job though every test had passed. The files are moved into <deb dir> only
# once all of them have downloaded, so the cache never keeps a partial set.
#
# The cache key names the runner image's version, so the files are exactly
# the packages that image lacks, and installing them downgrades nothing.
set -euo pipefail

if [ $# -ne 1 ]; then
  echo "usage: $0 <deb dir>" >&2
  exit 2
fi
debs=$1

if command -v gdb > /dev/null; then
  echo "gdb is already installed"
  exit 0
fi

sudo_=sudo
[ "$(id -u)" = 0 ] && sudo_=

install_from() {
  # dpkg takes the whole set at once, so the order of dependencies does
  # not matter.
  $sudo_ timeout 120 dpkg -i "$1"/*.deb > /dev/null && command -v gdb > /dev/null
}

if compgen -G "$debs/*.deb" > /dev/null; then
  echo "installing gdb from the cached packages in $debs"
  if install_from "$debs"; then
    exit 0
  fi
  echo "the cached packages did not install; downloading them again"
  rm -rf "$debs"
fi

# Only the Ubuntu archive's sources, in a directory of their own. GitHub's
# runners name the archive through a mirror list
# (mirror+file:/etc/apt/apt-mirrors.txt) rather than by host, so a source
# signed with the Ubuntu archive's key counts too.
work=$(mktemp -d)
chmod 755 "$work"  # apt downloads as the _apt user
trap '$sudo_ rm -rf "$work"' EXIT
mkdir -p "$work/sources.list.d" "$work/lists/partial" "$work/archives/partial"
found=0
for f in /etc/apt/sources.list /etc/apt/sources.list.d/*; do
  [ -f "$f" ] || continue
  if grep -Eq '^[^#]*((archive|security|ports)\.ubuntu\.com|ubuntu-archive-keyring|apt-mirrors\.txt)' "$f"; then
    case $f in
      */sources.list) cp "$f" "$work/sources.list.d/ubuntu.list" ;;
      *) cp "$f" "$work/sources.list.d/" ;;
    esac
    found=1
  fi
done
if [ "$found" = 0 ]; then
  echo "no Ubuntu archive sources in /etc/apt" >&2
  exit 1
fi

apt_opts=(
  -o "Dir::Etc::sourcelist=/dev/null"
  -o "Dir::Etc::sourceparts=$work/sources.list.d"
  -o "Dir::State::lists=$work/lists"
  -o "Dir::Cache::archives=$work/archives"
  -o "DPkg::Lock::Timeout=60"
  -o "Acquire::Retries=3"
  -o "Acquire::http::Timeout=30"
  -qq
)

# Three tries, 10 and 30 seconds apart. Each part is bounded, so the step
# never sits silent until its own timeout.
attempt() {
  local delay
  for delay in 10 30 0; do
    if "$@"; then
      return 0
    fi
    [ "$delay" = 0 ] && break
    echo "failed; retrying in ${delay}s"
    sleep "$delay"
  done
  return 1
}

echo "downloading gdb's packages from the Ubuntu archive"
attempt $sudo_ timeout 60 apt-get "${apt_opts[@]}" update > /dev/null
# The lists apt-get update just wrote describe only the Ubuntu archive, and
# --download-only fetches just what this image lacks.
attempt $sudo_ timeout 120 apt-get "${apt_opts[@]}" install -y --download-only \
  --no-install-recommends gdb > /dev/null

mkdir -p "$debs"
$sudo_ chmod -R a+r "$work/archives"
cp "$work"/archives/*.deb "$debs/"
echo "installing $(ls "$debs" | wc -l) packages"
install_from "$debs"
