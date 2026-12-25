#!/bin/sh
# What coal says about a coal.toml: which line is wrong and why, for each
# thing its reader refuses, and that it takes a full one.
set -eu
coal=$(pwd)/$1
work=${TEST_TMPDIR:-$(mktemp -d)}
export COAL_HOME="$work/home"
cd "$work"
bad=0

# wants <words>: coal check says them about the coal.toml on its input.
wants() {
  cat >coal.toml
  "$coal" check >log 2>&1 && { echo "FAIL: it takes a file it should refuse ($1)"; bad=1; }
  grep -qF -- "$1" log || {
    echo "FAIL: it does not say: $1"
    cat coal.toml log
    bad=1
  }
}

head='[package]
name = "t"
version = "0.1.0"
modules = "T"
main = "T.Main"'

printf "# nothing\n" | wants "there is no [package]"
wants "coal.toml is empty, cannot be read" </dev/null
printf '[package]\nversion = "1"\nmodules = "T"\n' | wants "the package has no name"
printf '[package]\nname = "t"\nmodules = "T"\n' | wants "the package has no version"
printf '[package]\nname = "t"\nversion = "1"\n' | wants "the package has no modules"
printf '[package]\nname = ""\n' | wants "coal.toml:2: this is empty"
printf '[package]\nname = "a"\nname = "b"\n' | wants "coal.toml:3: this is given twice"
printf '[package]\n[package]\n' | wants "coal.toml:2: this is given twice"
printf '[package]\ncolour = "red"\n' | wants "coal.toml:2: there is no such key"
printf '\n[packages]\n' | wants "coal.toml:2: there is no such table"
printf '[package]\nname = t\n' | wants "coal.toml:2: this is not TOML that coal reads"
printf '[package]\nmodules = ["T"]\n' | wants "coal.toml:2: this is not TOML that coal reads"
printf '[package]\nname = "t\n' | wants "coal.toml:2: this is not TOML that coal reads"
printf '[package]\nmodules = "t.main"\n' | wants "coal.toml:2: this is not a module's name"
printf '[package]\nmodules = "../T"\n' | wants "coal.toml:2: this is not a module's name"
printf '[package]\nname = "t"\nversion = "1"\nmodules = "T"\nmain = "U"\n' | wants "main is not one of the package's modules"
printf '%s\n[dependencies]\nm = { tag = "v1" }\n' "$head" | wants "a dependency has either a path or a git"
printf '%s\n[dependencies]\nm = { path = "../m", git = "https://x" }\n' "$head" | wants "a dependency has either a path or a git"
printf '%s\n[dependencies]\nm = { git = "https://x" }\n' "$head" | wants "a git dependency has either a tag or a commit"
printf '%s\n[[allow-unproved]]\nreason = "later"\n' "$head" | wants "an accepted goal names the goal"
printf '%s\n[[allow-unproved]]\ngoal = "T.Main.f"\n' "$head" | wants "an accepted goal gives a reason"

printf '%s\n[[c]]\nreason = "ours"\n' "$head" | wants "coal.toml:6: C code has either a source or a library"
printf '%s\n[[c]]\nsource = "c/a.c"\nlibrary = "c/a.a"\nreason = "ours"\n' "$head" | wants "C code has either a source or a library"
printf '%s\n[[c]]\nsource = "c/a.c"\n' "$head" | wants "C code gives a reason to trust it"
for f in a.c src/a.c /c/a.c c/../a.c c/.c c/-a.c c//a.c "c/a b.c" c/a.cc c/a.so c/; do
  printf '%s\n[[c]]\nsource = "%s"\n' "$head" "$f" | wants "coal.toml:7: this is not a C file in c/"
done
for f in c/a.c c/a.so libz.a ../libz.a; do
  printf '%s\n[[c]]\nlibrary = "%s"\n' "$head" "$f" | wants "coal.toml:7: this is not a library in c/"
done

# A full one, with comments and blank lines, is read to its end: what stops
# coal is the next thing it needs, a piac, which this test does not give it.
wants "coal: cannot ask piac for its signature" <<'EOF'
# A comment.
[package]
name = "t"            # and another
version = "0.1.0"
modules = "T"
main = "T.Main"

[dependencies]
near = { path = "../near" }
far = { git = "https://example.com/far", commit = "0123456789012345678901234567890123456789", trust-c = "read by us" }

[[c]]
source = "c/sub-dir/glue_1.c"
reason = "ours"

[[c]]
library = "c/libz.a"
reason = "zlib"

[[allow-unproved]]
goal = "T.Main.f"
reason = "the bound is proved in the next release"
EOF
[ "$bad" = 0 ] && echo "ok"
exit "$bad"
