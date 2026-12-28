#!/bin/sh
# Runs, in about a minute, the checks CI would fail a push on that need no
# Bazel: run it before every push. Nearly half the red runs on this
# repository were one of these (codemap, docs coverage, style, migrate,
# skills, the docs build), each a CI round trip of ten minutes or more.
#
#   tools/precheck.sh [<base>]      # default base: origin/main
#
# 1. merge conflict markers left in tracked files
# 2. tools/codemap/check.py, tools/skills/check.py, tools/docs/check.py,
#    tools/timing/table.py --check
# 3. tools/docs/book.py and tools/migrate/check.py against <base> (their
#    PR-description escapes, `no-book: <why>` and `no-migration: <why>`,
#    are read from $PR_BODY when set)
# 4. git clang-format --diff on the C++ lines changed since <base>
# 5. every ```ocaml and ```console example in the changed skills and docs
#    pages that tests/docs/BUILD.bazel tests, with a prebuilt piac
#    (tools/cloud/fetch-piac.sh, or $PIAC/$PIA when set)
# 6. mkdocs build --strict, when mkdocs is installed and docs changed
#
# It prints one line per step and the failures in full, and exits 1 if any
# step failed. Bazel tests, proofs of lib/ and tests/, and the proof-cost
# gate still need CI or `bazel test --config=cloud <target>`.
set -u

base=${1:-origin/main}
cd "$(git rev-parse --show-toplevel)"
status=0
changed=$(git diff --name-only --diff-filter=d "$(git merge-base "$base" HEAD)" -- ; git ls-files --others --exclude-standard)

step() {
  name=$1
  shift
  out=$("$@" 2>&1)
  if [ $? -eq 0 ]; then
    echo "ok    $name"
  else
    echo "FAIL  $name"
    echo "$out" | sed 's/^/      /'
    status=1
  fi
}

step "no conflict markers" sh -c '! git grep -n -I -e "^<<<<<<< " -e "^>>>>>>> " -- . ":!*.patch"'
step "codemap" python3 tools/codemap/check.py
step "skills" python3 tools/skills/check.py
step "timing" python3 tools/timing/table.py --check
step "docs coverage" python3 tools/docs/check.py
step "book" python3 tools/docs/book.py --base="$base"
step "migration rule" python3 tools/migrate/check.py --base="$base"
if echo "$changed" | grep -qE '^(tools|tests)/bench/'; then
  step "bench tools" python3 tests/bench/ratchet_test.py
fi

if echo "$changed" | grep -qE '\.(cpp|h)$'; then
  if command -v git-clang-format >/dev/null 2>&1; then
    step "clang-format" sh -c "git clang-format --diff '$base' -- '*.cpp' '*.h' | grep -v '^no modified files' | grep -v 'did not modify' | (! grep .)"
  else
    echo "skip  clang-format (pip install clang-format==18.1.8)"
  fi
fi

# The Markdown files a doc test reads: skills and docs pages named in
# tests/docs/BUILD.bazel.
pages=$(echo "$changed" | grep -E '\.md$' | while read -r f; do
  case $f in */*) label="//${f%%/*}:${f#*/}" ;; *) label="//:$f" ;; esac
  grep -qF "\"$label\"" tests/docs/BUILD.bazel && echo "$f"
done)
if [ -n "$pages" ]; then
  if [ -z "${PIAC:-}" ]; then
    bin=$(tools/cloud/fetch-piac.sh 2>/dev/null) && PIAC=$bin/piac && PIA=$bin/pia
  fi
  if [ -n "${PIAC:-}" ]; then
    # A page's console blocks show the piac it runs: a stale prebuilt piac
    # can differ from your branch's, so a failure here can be the binary's.
    # shellcheck disable=SC2086
    step "doc examples: $(echo $pages)" python3 tests/docs/doc_examples_test.py "$PIAC" --pia "${PIA:-$PIAC}" $pages
  else
    echo "skip  doc examples (no prebuilt piac: tools/cloud/fetch-piac.sh)"
  fi
fi

if echo "$changed" | grep -qE '^(docs/|mkdocs\.yml)'; then
  if command -v mkdocs >/dev/null 2>&1; then
    site=$(mktemp -d)
    step "mkdocs build --strict" mkdocs build --strict --site-dir "$site"
    rm -rf "$site"
  else
    echo "skip  mkdocs build (pip install -r tools/docs/requirements.txt)"
  fi
fi

exit $status
