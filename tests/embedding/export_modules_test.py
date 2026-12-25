"""Exports of a session that imports a compiled module (docs/embedding.md).

    python3 tests/embedding/export_modules_test.py path/to/export_modules \
        path/to/piac module.pia [piac target flags...]
"""

import os
import subprocess
import sys
import tempfile

program, piac, source, *target = sys.argv[1:]
with tempfile.TemporaryDirectory() as out:
    obj = os.path.join(out, "module.o")
    for flags in (["--emit=interface", "-o", out],
                  ["--emit=obj", *target, "-o", obj]):
        subprocess.run([piac, *flags, source], check=True)
    sys.exit(subprocess.run([program, out, obj]).returncode)
