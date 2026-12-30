#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/lean/erdos461"
if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe|ofReduceBool|ofReduceNat|trustCompiler)\b' ./*.lean; then
    exit 1
fi
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    lake exe cache get
fi
modules=(Tail461 Radical461 Patterns461 Band461)
lake build "${modules[@]}"
for mod in "${modules[@]}"; do
    lake env leanchecker "$mod"
done
python3 -c '
import json, pathlib, re, subprocess, tempfile
for pkg in json.loads(pathlib.Path("lake-manifest.json").read_text())["packages"]:
    path = pathlib.Path(".lake/packages") / pkg["name"]
    def git(*args):
        return subprocess.check_output(["git", "-C", path, *args], text=True).strip()
    if git("rev-parse", "HEAD") != pkg["rev"] or git("status", "--porcelain", "-uno"):
        raise SystemExit(f"Dependency mismatch in {path}")
names = pathlib.Path("theorems.txt").read_text().splitlines()
if len(names) != 15 or len(set(names)) != 15:
    raise SystemExit("Expected 15 distinct audit targets")
source = "import Patterns461\nimport Band461\n"
source += "".join(f"#print axioms {name}\n" for name in names)
with tempfile.TemporaryDirectory() as work:
    audit = pathlib.Path(work) / "Audit.lean"
    audit.write_text(source)
    result = subprocess.run(["lake", "env", "lean", audit], stdout=subprocess.PIPE, text=True)
    print(result.stdout, end="")
    result.check_returncode()
output = " ".join(result.stdout.split())
for name in names:
    matches = re.findall(r"\x27" + re.escape(name) + r"\x27 depends on axioms: \[([^\]]+)\]", output)
    if len(matches) != 1 or set(matches[0].split(", ")) != {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Unexpected axiom report for {name}")
print("Verified all 15 axiom reports")
'
