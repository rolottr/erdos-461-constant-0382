#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/gate0"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 verify.py --self-test
python3 verify.py --write-constants "$work/constants.json" | tee "$work/output"
cmp constants.json "$work/constants.json"
python3 -c '
import hashlib, json, pathlib, sys
receipt = json.loads(pathlib.Path("gate0_receipt.json").read_text())
for path, field in [("verify.py", "script_sha256"), (sys.argv[1], "stdout_sha256")]:
    if hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest() != receipt[field]:
        raise SystemExit(f"Receipt mismatch for {field}")
if receipt["status"] != "pass" or receipt["exit_code"] != 0:
    raise SystemExit("Failed receipt")
print("Gate 0 receipt and constants verified")
' "$work/output"
