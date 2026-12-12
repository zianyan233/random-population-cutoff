#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -c 'import sys; sys.exit(0 if __debug__ else "Python assertions required")'
python3 -B exchange.py
python3 -B letters.py
python3 -B capacity_exact.py
python3 -B counter.py
python3 -B projection_stress.py
echo "PASS: 5 finite exact checks, no simulation or floating-point tolerances."
