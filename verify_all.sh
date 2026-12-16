#!/bin/sh
set -eu
root=$(CDPATH= cd -P "$(dirname "$0")" && pwd)
exec "${PYTHON:-python3}" -I -B "$root/scripts/verify_unified.py" "$@"
