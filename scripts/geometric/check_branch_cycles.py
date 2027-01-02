#!/usr/bin/env python3
"""Compare the Lean image tables and packed codes with the pinned loop records."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import urllib.request

COMMIT = "3f6ab4be53dd4320d90d1ec62932bdcd8d588f75"
URL = ("https://raw.githubusercontent.com/research-reflexivity/"
       f"frontier-math-m23-cover-investigation/{COMMIT}/"
       "verification/hurwitz_branch_cycle_summary.json")
DIGEST = "d79af9bde0257a652ac10ae29188a683f89b7dfce54fcd4b72e9b14e85df71b6"


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def codes(images):
    """Encode both directions, converting one-based images to zero-based digits."""
    labels = range(1, 24)
    check(sorted(images) == list(labels), "Invalid permutation")
    forward = sum((x - 1) << (5 * i) for i, x in enumerate(images))
    reverse = sum(images.index(x) << (5 * i) for i, x in enumerate(labels))
    return forward, reverse


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", nargs="?", type=Path,
                        help="local source JSON, otherwise fetched from the pinned commit")
    parser.add_argument("--lean", type=Path,
                        default=Path(__file__).resolve().parents[2] / "lean" / "M23" / "Geometric" / "BranchCycles.lean")
    args = parser.parse_args()
    if args.source:
        payload = args.source.read_bytes()
    else:
        with urllib.request.urlopen(URL, timeout=30) as response:
            payload = response.read()
    check(hashlib.sha256(payload).hexdigest() == DIGEST, "Source SHA-256 mismatch")
    records = json.loads(payload)["records"]
    check([r["class_id"] for r in records] == list(range(1, 8)), "Unexpected ID order")
    check([r["component"] for r in records] == ["sextic"] * 5 + ["degree_one", "sextic"],
          "Unexpected component order")
    check([r["embedding_index"] for r in records] == [3, 6, 5, 2, 4, None, 1],
          "Unexpected embedding order")
    lean = args.lean.read_text(encoding="utf-8")
    for name, key in [("oneLoop", "one"), ("zeroLoop", "zero"), ("infLoop", "infinity")]:
        lists = [r["loops"][key]["permutation_images"] for r in records]
        shown = re.search(rf"theorem {name}_images : readable {name}L = (\[.*?\]) := by",
                          lean, flags=re.DOTALL)
        check(shown and json.loads(shown[1]) == lists, f"{name} images differ")
        packed = re.search(rf"def {name}L : List Pair := (\[.*?\])", lean, flags=re.DOTALL)
        check(packed, f"{name} codes missing")
        pairs = [(int(x), int(y)) for x, y in re.findall(r"\((\d+), (\d+)\)", packed[1])]
        check(pairs == [codes(xs) for xs in lists], f"{name} packed codes differ")
    print("Verified source SHA-256, class IDs, components, embedding indices, "
          "21 loop permutations and all 42 packed codes.")


if __name__ == "__main__":
    main()
