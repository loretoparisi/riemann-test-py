#!/usr/bin/env python3
"""Split the pytest suite into balanced shards, deterministically.

Usage: python .github/scripts/pytest_shard.py --shard I --shards N [--print]

Every collected test id is assigned to one shard. Files are kept whole, except files listed in
SPLIT_FILES (the slow certificate-generator tests), which are split test by test. Items are ordered
by estimated duration (DURATIONS, measured locally per file, in seconds) and each item goes to the
shard with the smallest current load. The result depends only on the collected test ids, so every
shard computes the same partition. The selected ids are passed to pytest.
"""
from __future__ import annotations

import argparse
import subprocess
import sys

# per-file wall time in seconds, measured locally (3 workers, OMP_NUM_THREADS=1); unknown files get DEFAULT
DURATIONS: dict[str, float] = {
    "tests/test_chi4_real_pos.py": 0.2,
    "tests/test_combined.py": 24.83,
    "tests/test_converse.py": 6.81,
    "tests/test_endpoint.py": 13.88,
    "tests/test_explicit_rmt_toy.py": 8.64,
    "tests/test_hardy_theorem_numerics.py": 18.87,
    "tests/test_hlr.py": 29.32,
    "tests/test_lean.py": 0.97,
    "tests/test_lean_cert.py": 2728.3,
    "tests/test_majorana.py": 6.53,
    "tests/test_majorana_counterterm.py": 51.19,
    "tests/test_majorana_cutoff.py": 27.85,
    "tests/test_majorana_hp.py": 6.02,
    "tests/test_majorana_reg.py": 7.1,
    "tests/test_new_criteria.py": 9.54,
    "tests/test_primes_criteria.py": 3.12,
    "tests/test_ramanujan_hecke.py": 18.91,
    "tests/test_s33_constants.py": 0.97,
    "tests/test_s33_gram.py": 6.06,
    "tests/test_s33_tower.py": 14.4,
    "tests/test_s33_zerol2.py": 3.03,
    "tests/test_s33b_ridge.py": 2.97,
    "tests/test_s33b_semigroup.py": 9.83,
    "tests/test_s34_constants.py": 0.8,
    "tests/test_s34_crossval.py": 7.31,
    "tests/test_s34_decay.py": 9.11,
    "tests/test_s34_edges.py": 14.63,
    "tests/test_s34_explicit.py": 0.78,
    "tests/test_s34_falsify.py": 5.5,
    "tests/test_s4_track1.py": 1.43,
    "tests/test_s4_track3_kernels.py": 11.58,
    "tests/test_s4_track3_pick.py": 17.55,
    "tests/test_step5_chi4_pick_cert_window.py": 15.07,
    "tests/test_step5_chi4_pick_cert_window_gen.py": 77.93,
    "tests/test_step5_cos_poly_coeff.py": 0.73,
    "tests/test_step5_cos_poly_sharp.py": 0.49,
    "tests/test_step5_cos_poly_sharp_all.py": 1.64,
    "tests/test_step5_cos_poly_sharp_all_extremal.py": 0.2,
    "tests/test_step5_dirichlet_pick_joint.py": 25.02,
    "tests/test_step5_dirichlet_pick_trunc.py": 0.4,
    "tests/test_step5_edge_box.py": 2.76,
    "tests/test_step5_finite_spectrum_landau.py": 0.7,
    "tests/test_step5_l_one_bound.py": 13.83,
    "tests/test_step5_landau.py": 2.35,
    "tests/test_step5_mellin.py": 1.51,
    "tests/test_step5_omega.py": 22.54,
    "tests/test_step5_omega_half.py": 1.23,
    "tests/test_step5_omega_order.py": 1.71,
    "tests/test_step5_omega_zero.py": 1.63,
    "tests/test_step5_partialsum.py": 1.45,
    "tests/test_step5_pick_all_heights.py": 26.04,
    "tests/test_step5_poles.py": 1.18,
    "tests/test_step5_polya_vinogradov.py": 1.69,
    "tests/test_step5_positivity_width.py": 0.69,
    "tests/test_step5_zero_count_rect.py": 9.81,
    "tests/test_step5_zero_sum_hadamard.py": 19.76,
    "tests/test_step5_zero_sum_rpow.py": 20.82,
    "tests/test_step5_zero_sum_summable.py": 20.53,
    "tests/test_step5_zfr_explicit.py": 6.61,
    "tests/test_t3_arb.py": 5.73,
    "tests/test_t3_blowup.py": 4.16,
    "tests/test_t3_chars.py": 8.98,
    "tests/test_t3_chars_c.py": 17.9,
    "tests/test_t3_crosscheck.py": 1.73,
    "tests/test_t3_finae.py": 29.76,
    "tests/test_t3_kernel2.py": 6.77,
    "tests/test_t3_pick.py": 20.87,
    "tests/test_t3_planted.py": 10.73,
    "tests/test_uncond.py": 14.12,
    "tests/test_zeta_s32.py": 9.49,
    "tests/test_zeta_u4.py": 14.85,
    "tests/test_zeta_zeros.py": 3.44,
    "tests/test_zfr.py": 13.15,
}
DEFAULT = 5.0
SPLIT_FILES = {"tests/test_lean_cert.py"}


def collect() -> list[str]:
    r = subprocess.run([sys.executable, "-m", "pytest", "--collect-only", "-q", "-p", "no:cacheprovider"],
                       capture_output=True, text=True)
    ids = [line.strip() for line in r.stdout.splitlines() if "::" in line and not line.startswith(" ")]
    if r.returncode != 0 or not ids:
        sys.stderr.write(r.stdout + r.stderr)
        raise SystemExit("test collection failed")
    return ids


def partition(ids: list[str], n: int, durations: dict[str, float] | None = None) -> list[list[str]]:
    durations = DURATIONS if durations is None else durations
    by_file: dict[str, list[str]] = {}
    for i in ids:
        by_file.setdefault(i.split("::")[0], []).append(i)
    items: list[tuple[float, str, list[str]]] = []
    for f, fids in by_file.items():
        d = durations.get(f, DEFAULT)
        if f in SPLIT_FILES and len(fids) > 1:
            for k in fids:
                items.append((d / len(fids), k, [k]))
        else:
            items.append((d, f, fids))
    items.sort(key=lambda x: (-x[0], x[1]))
    shards: list[list[str]] = [[] for _ in range(n)]
    load = [0.0] * n
    for d, _, members in items:
        j = min(range(n), key=lambda k: (load[k], k))
        shards[j].extend(members)
        load[j] += d
    return shards


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--shard", type=int, required=True)
    ap.add_argument("--shards", type=int, required=True)
    ap.add_argument("--print", action="store_true", help="only print the shard contents")
    ap.add_argument("pytest_args", nargs="*")
    a = ap.parse_args()
    ids = collect()
    shards = partition(ids, a.shards)
    mine = shards[a.shard]
    assigned = sum(len(s) for s in shards)
    assert assigned == len(ids) and len(set(ids)) == len(ids), "partition lost or duplicated tests"
    print(f"shard {a.shard}/{a.shards}: {len(mine)} of {len(ids)} tests", flush=True)
    if a.print:
        print("\n".join(mine))
        return 0
    if not mine:
        print("empty shard")
        return 0
    cmd = [sys.executable, "-m", "pytest", "-p", "no:cacheprovider", *a.pytest_args, *mine]
    return subprocess.run(cmd).returncode


if __name__ == "__main__":
    raise SystemExit(main())
