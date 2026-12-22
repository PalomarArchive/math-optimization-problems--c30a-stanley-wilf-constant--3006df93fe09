# Bounds for the Growth Rate of `Av(1324)` (`C_30a`: `10.753 <= C_30a <= 12.871996`)

This repository contains two Lean 4.36.0 (`Mathlib v4.36.0`) formalizations for [`teorth/optimizationproblems` constant `30a`](https://teorth.github.io/optimizationproblems/constants/30a.html):

- **Lower bound ([`lower-bound-lean/`](lower-bound-lean/))**: proves `solution : Av1324C30aLB.TargetStatement`, showing that for every $0 < r < 10753/1000$, $r^n \le \lvert\operatorname{Av}_n(1324)\rvert$ for all sufficiently large $n$, implying $C_{30a} \ge 10753/1000 = 10.753$ given existence of the Stanley–Wilf limit (see [`lower-bound-lean/README.md`](lower-bound-lean/README.md)).
- **Upper bound ([`upper-bound-lean/`](upper-bound-lean/))**: proves `solution : Av1324C30aUB.TargetStatement`, showing that there exists $C > 0$ such that $\lvert\operatorname{Av}_n(1324)\rvert \le C \cdot (3217999/250000)^n$ for all $n \in \mathbb{N}$, hence $C_{30a} \le 3217999/250000 = 12.871996$ (see [`upper-bound-lean/README.md`](upper-bound-lean/README.md)).

## Selected Upper Bounds (as of 2026-12-18)

| Upper Bound | Reference (`teorth` key) | Status | Margin above `12.871996` |
| :--- | :--- | :--- | ---: |
| `<= 13.74` | M. Bóna (`[B14b]`, 2015) | Peer-reviewed | `0.868004` |
| `<= 13.5` | Bevan–Brignall–Elvey Price–Pantone (`[BBEPP2017]`, 2020) | Peer-reviewed | `0.628004` |
| `<= 13.167248` | R. Brignall (`[Bri2026]`, Oct 2026) | Unstarred arXiv preprint | `0.295252` |
| `<= 12.994*` | Q. (Alex) Gu (`[Gu2026]`, Dec 2026) | Starred (`*`) | `0.122004` |
| `< 64657/5000 = 12.9314*` | R. R. Kawane (`[Kaw2026-30a]`, Dec 2026) | Starred (`*`) | `0.059404` |
| `< 1292543/100000 = 12.92543*` | D. Wright (`[NW2026-30a]`, Dec 2026) | Starred (`*`) | `0.053434` |
| `< 128971/10000 = 12.8971*` | Sonny (`[Son2026-30a-ub]`, Dec 2026) | Starred (`*`) | `0.025104` |
| `< 321913/25000 = 12.87652*` | N. Tiruviluamala (`[Tir2026-30a]`, PR `#1069`) | Open PR, not merged (2026-12-18) | `0.004524` |
| `< 12.8738060303*` | D. Wright (`[NW2026-30aR2]`, PR `#1048`) | Open PR, not merged (2026-12-18) | `0.0018100303` |
| `<= 3217999/250000 = 12.871996` | This work | Lean formalization (unreviewed) | — |

An asterisk (`*`) denotes the minimal-verification category on [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/30a.html). Citation keys follow `constants/30a.md` and the cited pull requests.

## Building

Requires Lean `v4.36.0` and the Mathlib revision pinned in `upper-bound-lean/lake-manifest.json`:

```bash
cd upper-bound-lean
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build Challenge Solution
lake env lean audit_axioms.lean
```

## Integrity

`SHA256SUMS.txt` at the repository root covers all tracked files except itself; each subpackage (`lower-bound-lean/`, `upper-bound-lean/`) also maintains its own `SHA256SUMS.txt`.

## AI Assistance

Prepared with AI assistance.

## License

Copyright (c) 2026 G. Du. Licensed under the Apache License, Version 2.0 (see [`LICENSE`](LICENSE)).
