# Lean Proof of the `Av(1324)` Upper Bound (`3217999 / 250000 = 12.871996`)

This package proves `solution : Av1324C30aUB.TargetStatement` for [`teorth/optimizationproblems` constant `30a`](https://teorth.github.io/optimizationproblems/constants/30a.html): there exists $C > 0$ such that for every $n \in \mathbb{N}$,

$$
\lvert\operatorname{Av}_n(1324)\rvert \;\le\; C \cdot \left(\frac{3217999}{250000}\right)^n \;=\; C \cdot (12.871996)^n,
$$

where $\operatorname{Av}_n(1324)$ is the set of permutations $\sigma \in S_n$ having no indices $i < j < k < l$ with $\sigma(i) < \sigma(k) < \sigma(j) < \sigma(l)$. Taking $n$-th roots for $n \ge 1$ gives $\lvert\operatorname{Av}_n(1324)\rvert^{1/n} \le C^{1/n} \cdot (3217999/250000)$, so together with the existence of the Stanley–Wilf limit (Arratia 1999; general finiteness also by Marcus and Tardos 2004), $C_{30a} \le 12.871996$. See the root [`README.md`](../README.md) for the table of selected upper bounds as of 2026-12-18.

`Challenge.lean` defines `Avoids1324`, `Av1324`, and `TargetStatement` and states `solution`. `Solution.lean` proves `solution` without importing `Challenge.lean`.

## Proof Architecture

The combinatorial backbone follows the domino decomposition and arch-system framework of Bevan, Brignall, Elvey Price, and Pantone (`[BBEPP2017]`, 2020) and the bivariate internal-point and run-weighted domino generating function $D(z; x, y)$ studied by Brignall (`[Bri2026]`, 2026). The greedy double-interleave factorization, single-catalytic-variable domino parameterization, and $L^p$ Hölder decoupling were introduced by Gu (`[Gu2026]`, $p = 6$); Kawane (`[Kaw2026-30a]`), Wright (`[NW2026-30a]`), and Sonny (`[Son2026-30a-ub]`) developed seventh-moment finite-state Minkowski operators ($p = 7$). Tiruviluamala (`[Tir2026-30a]`, PR `#1069`) and Wright (`[NW2026-30aR2]`, PR `#1048`) used the eighth-moment Hölder decomposition ($p = 8$), which this package formalizes with a 512-state reverse-DFA contraction certificate:

1. **Greedy coloring and double interleaving** (`C30aV2/Defs.lean`, `AscentInjective.lean`, `GreedyDoubleInterleave.lean`):
   - A greedy coloring splits each $1324$-avoider into a $132$-avoiding red subsequence and a $213$-avoiding blue subsequence. The position and value orders yield two domino interleavings, encoded using ascent-bottom (`ascBot`) and ascent-top (`ascTop`) words.
   - `card_av1324_le_sum_F_mul_F_inv` bounds $\lvert\operatorname{Av}_n(1324)\rvert$ by a sum of products of domino-fiber sizes over $\sigma$ and $\sigma^{-1}$, and `F_dom_le_s0` bounds each fiber size by the constrained shuffle count `s0`.
2. **Weighted domino enumeration and catalytic power series** (`C30aV2/DominoBijections.lean`, `WeightedDominoRecur.lean`, `WeightedDominoEnum.lean`):
   - For positive weights $x, y > 0$, each domino receives weight $x^{o_1 + o_2} y^{r_1 + r_2}$ where $o_i$ counts ones and $r_i$ counts $1$-runs in the binary words of the standardized inverse sub-permutations (see `C30aV2/HolderMinkowski.lean`).
   - `dominoPolyXY_succ_eq` and `dominoGPolyXY_succ_succ` establish the bivariate catalytic recurrences; `polyE_xy_weightedDominoSeries` and `weightedDominoSeries_eq_D_RSeries` eliminate the catalytic variable and identify `weightedDominoSeries x y` with the rational parameterization in $R(z) = z(xy + (2+x)R + 3R^2 + y^{-1}R^3)$.
   - `weightedDominoSum_le_M_pow` proves that for any $x, y, r_0 > 0$,
     $$
     D_n(x, y) \;\le\; \frac{r_0 M}{x y} \cdot M^n, \qquad M = \frac{xy + (2+x)r_0 + 3r_0^2 + y^{-1}r_0^3}{r_0}.
     $$
     At $x = 39/50$, $y = 453/500$, $r_0 = 4237549/10000000$, `norm_num` checks $M = 5.917125745154\ldots \le M_{\mathrm{hi}} = 591712577/100000000 = 5.91712577$.
3. **Eighth-moment Hölder–Minkowski decoupling** (`C30aV2/HolderMinkowski.lean`):
   - `av1324_pow15_le_domino14_T8_sq` proves $\lvert\operatorname{Av}_n(1324)\rvert^{15} \le D_n(x, y)^{14} \cdot T_n(x, y, 8)^2$, where $T_n(x, y, 8) = \sum_{|u|+|v|=n} (w_{x,y}(u) w_{x,y}(v))^{-7} s_0(\mathrm{false}, u, v)^8$.
   - `targetBound_of_domino_and_T8` combines $D_n(x,y) \le C_D M_{\mathrm{hi}}^n$, $T_n(x,y,8) \le C_T K_{\mathrm{hi}}^{8n}$, and $M_{\mathrm{hi}}^{14} K_{\mathrm{hi}}^{16} \le B^{15}$ to conclude $\lvert\operatorname{Av}_n(1324)\rvert \le C \cdot B^n$.
4. **Reverse-DFA contraction certificate** (`C30aV2/ReverseDfaCore.lean`, `ReverseDfaBridge.lean`, `CertQ512*.lean`):
   - `s0_false_symm` proves $s_0(\mathrm{false}, u, v) = s_0(\mathrm{false}, v, u)$, and `revStateSum8_true_eq_false_of_headBit_false` collapses $c = \mathrm{true}$ states whenever the second word's head bit is `false`.
   - `RevDfaCert.shuffleMoment8_bound_of_revDfa` proves $T_n(x, y, 8) \le C_T (k_{\mathrm{num}}/k_{\mathrm{den}})^{8n}$ by induction from $n = 0$ via `minkowski_8_weighted_two`.
   - The certificate data (`CertQ512Dfa.lean`, `CertQ512Z0A/B.lean`, `CertQ512Z1A/B.lean`, `CertQ512WitA/B.lean`), configuration (`CertQ512Cfg.lean`), and eight shard checkers (`CertQ512Shard00.lean`..`CertQ512Shard07.lean`) do not import Mathlib.
   - The packing parameters are $Q = 512$ states (`headBit q = Nat.ble 256 q`), $w_{\mathrm{Den}} = 17667^8$, $w_{\mathrm{TT}}/w_{\mathrm{Den}} = x^{-7}$, $w_{\mathrm{TF}}/w_{\mathrm{Den}} = (xy)^{-7}$, and $K_{\mathrm{hi}} = 5789433/2500000 = 2.3157732$. `Z0` (`131,328` entries for $p \le q$) and `Z1` (`131,072` entries for $q \ge 256$) store `32` bits per entry; `Wit` (`131,328` entries) stores `48` bits per entry (low `1` bit = `symFlip`, upper `47` bits = `uWit`).
   - `certQ512_dfa` (in `CertQ512Cfg.lean`) verifies DFA soundness; the eight shards (`CertQ512Shard00.lean`..`CertQ512Shard07.lean`) check all `262,400` states — comprising `393,728` eighth-power integer comparisons and `131,328` additional witness feasibility checks — by `decide +kernel`.
   - `CertQ512Main.lean` verifies $M_{\mathrm{hi}}^{14} K_{\mathrm{hi}}^{16} \le (3217999/250000)^{15}$ (`12.8719943039997... < 12.871996`) and proves `targetBound_q512`, exported as `solution` in `Solution.lean`.

## Package Layout & Verification Boundary

| Component | Files | Role |
| :--- | :---: | :--- |
| Proof closure | `Solution.lean` + 26 modules in `C30aV2/` (`27` files) | Proof of `solution` |
| Specification | `Challenge.lean` (`1` file) | Target statement for Comparator (holds the only `sorry`) |
| Auxiliary | `C30aV2.lean`, `audit_axioms.lean` (`2` files) | Import aggregator and optional `#print axioms` entry point |

- **Axioms & tactics**: `#print axioms solution` reports only `[propext, Quot.sound, Classical.choice]`; the proof closure uses `decide +kernel` (not `native_decide`) and no `set_option` overrides.
- **Statement scope**: Lean proves the existential exponential bound $\exists C > 0,\, \forall n,\, \lvert\operatorname{Av}_n(1324)\rvert \le C \cdot (3217999/250000)^n$; the Stanley–Wilf limit itself is not defined in Lean.
- **Auxiliary unused declarations**: `C30aV2/ReverseDfaBridge.lean` (`shuffleMoment8_bound_of_revDfa_all`, `checkWeightParams_sound`, `microRevDfaCert`, `microRevDfaCert_dfa`, `microRevDfaCert_all`, `microRevDfaCert_smoke`), `C30aV2/ReverseDfaCore.lean` (`checkWeightParams`), and `C30aV2/HolderMinkowski.lean` (`shuffleMoment8_bound_of_finite_state`) retain auxiliary definitions and tests not invoked by `solution`.
- **Offline search**: The 512-state reverse-DFA table and rational parameters were computed offline (search scripts are not included); verification of `solution` does not depend on the generation scripts.
- **Review status**: No independent review has been completed.

## Building

Requires Lean `v4.36.0` and the Mathlib revision pinned in `lake-manifest.json`:

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build Challenge Solution
lake env lean audit_axioms.lean
```

External specification checking uses [`leanprover/comparator`](https://github.com/leanprover/comparator) against `comparator.json` (with `enable_nanoda: true`, checking `Challenge` vs `Solution` for theorem `solution`).

## References

- **`[BBEPP2017]`** D. Bevan, R. Brignall, A. Elvey Price, and J. Pantone, *A structural characterisation of Av(1324) and new bounds on its growth rate*, European J. Combin. 88 (2020), 103115 (`doi:10.1016/j.ejc.2020.103115`; 2017 preprint `arXiv:1711.10325`).
- **`[Bri2026]`** R. Brignall, *Shuffle automata and the growth of 1324-avoiding permutations*, [`arXiv:2610.02535`](https://arxiv.org/abs/2610.02535) (Oct 2026).
- **`[Gu2026]`** Q. (Alex) Gu, *The growth rate of 1324-avoiding permutations is between 32/3 and 12.994*, [`doi:10.5281/zenodo.25218745`](https://doi.org/10.5281/zenodo.25218745) (Dec 2026; companion repository URL in `formalization.yaml`).
- **`[Kaw2026-30a]`** R. R. Kawane, *Double-Sided Exact Rational Bounds for the Stanley-Wilf Limit of 1324-Avoiding Permutations*, [`doi:10.5281/zenodo.25244580`](https://doi.org/10.5281/zenodo.25244580) (Dec 2026).
- **`[NW2026-30a]`** D. Wright, *A 65,536-state certificate for the 1324 Stanley–Wilf upper bound* ([`d3lefts/d3lefts`](https://github.com/d3lefts/d3lefts/tree/2222d1e8f96ae0042bdf81719346c5535c78a108/research/optimization-constants/2026-12-16/30a), Dec 2026).
- **`[Son2026-30a-ub]`** Sonny, *Exact Rational Upper Bound $C_{30} < 128971/10000 = 12.8971$ for $1324$-Avoiding Permutations via a Joint $L^7$ Block-Minkowski Operator* ([`SonnyChecksIn/stanley-wilf-1324-30a-ub`](https://github.com/SonnyChecksIn/stanley-wilf-1324-30a-ub/tree/095bed46fdd00c923495a88117d82efa15678885), Dec 2026).
- **`[Tir2026-30a]`** N. Tiruviluamala, *Improved upper bound $C_{30a} < 321913/25000 = 12.87652^*$ via eighth-moment Hölder decomposition* ([`theslyprofessor/stanley-wilf-1324-c30a`](https://github.com/theslyprofessor/stanley-wilf-1324-c30a/tree/77de8f6609c6b86bafc15bbbd6d0e882aebec990), `teorth/optimizationproblems` PR `#1069`, Dec 2026).
- **`[NW2026-30aR2]`** D. Wright, *Stanley–Wilf upper bound for 1324 of `12.8738060303*`* ([`d3lefts/d3lefts`](https://github.com/d3lefts/d3lefts/blob/b8fcbf6630ff5df658d1625fca9444e6c167b18b/research/optimization-constants/2026-12-17/replays-g/30a.zip), `teorth/optimizationproblems` PR `#1048`, Dec 2026).
- **`[B14b]`** M. Bóna, *A new record for 1324-avoiding permutations*, European J. Math. 1 (2015), 198–206 (`doi:10.1007/s40879-014-0020-6`).
- **A. Marcus and G. Tardos (2004)**: *Excluded permutation matrices and the Stanley–Wilf conjecture*, J. Combin. Theory Ser. A 107 (2004), 153–160 (`doi:10.1016/j.jcta.2004.04.002`).
- **R. Arratia (1999)**: *On the Stanley–Wilf conjecture for the number of permutations avoiding a given pattern*, Electron. J. Combin. 6 (1999), N1 (`doi:10.37236/1477`).

## AI Assistance

Prepared with AI assistance.

## License

Copyright (c) 2026 G. Du. Licensed under the Apache License, Version 2.0 (see [`../LICENSE`](../LICENSE)).
