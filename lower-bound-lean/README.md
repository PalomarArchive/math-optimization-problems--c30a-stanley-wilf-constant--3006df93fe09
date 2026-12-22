# Lean Proof of the `Av(1324)` Lower Bound (`10753 / 1000 = 10.753`)

This directory contains a Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving
`solution : Av1324C30aLB.TargetStatement` for [`teorth/optimizationproblems` constant `30a`](https://teorth.github.io/optimizationproblems/constants/30a.html):

```lean
def Av1324C30aLB.TargetStatement : Prop :=
  ∀ r : ℝ, 0 < r → r < (10753 : ℝ) / 1000 →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      r ^ n ≤ (Fintype.card { σ : Equiv.Perm (Fin n) // Avoids1324 σ } : ℝ)
```

where `Av1324C30aLB.Avoids1324 σ` asserts that a permutation `σ : Equiv.Perm (Fin n)` has
no indices $i < j < k < l$ with $\sigma(i) < \sigma(k) < \sigma(j) < \sigma(l)$.
Together with Arratia's existence theorem (1999) and Marcus–Tardos finiteness (2004),
this implies $C_{30a} = \lim_{n \to \infty} \lvert\operatorname{Av}_n(1324)\rvert^{1/n} \ge 10753 / 1000 = 10.753$.

`Challenge.lean` defines `Avoids1324`, `instDecidableAvoids1324`, and `TargetStatement`,
and states `solution` with the single intentional Comparator placeholder `sorry`.
`Solution.lean` proves `solution` without importing `Challenge.lean`.

## Provenance and Prior Bounds

The proof adapts the descending $\operatorname{Av}(213)/\operatorname{Av}(132)$ plane-forest
staircase, Galton–Watson leaf insertion, Harris spectral separation, and domino density
contradiction introduced by Qiyuan (Alex) Gu (`[Gu2026]`, `32/3*`, `doi:10.5281/zenodo.25218745`),
the $q$-parametrized multi-point moment linear program and geometric tail contraction of
Reid Ryo Kawane (`[Kaw2026-30a]`, `21451/2000 = 10.7255*`, `doi:10.5281/zenodo.25244580`),
and the right-spine transfer bound $\Psi(t) = (1-k)/(1-2k)$ of Nakul Tiruviluamala
(`[Tir2026-30a-v2]`, `21489/2000 = 10.7445*`), building on the domino decomposition of
Bevan, Brignall, Elvey Price, and Pantone (`[BBEPP2017]`, `10.27`,
`doi:10.1016/j.ejc.2020.103115`). No external code is reused.

This formalization extends the small-forest exact subtraction through size $m \le 7$
(all $626$ plane forests across sizes $0 \le m \le 7$, including all $C_7 = 429$
size-$7$ forests via depth-$1$ composition and paged mirror pairing), upgrades the moment
LP to $8$ evaluation points across sizes $m = 8 \ldots 135$ with $K_t = 1169 / 5000$
geometric tail closure for $m \ge 135$, and pairs a $7$-exponential domino density
envelope with exact small-forest density lower bounds at $z = 1000 / 10753$.

Selected lower bounds on $C_{30a}$ (from `constants/30a.md`, December 2026; `*` marks
limited independent verification; this formalization is likewise unreviewed):

| Reference | Lower bound | Margin vs. reference |
| :--- | :--- | :--- |
| M. Bóna (`[B05]`, 2005) | $9$ | $+1.753$ |
| Albert et al. (`[AERWZ]`, 2006) | $9.47$ | $+1.283$ |
| D. Bevan (`[Bev]`, 2015) | $9.81$ | $+0.943$ |
| Bevan–Brignall–Elvey Price–Pantone (`[BBEPP2017]`, 2020) | $10.27$ | $+0.483$ |
| C. C. Norton (`[N2026]`, Sep 2026) | $10.412263$ | $+0.340737$ |
| Q. (Alex) Gu (`[Gu2026]`, Dec 2026) | $32/3 = 10.666666\ldots^*$ | $+0.086333\ldots$ |
| R. R. Kawane (`[Kaw2026-30a]`, Dec 2026) | $21451/2000 = 10.7255^*$ | $+0.0275$ |
| N. Tiruviluamala (`[Tir2026-30a-v2]`, Dec 2026) | $21489/2000 = 10.7445^*$ | $+0.0085$ |
| **This formalization (Lean 4.36.0, unreviewed)** | **$10753 / 1000 = 10.753$** | — |

## Proof Architecture

1. **Entry Points**:
   - `Challenge.lean` — Standalone specification (`Av1324C30aLB.Avoids1324`,
     `Av1324C30aLB.TargetStatement`, and `solution` with the single intentional
     Comparator `sorry` placeholder; not imported by `Solution.lean`).
   - `Solution.lean` — Proves `solution : Av1324C30aLB.TargetStatement` from
     `Av1324C30aLB.main_solution`.
   - `AxiomAudit.lean` — Optional entry point printing `#print axioms solution`.
2. **Skew-Sum Reduction and Plane-Forest Staircases** (`Defs.lean`, `Interleaving.lean`,
   `ForestPerm.lean`, `Staircase.lean`, `StaircaseWeight.lean`):
   - `targetStatement_of_not_summable` uses skew-sum supermultiplicativity (`skewSum`)
     and Fekete's subadditive limit argument to reduce `TargetStatement` to proving that
     $\sum_n \lvert\operatorname{Av}_n(1324)\rvert z_1^n$ diverges for every
     $z_1 > 1000 / 10753$.
   - Plane forests (`PlaneForest`) encode $\operatorname{Av}(213)$ and
     $\operatorname{Av}(132)$ cells with mirror-symmetric domino interleaving counts
     $f(T, U) = f(\bar{U}, \bar{T})$ and injective staircase embeddings into
     $\operatorname{Av}(1324)$.
3. **Right-Spine Transfer and Harris Spectral Finiteness** (`LeafOps.lean`,
   `SpineMaps.lean`, `RightSpine.lean`, `Harris.lean`):
   - `prop_leaf` proves the leaf-addition lower bound $\theta H_z(S_1, S) \le H_z(S_1, S')$
     via right-spine transfer injections (`RightSpine.lean`).
   - `prop_Zfinite` applies Harris's correlation inequality on Galton–Watson forests with
     geometric offspring parameter $\hat{q}$ satisfying $v^2 \hat{q} < 1$ to show that
     summability of $\sum_n \lvert\operatorname{Av}_n(1324)\rvert z_1^n$ for some
     $z_1 > z$ forces the bilateral partition sum `Z_enn z t0 v` to be finite.
4. **Forest Moment Recursion and Multi-Point LP Bounds** (`PostorderR.lean`,
   `ForestRecursion.lean`, `MomentBound.lean`):
   - Establishes the postorder recursion for the $q$-weighted generating series `wCoeff q F`
     and right-sibling shift operator `R_coeff`, together with the $8$-point moment LP
     recurrences (`lem_moment_lp`, `lem_tail_0`, `lem_tail_k`, `lem_closed_last`), the
     geometric tail contraction for $m \ge 135$ (`lem_geom_tail_Kt`), and the logarithmic
     moment lower bound `prop_Mbound`.
5. **Domino Generating Functions, Exponential Densities, and Jensen Contradiction**
   (`DominoGF.lean`, `DominoDensity.lean`, `DominoSmall.lean`, `DominoTaylor.lean`):
   - `prop_density` bounds the limiting per-point expectation of $\Lambda(\lambda_i)$ near
     the domino singularity $\rho_{\mathrm{dom}} = 4 / 27$ for each of the $7$ exponential
     weights $\lambda_0, \ldots, \lambda_6$.
   - `DominoTaylor.lean` proves analytic Taylor-coefficient bounds at $q_{\rho}$ and
     `prop_small_density` yields asymptotic lower bounds on right-sibling occurrences of
     every small forest $F$ with $\lvert F\rvert \le 7$.
   - `domino_jensen_contradiction` derives a contradiction from `Z_enn z t0 v ≠ ⊤` once the
     envelope deficit plus small-forest savings beats
     $\log(z (1 - q v)^{-1} (1 + c) / \rho_{\mathrm{dom}})$.
6. **Kernel-Verified Fixed-Point Integer Certificates** (`IntervalCore.lean`,
   `SmallForestCheck.lean`, `LPCheck.lean`, `CertSmallWLData.lean`,
   `CertSmallDualData.lean`, `CertSmallCheck.lean`, `CertLPData.lean`,
   `CertLP0..3.lean`, `CertFinalCheck.lean`, `Main.lean`):
   - All interval arithmetic runs over arbitrary-precision `Int` scaled by
     `S_INT = 10 ^ 12` (`IntervalCore.lean`), certified in the Lean kernel by
     `decide +kernel`.
   - `CertSmallCheck.lean` certifies `smallWL_tables_sound`, `smallRhoDom_tables_sound`,
     and `checkMirrorPairing_sound` across all $626$ plane forests of size $m \le 7$.
   - `CertLP0.lean`..`CertLP3.lean` certify all $128 \times 8 = 1{,}024$ eight-point LP
     inequalities across $m = 8 \ldots 135$ in four parallel shards.
   - `CertFinalCheck.lean` certifies the geometric tail closure ($K_t = 1169 / 5000$,
     $m \ge 135$), the $7$ exponential density bounds (`cert_exp_density_0`..`6`),
     `cert_Zfinite_of_summable`, and the final strict margin (`cert_envelope_margin`),
     closed in `Main.lean` (`main_solution`) and exported as `solution`.

## Scope and Limitations

- `Solution.lean` proves `∀ r : ℝ, 0 < r → r < 10753 / 1000 → ∃ N : ℕ, ∀ n ≥ N, r ^ n ≤ |Av_n(1324)|`.
  The Stanley–Wilf limit $\lim_{n \to \infty} \lvert\operatorname{Av}_n(1324)\rvert^{1/n}$
  is not separately defined as a Lean constant; its existence follows from supermultiplicativity
  (`skewSum` in `Defs.lean`, Arratia 1999) and finiteness from Marcus–Tardos (2004).
- `Solution.lean` and all 29 modules under `Av1324C30aLB/` contain zero `sorry` and zero
  `native_decide`; `Challenge.lean` contains the single intentional Comparator `sorry`
  placeholder. `comparator.json` and `AxiomAudit.lean` provide Comparator configuration
  and axiom-inspection entry points.
- Offline scripts that searched parameters and generated the integer tables are not
  included; Lean verifies all supplied tables directly inside the kernel.
- No independent review has been completed.

## Building

Requires Lean `v4.36.0` and the Mathlib revision pinned in `lakefile.toml`:

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build
lake build AxiomAudit
```

`lake build` compiles `Challenge` and `Solution` (emitting a warning for the intentional
`sorry` placeholder in `Challenge.lean`).

## References

Citations and identifiers are listed in [`formalization.yaml`](formalization.yaml).

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Licensed under the Apache License, Version 2.0 (see [`../LICENSE`](../LICENSE)).
