# Sigma-Asymmetric Marked Torus Tower for the Behrend 3-AP Constant (`C_4c < 2.505332492`) — Lean 4.35.0 Formalization

Standalone, zero-Mathlib Lean `v4.35.0` formalization of the complete combinatorial **3-AP-freeness engine**, **integer `NoThreeAP` transfer**, **nonemptiness**, and **exact rational constant bracket** of the sigma-asymmetric marked torus tower construction for the Behrend 3-AP constant `C_4c`:

$$C_{4c} \;\le\; \sqrt{8 \log_2\!\left(\frac{8000000}{4644147}\right)} \;\approx\; 2.5053324918116 \;<\; 2.505332492.$$

- **Author:** Reid Ryo Kawane (ORCID: [0009-0001-5616-7112](https://orcid.org/0009-0001-5616-7112))
- **Companion Zenodo Preprint & Measure Certificate Archive:** [doi:10.5281/zenodo.25235911](https://doi.org/10.5281/zenodo.25235911)
- **License:** Apache-2.0

## Honest Scope Boundary

This Lean repository formally proves **every combinatorial, algebraic, and rational-bracket component** of the marked torus tower directly on exact rationals and `NoThreeAP : List Nat -> Prop` across **all dimensions `d >= 1`** and **all odd grid moduli `M = 2*m + 1 >= 3`**:
1. `C4cBehrendTower.tower_domain_invariance` — Invariance of the marked state domain, uniform representative bounds `-1/100 < w < 1`, and positivity `t' > 0 -> x > 0`.
2. `C4cBehrendTower.sigma_asymmetric_carry_exclusion` — **Lemma 1** for all `d >= 1`: no three points from valid states with `sum z_i = 0`, `sum h_i >= 0`, and either equal `t_i` with `(1, 1, -2)` signs or `sigma_i = +1` on `t_i > 0` satisfy `P_1 + P_2 + P_3 = (1/2, ..., 1/2) (mod 1)`.
3. `C4cBehrendTower.tower_no_carry_minus_one_three_ap` — **Lemma 2** for all `d >= 1`: no 3-AP in `K_d(st)` can have first-coordinate carry `-1` (`w_X + w_Z = 2*w_Y - 1`).
4. `C4cBehrendTower.tower_height_potential_slice_no_three_ap_torus` — **Lemma 3** for all `d >= 1` and odd `M = 2*m + 1 >= 3`: every height-potential slice `F_rho(W) = R` (with `rho = 1/(5*M^2)`) of grid-aligned points in `K_d(st)` is 3-AP-free on the torus.
5. `C4cBehrendTower.tower_grid_slice_gives_integer_no_three_ap` — **End-to-End Integer Transfer**: base-`(2*M)` encoding of any duplicate-free list of grid points in `K_d(0,0,1,0)` on a single height-potential slice produces a genuinely 3-AP-free subset `S` (`NoThreeAP S`) of `{0, ..., (2*M)^d - 1}` of identical cardinality.
6. `C4cBehrendTower.tower_nonempty_all_dimensions` — Constructive nonemptiness of `K_d(0,0,1,0)` in every dimension `d >= 1` via `(1/6, ..., 1/6, 1/3)`.
7. `C4cBehrendTower.behrend_constant_exact_rational_log_bracket` — Exact rational `atanh`-series inequality `8 * lnRecUb < (2.505332491812)^2 * lnTwoLb` with `(2.505332491812) < (2.505332492)` and exact eigenvalue difference `+67 / 200000000` between `4644147 / 8000000` and `[Gu2026]` (`14512951 / 25000000`). Because `Real.log` is not defined in zero-Mathlib Lean, linking `ln(8000000/4644147) <= lnRecUb` and `lnTwoLb <= ln 2` (to conclude `8 * log_2(8000000 / 4644147) < (2.505332492)^2`) is an informal calculus step outside Lean.

The companion **24,576-point piecewise-linear Lebesgue transfer-operator eigenfunction lower bound** (`vol_d(K_d(0,0,1,0)) >= c * (4644147 / 8000000)^d`), the `Real.log` Taylor-series bridge, and the resulting asymptotic bound on `C_4c` are verified outside Lean in the companion Zenodo archive (`doi:10.5281/zenodo.25235911`).

## Local Verification

```bash
cd lean
lake build PalomarChallenge PalomarSolution
lake comparator --config=comparator.json --paranoid
```
