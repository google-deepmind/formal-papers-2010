module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manwah Lilian Wong, "Point mass insertion
   on the real line and non-exponential perturbation of the recursion coefficients",
   arXiv:1009.1631, https://arxiv.org/abs/1009.1631. Original paper copyright (c) 2010 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1009_1631.Defs
public import PaperLib.Analysis.SpecificLimits.StolzCesaro

/-!
# Lemma 4.1 and Stolz–Cesàro Asymptotics of $\Delta_n(1)$

This module formalizes Lemma 4.1 (TeX label `lemma1`), Theorem 4.1 (Stolz–Cesàro,
TeX label `cstheorem`), and the intermediate asymptotic equations in Section 4.1 (even $n = 2m$)
and Section 4.2 (odd $n = 2m + 1$) of Manwah Lilian Wong, *Point mass insertion on the real line
and non-exponential perturbation of the recursion coefficients* (`arXiv:1009.1631v1`,
lines 316–614):

* **Theorem 4.1 (TeX label `cstheorem`)**: `tendsto_stolz_cesaro_div` and its eventually strictly
  increasing variant `tendsto_stolz_cesaro_div_eventually`.
* **Section 4.1 & 4.2 Setup**: Evaluation sequence `vpOne` at $z = 1$ (Equation (4.11),
  `\label{vpformula}`), reproducing kernel sum `knOne`, numerator `lemma1A` (Equation (4.12),
  `\label{eqn61a}`), denominator `lemma1B` (Equation (4.13), `\label{eqn61b}`), perturbation term
  `deltaOne`, and exact difference and parity identities (`lemma1B_even_sub`, `lemma1A_even_sub`,
  `deltaOne_even`, `deltaOne_odd`, `deltaOne_odd_eq_of_even`, `lemma1A_odd_sub`,
  `lemma1B_odd_sub`).
* **Lemma 4.1 (`\label{lemma1}`) Asymptotics**: First-, second-, and sharp third-order limits of
  `deltaOne τ β (2 * m)` and `deltaOne τ β (2 * m + 1)` as $m \to \infty$, together with an
  explicit counterexample at $\tau_\infty = -1 / 2$ demonstrating that the third-order limits are
  $(\tau_\infty - 1) / (4 \tau_\infty)$ (even $n = 2m$) and $-1 / (4 \tau_\infty)$ (odd
  $n = 2m + 1$) rather than $1 + 1 / (2 \tau_\infty)$.
-/

public section
noncomputable section

namespace Papers.arxiv_1009_1631

open Finset Filter MeasureTheory Polynomial
open scoped Topology

/-! ### Theorem 4.1: The Stolz–Cesàro Theorem (TeX label `cstheorem`) -/

/-- **Theorem 4.1 (Stolz–Cesàro theorem, TeX label `cstheorem`, lines 360–365).**
Let `Γ Θ : ℕ → ℝ` be sequences of real numbers such that `Θ` is strictly increasing and tends to
`+∞`. If `(Γ (k + 1) - Γ k) / (Θ (k + 1) - Θ k)` converges to `L`, then `Γ k / Θ k` converges to
`L` as `k → ∞`. -/
theorem tendsto_stolz_cesaro_div {Γ Θ : ℕ → ℝ} {L : ℝ}
    (hΘ_mono : StrictMono Θ) (hΘ_top : Tendsto Θ atTop atTop)
    (hdiv : Tendsto (fun k ↦ (Γ (k + 1) - Γ k) / (Θ (k + 1) - Θ k)) atTop (𝓝 L)) :
    Tendsto (fun k ↦ Γ k / Θ k) atTop (𝓝 L) := by
  have h := Filter.tendsto_stolz_cesaro_atTop hΘ_mono hΘ_top
    (hdiv.congr fun k ↦ by rw [smul_eq_mul, inv_mul_eq_div])
  exact h.congr fun k ↦ by rw [smul_eq_mul, inv_mul_eq_div]

/-- Eventually-strictly-increasing variant of Theorem 4.1 (TeX label `cstheorem`): if
`Θ k < Θ (k + 1)` for all `k ≥ N` and `Θ k → +∞`, then convergence of the difference quotient
`(Γ (k + 1) - Γ k) / (Θ (k + 1) - Θ k) → L` implies `Γ k / Θ k → L`. -/
theorem tendsto_stolz_cesaro_div_eventually {Γ Θ : ℕ → ℝ} {L : ℝ}
    (hΘ_mono : ∃ N, ∀ k ≥ N, Θ k < Θ (k + 1)) (hΘ_top : Tendsto Θ atTop atTop)
    (hdiv : Tendsto (fun k ↦ (Γ (k + 1) - Γ k) / (Θ (k + 1) - Θ k)) atTop (𝓝 L)) :
    Tendsto (fun k ↦ Γ k / Θ k) atTop (𝓝 L) := by
  rcases hΘ_mono with ⟨N, hN⟩
  have hmono_shift : StrictMono (fun k ↦ Θ (k + N)) :=
    strictMono_nat_of_lt_succ fun k ↦ by
      rw [Nat.succ_add]
      exact hN (k + N) (Nat.le_add_left N k)
  have htop_shift : Tendsto (fun k ↦ Θ (k + N)) atTop atTop :=
    (tendsto_add_atTop_iff_nat N).mpr hΘ_top
  have hdiv_shift :
      Tendsto (fun k ↦ (Γ (k + 1 + N) - Γ (k + N)) / (Θ (k + 1 + N) - Θ (k + N)))
        atTop (𝓝 L) := by
    have h1 := (tendsto_add_atTop_iff_nat N).mpr hdiv
    exact h1.congr fun k ↦ by
      have hk : k + N + 1 = k + 1 + N := by omega
      simp only [hk]
  have hres := tendsto_stolz_cesaro_div (Γ := fun k ↦ Γ (k + N)) (Θ := fun k ↦ Θ (k + N))
    hmono_shift htop_shift hdiv_shift
  exact (tendsto_add_atTop_iff_nat N).mp hres

/-! ### Setup and Fundamental Algebraic Identities for Lemma 4.1 -/

/-- The real polynomial evaluation sequence at `z = 1` from Equation (4.11) (`\label{vpformula}`,
lines 345–348): `φ_n(1) = φ_n^*(1) = ∏_{j=0}^{⌊n/2⌋-1} √((1 - τ_j) / (1 + τ_j))`. -/
def vpOne (τ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ range (n / 2), Real.sqrt ((1 - τ j) / (1 + τ j))

theorem vpOne_def (τ : ℕ → ℝ) (n : ℕ) :
    vpOne τ n = ∏ j ∈ range (n / 2), Real.sqrt ((1 - τ j) / (1 + τ j)) := by rfl

@[simp]
theorem vpOne_zero (τ : ℕ → ℝ) : vpOne τ 0 = 1 := by
  simp [vpOne_def]

theorem vpOne_two_mul (τ : ℕ → ℝ) (m : ℕ) :
    vpOne τ (2 * m) = ∏ j ∈ range m, Real.sqrt ((1 - τ j) / (1 + τ j)) := by
  rw [vpOne_def, Nat.mul_div_right m two_pos]

@[simp]
theorem vpOne_two_mul_add_one (τ : ℕ → ℝ) (m : ℕ) :
    vpOne τ (2 * m + 1) = vpOne τ (2 * m) := by
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [vpOne_def, hdiv, vpOne_two_mul]

/-- Consistency of `vpOne` with `opucNormPoly` and `opucNormPolyStar` evaluated at `z = 1`
(Equation (4.11), `\label{vpformula}`). -/
theorem eval_one_opucNormPoly_eq_vpOne {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) {τ : ℕ → ℝ}
    (h_even : ∀ j, simonVerblunsky μ (2 * j) = 0)
    (h_odd : ∀ j, simonVerblunsky μ (2 * j + 1) = (τ j : ℂ)) (n : ℕ) :
    (opucNormPoly μ n).eval 1 = (vpOne τ n : ℂ) ∧
    (opucNormPolyStar μ n).eval 1 = (vpOne τ n : ℂ) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨h1, h2, -, -⟩ := eval_one_opucNormPoly_twoPeriodic hsupp h_even h_odd m
    rw [vpOne_two_mul]
    exact ⟨h1, h2⟩
  · obtain ⟨-, -, h3, h4⟩ := eval_one_opucNormPoly_twoPeriodic hsupp h_even h_odd m
    rw [vpOne_two_mul_add_one, vpOne_two_mul]
    exact ⟨h3, h4⟩

theorem vpOne_two_mul_succ (τ : ℕ → ℝ) (m : ℕ) :
    vpOne τ (2 * (m + 1)) = Real.sqrt ((1 - τ m) / (1 + τ m)) * vpOne τ (2 * m) := by
  rw [vpOne_two_mul, vpOne_two_mul, prod_range_succ, mul_comm]

theorem vpOne_pos {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) (n : ℕ) : 0 < vpOne τ n := by
  rw [vpOne_def]
  refine prod_pos fun j _ ↦ Real.sqrt_pos.mpr (div_pos ?_ ?_)
  · linarith [(abs_lt.mp (hτ j)).2]
  · linarith [(abs_lt.mp (hτ j)).1]

theorem vpOne_sq_pos {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) (n : ℕ) : 0 < vpOne τ n ^ 2 :=
  sq_pos_of_pos (vpOne_pos hτ n)

theorem vpOne_two_mul_succ_sq {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) (m : ℕ) :
    vpOne τ (2 * (m + 1)) ^ 2 = ((1 - τ m) / (1 + τ m)) * vpOne τ (2 * m) ^ 2 := by
  have h1 : 0 < 1 - τ m := by linarith [(abs_lt.mp (hτ m)).2]
  have h2 : 0 < 1 + τ m := by linarith [(abs_lt.mp (hτ m)).1]
  rw [vpOne_two_mul_succ, mul_pow, Real.sq_sqrt (div_nonneg h1.le h2.le)]

/-- The reproducing kernel evaluation `K_n(1, 1) = ∑_{j=0}^n φ_j(1)^2` (Section 4.1, line 372). -/
def knOne (τ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), vpOne τ j ^ 2

theorem knOne_def (τ : ℕ → ℝ) (n : ℕ) :
    knOne τ n = ∑ j ∈ range (n + 1), vpOne τ j ^ 2 := by rfl

theorem knOne_pos {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) (n : ℕ) : 0 < knOne τ n := by
  rw [knOne_def]
  exact sum_pos (fun j _ ↦ vpOne_sq_pos hτ j) ⟨0, mem_range.mpr (Nat.zero_lt_succ n)⟩

theorem vpOne_sq_lt_knOne {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) {n : ℕ} (hn : 0 < n) :
    vpOne τ n ^ 2 < knOne τ n := by
  rw [knOne_def, sum_range_succ]
  have hpos : 0 < ∑ j ∈ range n, vpOne τ j ^ 2 :=
    sum_pos (fun j _ ↦ vpOne_sq_pos hτ j) (nonempty_range_iff.mpr hn.ne')
  linarith

theorem knOne_odd_eq (τ : ℕ → ℝ) (m : ℕ) :
    knOne τ (2 * m + 1) = knOne τ (2 * m) + vpOne τ (2 * m) ^ 2 := by
  rw [knOne_def, sum_range_succ, ← knOne_def, vpOne_two_mul_add_one]

theorem knOne_even_sub {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) (m : ℕ) :
    knOne τ (2 * (m + 1)) - knOne τ (2 * m) = (2 / (1 + τ m)) * vpOne τ (2 * m) ^ 2 := by
  have h2m : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
  have hadd : 1 + τ m ≠ 0 := by linarith [(abs_lt.mp (hτ m)).1]
  calc
    knOne τ (2 * (m + 1)) - knOne τ (2 * m)
      = knOne τ (2 * m + 1) + vpOne τ (2 * (m + 1)) ^ 2 - knOne τ (2 * m) := by
          rw [h2m, knOne_def (τ := τ) (2 * m + 1 + 1), sum_range_succ, ← knOne_def, ← h2m]
    _ = vpOne τ (2 * (m + 1)) ^ 2 + vpOne τ (2 * m) ^ 2 := by
          rw [knOne_odd_eq]; ring
    _ = ((1 - τ m) / (1 + τ m) + 1) * vpOne τ (2 * m) ^ 2 := by
          rw [vpOne_two_mul_succ_sq hτ]; ring
    _ = (2 / (1 + τ m)) * vpOne τ (2 * m) ^ 2 := by
          congr 1; field_simp [hadd]; ring

/-- The sequence `A_n = conj(φ_{n+1}(1)) φ_n^*(1) = φ_{n+1}(1) φ_n(1)` from Equation (4.12)
(`\label{eqn61a}`, line 352). -/
def lemma1A (τ : ℕ → ℝ) (n : ℕ) : ℝ :=
  vpOne τ (n + 1) * vpOne τ n

theorem lemma1A_def (τ : ℕ → ℝ) (n : ℕ) :
    lemma1A τ n = vpOne τ (n + 1) * vpOne τ n := by rfl

theorem lemma1A_even (τ : ℕ → ℝ) (m : ℕ) :
    lemma1A τ (2 * m) = vpOne τ (2 * m) ^ 2 := by
  rw [lemma1A_def, vpOne_two_mul_add_one, sq]

/-- Difference identity for `A_{2m}` (Equation (4.18), line 379):
`A_{2(m+1)} - A_{2m} = (-2 τ_m / (1 + τ_m)) φ_{2m}(1)^2`. -/
theorem lemma1A_even_sub {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) (m : ℕ) :
    lemma1A τ (2 * (m + 1)) - lemma1A τ (2 * m) =
      (-2 * τ m / (1 + τ m)) * vpOne τ (2 * m) ^ 2 := by
  have hadd : 1 + τ m ≠ 0 := by linarith [(abs_lt.mp (hτ m)).1]
  rw [lemma1A_even, lemma1A_even, vpOne_two_mul_succ_sq hτ]
  have h1 : (1 - τ m) / (1 + τ m) - 1 = -2 * τ m / (1 + τ m) := by
    field_simp [hadd]; ring
  calc
    (1 - τ m) / (1 + τ m) * vpOne τ (2 * m) ^ 2 - vpOne τ (2 * m) ^ 2
      = ((1 - τ m) / (1 + τ m) - 1) * vpOne τ (2 * m) ^ 2 := by ring
    _ = (-2 * τ m / (1 + τ m)) * vpOne τ (2 * m) ^ 2 := by rw [h1]

/-- The sequence `B_n = (1 - β) β⁻¹ + K_n(1, 1)` from Equation (4.13) (`\label{eqn61b}`,
line 353, where `β` is the point mass weight). -/
def lemma1B (τ : ℕ → ℝ) (β : ℝ) (n : ℕ) : ℝ :=
  (1 - β) * β⁻¹ + knOne τ n

theorem lemma1B_def (τ : ℕ → ℝ) (β : ℝ) (n : ℕ) :
    lemma1B τ β n = (1 - β) * β⁻¹ + knOne τ n := by rfl

theorem lemma1B_pos {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) {β : ℝ} (hβ : 0 < β ∧ β < 1) (n : ℕ) :
    0 < lemma1B τ β n := by
  rw [lemma1B_def]
  have h1 : 0 < (1 - β) * β⁻¹ := mul_pos (by linarith [hβ.2]) (inv_pos.mpr hβ.1)
  exact add_pos h1 (knOne_pos hτ n)

theorem lemma1B_odd_eq (τ : ℕ → ℝ) (β : ℝ) (m : ℕ) :
    lemma1B τ β (2 * m + 1) = lemma1B τ β (2 * m) + vpOne τ (2 * m) ^ 2 := by
  rw [lemma1B_def, lemma1B_def, knOne_odd_eq]; ring

/-- Difference identity for `B_{2m}` (Equation (4.17), lines 374–376):
`B_{2(m+1)} - B_{2m} = (2 / (1 + τ_m)) φ_{2m}(1)^2`. -/
theorem lemma1B_even_sub {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) (β : ℝ) (m : ℕ) :
    lemma1B τ β (2 * (m + 1)) - lemma1B τ β (2 * m) =
      (2 / (1 + τ m)) * vpOne τ (2 * m) ^ 2 := by
  have hsub : lemma1B τ β (2 * (m + 1)) - lemma1B τ β (2 * m) =
      knOne τ (2 * (m + 1)) - knOne τ (2 * m) := by
    simp only [lemma1B_def]; ring
  rw [hsub, knOne_even_sub hτ]

/-- Difference identity for `A_{2m+1}` (Section 4.2, line 504). -/
theorem lemma1A_odd_sub {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) (m : ℕ) :
    lemma1A τ (2 * (m + 1) + 1) - lemma1A τ (2 * m + 1) =
      (Real.sqrt ((1 - τ (m + 1)) / (1 + τ (m + 1))) * ((1 - τ m) / (1 + τ m)) -
        Real.sqrt ((1 - τ m) / (1 + τ m))) * vpOne τ (2 * m) ^ 2 := by
  have h1 : 2 * (m + 1) + 1 + 1 = 2 * (m + 1 + 1) := by omega
  have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
  rw [lemma1A_def, lemma1A_def, h1, h2, vpOne_two_mul_add_one, vpOne_two_mul_add_one,
    vpOne_two_mul_succ τ (m + 1), mul_assoc, ← sq (vpOne τ (2 * (m + 1))),
    vpOne_two_mul_succ_sq hτ m, vpOne_two_mul_succ τ m]
  ring

/-- Difference identity for `B_{2m+1}` (Section 4.2, lines 507 and 540):
`B_{2(m+1)+1} - B_{2m+1} = 2 φ_{2(m+1)}(1)^2 = 2 ((1 - τ_m) / (1 + τ_m)) φ_{2m}(1)^2`. -/
theorem lemma1B_odd_sub {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) (β : ℝ) (m : ℕ) :
    lemma1B τ β (2 * (m + 1) + 1) - lemma1B τ β (2 * m + 1) =
      2 * vpOne τ (2 * (m + 1)) ^ 2 ∧
    lemma1B τ β (2 * (m + 1) + 1) - lemma1B τ β (2 * m + 1) =
      2 * ((1 - τ m) / (1 + τ m)) * vpOne τ (2 * m) ^ 2 := by
  have h1 : lemma1B τ β (2 * (m + 1) + 1) - lemma1B τ β (2 * m + 1) =
      2 * vpOne τ (2 * (m + 1)) ^ 2 := by
    have hstep :
        lemma1B τ β (2 * (m + 1)) = lemma1B τ β (2 * m + 1) + vpOne τ (2 * (m + 1)) ^ 2 := by
      have hm : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      rw [lemma1B_def, hm, knOne_def, sum_range_succ, ← knOne_def, ← hm, lemma1B_def]
      ring
    rw [lemma1B_odd_eq τ β (m + 1), hstep]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, vpOne_two_mul_succ_sq hτ]; ring

/-- The real point-mass perturbation quantity `Δ_n(1) = (1 - |α_n|²)^{1/2} A_n / B_n`
at `z = 1` (Section 4.1, line 358, and Section 4.2, line 499). -/
def deltaOne (τ : ℕ → ℝ) (β : ℝ) (n : ℕ) : ℝ :=
  (if Even n then 1 else Real.sqrt (1 - τ (n / 2) ^ 2)) * lemma1A τ n / lemma1B τ β n

theorem deltaOne_def (τ : ℕ → ℝ) (β : ℝ) (n : ℕ) :
    deltaOne τ β n =
      (if Even n then 1 else Real.sqrt (1 - τ (n / 2) ^ 2)) * lemma1A τ n / lemma1B τ β n := by
  rfl

/-- For even `n = 2m`, `Δ_{2m}(1) = φ_{2m}(1)^2 / B_{2m}` (Section 4.1, line 358). -/
theorem deltaOne_even (τ : ℕ → ℝ) (β : ℝ) (m : ℕ) :
    deltaOne τ β (2 * m) = vpOne τ (2 * m) ^ 2 / lemma1B τ β (2 * m) := by
  have hev : Even (2 * m) := even_two_mul m
  simp [deltaOne_def, hev, lemma1A_even]

theorem deltaOne_even_pos {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) {β : ℝ} (hβ : 0 < β ∧ β < 1)
    (m : ℕ) : 0 < deltaOne τ β (2 * m) := by
  rw [deltaOne_even]
  exact div_pos (vpOne_sq_pos hτ (2 * m)) (lemma1B_pos hτ hβ (2 * m))

/-- For odd `n = 2m + 1`, `Δ_{2m+1}(1) = (1 - τ_m) φ_{2m}(1)^2 / B_{2m+1}`
(Equation (4.41), `\label{e10}`, line 528). -/
theorem deltaOne_odd {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) (β : ℝ) (m : ℕ) :
    deltaOne τ β (2 * m + 1) = (1 - τ m) * vpOne τ (2 * m) ^ 2 / lemma1B τ β (2 * m + 1) := by
  have hod : ¬ Even (2 * m + 1) := Nat.not_even_bit1 m
  have hdiv : (2 * m + 1) / 2 = m := by omega
  have h1 : 0 < 1 - τ m := by linarith [(abs_lt.mp (hτ m)).2]
  have h2 : 0 < 1 + τ m := by linarith [(abs_lt.mp (hτ m)).1]
  have h2m : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
  rw [deltaOne_def]
  simp only [hod, ↓reduceIte]
  rw [hdiv, lemma1A_def, h2m, vpOne_two_mul_succ, vpOne_two_mul_add_one]
  have hsqrt : Real.sqrt (1 - τ m ^ 2) * Real.sqrt ((1 - τ m) / (1 + τ m)) = 1 - τ m := by
    have hfac : 1 - τ m ^ 2 = (1 - τ m) * (1 + τ m) := by ring
    rw [hfac, Real.sqrt_mul h1.le, Real.sqrt_div h1.le]
    have hne : Real.sqrt (1 + τ m) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
    calc
      Real.sqrt (1 - τ m) * Real.sqrt (1 + τ m) * (Real.sqrt (1 - τ m) / Real.sqrt (1 + τ m))
        = (Real.sqrt (1 - τ m) * Real.sqrt (1 - τ m)) *
            (Real.sqrt (1 + τ m) / Real.sqrt (1 + τ m)) := by ring
      _ = 1 - τ m := by rw [Real.mul_self_sqrt h1.le, div_self hne, mul_one]
  have hnum :
      Real.sqrt (1 - τ m ^ 2) *
          (Real.sqrt ((1 - τ m) / (1 + τ m)) * vpOne τ (2 * m) * vpOne τ (2 * m)) =
        (1 - τ m) * vpOne τ (2 * m) ^ 2 := by
    calc
      Real.sqrt (1 - τ m ^ 2) *
          (Real.sqrt ((1 - τ m) / (1 + τ m)) * vpOne τ (2 * m) * vpOne τ (2 * m))
        = (Real.sqrt (1 - τ m ^ 2) * Real.sqrt ((1 - τ m) / (1 + τ m))) *
            vpOne τ (2 * m) ^ 2 := by ring
      _ = (1 - τ m) * vpOne τ (2 * m) ^ 2 := by rw [hsqrt]
  rw [hnum]

/-- Exact algebraic relation expressing `Δ_{2m+1}(1)` in terms of `Δ_{2m}(1)` and `τ_m`:
`Δ_{2m+1}(1) = (1 - τ_m) Δ_{2m}(1) / (1 + Δ_{2m}(1))`. -/
theorem deltaOne_odd_eq_of_even {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) {β : ℝ}
    (hβ : 0 < β ∧ β < 1) (m : ℕ) :
    deltaOne τ β (2 * m + 1) =
      (1 - τ m) * deltaOne τ β (2 * m) / (1 + deltaOne τ β (2 * m)) := by
  have hB : lemma1B τ β (2 * m) ≠ 0 := (lemma1B_pos hτ hβ (2 * m)).ne'
  have hB1 : lemma1B τ β (2 * m) + vpOne τ (2 * m) ^ 2 ≠ 0 :=
    (add_pos (lemma1B_pos hτ hβ (2 * m)) (vpOne_sq_pos hτ (2 * m))).ne'
  rw [deltaOne_odd hτ, lemma1B_odd_eq, deltaOne_even]
  field_simp [hB, hB1]

/-- Shifted algebraic bridge between `Δ_{2m+1}(1) + τ_m` and `Δ_{2m}(1) + τ_m`:
`Δ_{2m+1}(1) + τ_m = (Δ_{2m}(1) + τ_m) / (1 + Δ_{2m}(1))`. -/
theorem deltaOne_odd_add_tau_eq {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) {β : ℝ}
    (hβ : 0 < β ∧ β < 1) (m : ℕ) :
    deltaOne τ β (2 * m + 1) + τ m =
      (deltaOne τ β (2 * m) + τ m) / (1 + deltaOne τ β (2 * m)) := by
  have hden : 1 + deltaOne τ β (2 * m) ≠ 0 := by
    linarith [deltaOne_even_pos hτ hβ m]
  rw [deltaOne_odd_eq_of_even hτ hβ m]
  field_simp [hden]
  ring

/-! ### Growth and Stolz–Cesàro Asymptotics for Even and Odd Indices (Lemma 4.1) -/

/-- Under the hypotheses of Lemma 4.1 (`-1 < τInf < 0` and `τ_m = τInf - 1 / √m` for `m ≥ m₀`),
`τ_m` converges to `τInf` as `m → ∞`. -/
theorem tendsto_tau_of_eventually_eq {τ : ℕ → ℝ} {τInf : ℝ} {m₀ : ℕ}
    (hτ_eq : ∀ m ≥ m₀, τ m = τInf - 1 / Real.sqrt (m : ℝ)) :
    Tendsto τ atTop (𝓝 τInf) := by
  have hsqrt : Tendsto (fun m : ℕ ↦ 1 / Real.sqrt (m : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ (Real.sqrt (m : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    exact h1.congr fun m ↦ (one_div _).symm
  have hsub : Tendsto (fun m : ℕ ↦ τInf - 1 / Real.sqrt (m : ℝ)) atTop (𝓝 τInf) := by
    simpa using tendsto_const_nhds.sub hsqrt
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop m₀] with m hm
  exact (hτ_eq m hm).symm

/-- Under the hypotheses of Lemma 4.1, `φ_{2m}(1)^2` is eventually strictly increasing and
diverges to `+∞` (Equation (4.16), line 369). -/
theorem tendsto_vpOne_even_sq_atTop {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) {τInf : ℝ}
    (hτInf : -1 < τInf ∧ τInf < 0) {m₀ : ℕ}
    (hτ_eq : ∀ m ≥ m₀, τ m = τInf - 1 / Real.sqrt (m : ℝ)) :
    (∃ N, ∀ m ≥ N, vpOne τ (2 * m) ^ 2 < vpOne τ (2 * (m + 1)) ^ 2) ∧
    Tendsto (fun m ↦ vpOne τ (2 * m) ^ 2) atTop atTop := by
  set r : ℝ := (1 - τInf) / (1 + τInf)
  have h1 : 0 < 1 + τInf := by linarith [hτInf.1]
  have hr_gt_one : 1 < r := by
    dsimp [r]
    rw [one_lt_div h1]
    linarith [hτInf.2]
  have hstep : ∀ m ≥ m₀, r * vpOne τ (2 * m) ^ 2 ≤ vpOne τ (2 * (m + 1)) ^ 2 := by
    intro m hm
    rw [vpOne_two_mul_succ_sq hτ]
    refine mul_le_mul_of_nonneg_right ?_ (vpOne_sq_pos hτ (2 * m)).le
    have hτm_le : τ m ≤ τInf := by
      rw [hτ_eq m hm]
      have : 0 ≤ 1 / Real.sqrt (m : ℝ) := by positivity
      linarith
    have h1m : 0 < 1 + τ m := by linarith [(abs_lt.mp (hτ m)).1]
    dsimp [r]
    rw [div_le_div_iff₀ h1 h1m]
    nlinarith
  refine ⟨⟨m₀, fun m hm ↦ ?_⟩, ?_⟩
  · have hpos : 0 < vpOne τ (2 * m) ^ 2 := vpOne_sq_pos hτ (2 * m)
    have hlt : vpOne τ (2 * m) ^ 2 < r * vpOne τ (2 * m) ^ 2 :=
      lt_mul_of_one_lt_left hpos hr_gt_one
    exact hlt.trans_le (hstep m hm)
  · have hgeom : ∀ d : ℕ, vpOne τ (2 * m₀) ^ 2 * r ^ d ≤ vpOne τ (2 * (m₀ + d)) ^ 2 := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc, pow_succ r d]
        have hmul : vpOne τ (2 * m₀) ^ 2 * (r ^ d * r) = r * (vpOne τ (2 * m₀) ^ 2 * r ^ d) := by
          ring
        rw [hmul]
        exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans
          (hstep (m₀ + d) (Nat.le_add_right m₀ d))
    have htop_shift : Tendsto (fun d : ℕ ↦ vpOne τ (2 * (m₀ + d)) ^ 2) atTop atTop :=
      tendsto_atTop_mono hgeom
        ((tendsto_pow_atTop_atTop_of_one_lt hr_gt_one).const_mul_atTop
          (vpOne_sq_pos hτ (2 * m₀)))
    have htop_add : Tendsto (fun d : ℕ ↦ vpOne τ (2 * (d + m₀)) ^ 2) atTop atTop :=
      htop_shift.congr fun d ↦ by rw [Nat.add_comm]
    exact (tendsto_add_atTop_iff_nat m₀).mp htop_add

/-- Auxiliary error sequence `U_m = B_{2m} / φ_{2m}(1)^2 + 1 / τ_m` for the Stolz–Cesàro
asymptotic expansion in Section 4.1. -/
private def errU (τ : ℕ → ℝ) (β : ℝ) (m : ℕ) : ℝ :=
  lemma1B τ β (2 * m) / vpOne τ (2 * m) ^ 2 + 1 / τ m

/-- Auxiliary numerator sequence `V_m = B_{2m} + φ_{2m}(1)^2 / τ_m = U_m φ_{2m}(1)^2`. -/
private def errV (τ : ℕ → ℝ) (β : ℝ) (m : ℕ) : ℝ :=
  lemma1B τ β (2 * m) + vpOne τ (2 * m) ^ 2 / τ m

private theorem errV_eq_errU_mul {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) (β : ℝ) (m : ℕ) :
    errV τ β m = errU τ β m * vpOne τ (2 * m) ^ 2 := by
  have hpos : vpOne τ (2 * m) ^ 2 ≠ 0 := (vpOne_sq_pos hτ (2 * m)).ne'
  rw [errV, errU, add_mul, div_mul_cancel₀ _ hpos, one_div_mul_eq_div]

/-- Exact telescoping identity for `V_{m+1} - V_m`:
`V_{m+1} - V_m = (1 / τ_{m+1} - 1 / τ_m) φ_{2(m+1)}(1)^2`. -/
private theorem errV_sub {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) (β : ℝ) {m : ℕ}
    (hτm : τ m ≠ 0) :
    errV τ β (m + 1) - errV τ β m =
      (1 / τ (m + 1) - 1 / τ m) * vpOne τ (2 * (m + 1)) ^ 2 := by
  have hadd : 1 + τ m ≠ 0 := by linarith [(abs_lt.mp (hτ m)).1]
  have hdiff : errV τ β (m + 1) - errV τ β m =
      (lemma1B τ β (2 * (m + 1)) - lemma1B τ β (2 * m)) +
        vpOne τ (2 * (m + 1)) ^ 2 / τ (m + 1) - vpOne τ (2 * m) ^ 2 / τ m := by
    dsimp [errV]; ring
  rw [hdiff, lemma1B_even_sub hτ β m]
  have h1 : (2 / (1 + τ m)) * vpOne τ (2 * m) ^ 2 - vpOne τ (2 * m) ^ 2 / τ m =
      -(((1 - τ m) / (1 + τ m)) * vpOne τ (2 * m) ^ 2) / τ m := by
    field_simp [hadd, hτm]; ring
  calc
    (2 / (1 + τ m)) * vpOne τ (2 * m) ^ 2 + vpOne τ (2 * (m + 1)) ^ 2 / τ (m + 1) -
        vpOne τ (2 * m) ^ 2 / τ m
      = vpOne τ (2 * (m + 1)) ^ 2 / τ (m + 1) +
          ((2 / (1 + τ m)) * vpOne τ (2 * m) ^ 2 - vpOne τ (2 * m) ^ 2 / τ m) := by ring
    _ = vpOne τ (2 * (m + 1)) ^ 2 / τ (m + 1) -
          vpOne τ (2 * (m + 1)) ^ 2 / τ m := by
          rw [h1, ← vpOne_two_mul_succ_sq hτ m]; ring
    _ = (1 / τ (m + 1) - 1 / τ m) * vpOne τ (2 * (m + 1)) ^ 2 := by ring

/-- Exact weighted Stolz–Cesàro difference quotient identity for `f_m V_m / φ_{2m}(1)^2`. -/
private theorem weighted_errV_div_sub {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) (β : ℝ)
    (f : ℕ → ℝ) {m : ℕ} (hτm : τ m ≠ 0) :
    (f (m + 1) * errV τ β (m + 1) - f m * errV τ β m) /
        (vpOne τ (2 * (m + 1)) ^ 2 - vpOne τ (2 * m) ^ 2) =
      f (m + 1) * (1 / τ (m + 1) - 1 / τ m) * ((1 - τ m) / (-2 * τ m)) +
        ((f (m + 1) - f m) * errU τ β m) * ((1 + τ m) / (-2 * τ m)) := by
  have h1 : 1 - τ m ≠ 0 := by linarith [(abs_lt.mp (hτ m)).2]
  have h2 : 1 + τ m ≠ 0 := by linarith [(abs_lt.mp (hτ m)).1]
  have hvp0 : vpOne τ (2 * m) ≠ 0 := (vpOne_pos hτ (2 * m)).ne'
  have hnum : f (m + 1) * errV τ β (m + 1) - f m * errV τ β m =
      f (m + 1) * (errV τ β (m + 1) - errV τ β m) + (f (m + 1) - f m) * errV τ β m := by ring
  have hden : vpOne τ (2 * (m + 1)) ^ 2 - vpOne τ (2 * m) ^ 2 =
      (-2 * τ m / (1 + τ m)) * vpOne τ (2 * m) ^ 2 := by
    have hsub := lemma1A_even_sub hτ m
    rwa [lemma1A_even, lemma1A_even] at hsub
  rw [hnum, errV_sub hτ β hτm, errV_eq_errU_mul hτ β m, hden, vpOne_two_mul_succ_sq hτ m]
  field_simp [h1, h2, hvp0, hτm]
  ring

/-- Asymptotic limit of `(m + 1)^{3/2} (1 / τ_{m+1} - 1 / τ_m)` as `m → ∞`. -/
private theorem tendsto_succ_rpow_three_halves_mul_inv_tau_sub {τ : ℕ → ℝ} {τInf : ℝ}
    (hτInf : -1 < τInf ∧ τInf < 0) {m₀ : ℕ}
    (hτ_eq : ∀ m ≥ m₀, τ m = τInf - 1 / Real.sqrt (m : ℝ)) :
    Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * (1 / τ (m + 1) - 1 / τ m))
      atTop (𝓝 (-1 / (2 * τInf ^ 2))) := by
  have hτ_lim : Tendsto τ atTop (𝓝 τInf) := tendsto_tau_of_eventually_eq hτ_eq
  have hτ_succ_lim : Tendsto (fun m ↦ τ (m + 1)) atTop (𝓝 τInf) :=
    (tendsto_add_atTop_iff_nat 1).mpr hτ_lim
  have hτ_ne : τInf ≠ 0 := hτInf.2.ne
  have hratio : Tendsto (fun m : ℕ ↦ Real.sqrt ((m + 1 : ℝ) / (m : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 + (m : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    have h2 : Tendsto (fun m : ℕ ↦ Real.sqrt (1 + (m : ℝ)⁻¹)) atTop (𝓝 (Real.sqrt 1)) :=
      (Real.continuous_sqrt.tendsto 1).comp h1
    rw [Real.sqrt_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    congr 1
    field_simp [hm0]
  have hcomb :
      Tendsto (fun m : ℕ ↦
        -(Real.sqrt ((m + 1 : ℝ) / (m : ℝ)) ^ 2) /
          ((Real.sqrt ((m + 1 : ℝ) / (m : ℝ)) + 1) * τ (m + 1) * τ m))
        atTop (𝓝 (-1 / (2 * τInf ^ 2))) := by
    have hnum : Tendsto (fun m : ℕ ↦ -(Real.sqrt ((m + 1 : ℝ) / (m : ℝ)) ^ 2))
        atTop (𝓝 (-(1 ^ 2 : ℝ))) := (hratio.pow 2).neg
    have hden : Tendsto (fun m : ℕ ↦ (Real.sqrt ((m + 1 : ℝ) / (m : ℝ)) + 1) * τ (m + 1) * τ m)
        atTop (𝓝 ((1 + 1) * τInf * τInf)) :=
      ((hratio.add tendsto_const_nhds).mul hτ_succ_lim).mul hτ_lim
    have hden_ne : (1 + 1) * τInf * τInf ≠ 0 := by positivity
    have hq := hnum.div hden hden_ne
    have htarget : -(1 ^ 2 : ℝ) / ((1 + 1) * τInf * τInf) = -1 / (2 * τInf ^ 2) := by ring
    rwa [htarget] at hq
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (max m₀ 1)] with m hm
  have hm₀ : m₀ ≤ m := le_of_max_le_left hm
  have hm1 : 1 ≤ m := le_of_max_le_right hm
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm1_pos : 0 < (m + 1 : ℝ) := by positivity
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsm1_pos : 0 < Real.sqrt (m + 1 : ℝ) := Real.sqrt_pos.mpr hm1_pos
  have hτm_eq : τ m = τInf - 1 / Real.sqrt (m : ℝ) := hτ_eq m hm₀
  have hτm1_eq : τ (m + 1) = τInf - 1 / Real.sqrt (m + 1 : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using hτ_eq (m + 1) (hm₀.trans (Nat.le_succ m))
  have hτm_ne : τ m ≠ 0 := by
    rw [hτm_eq]
    have : 0 ≤ 1 / Real.sqrt (m : ℝ) := by positivity
    linarith [hτInf.2]
  have hτm1_ne : τ (m + 1) ≠ 0 := by
    rw [hτm1_eq]
    have : 0 ≤ 1 / Real.sqrt (m + 1 : ℝ) := by positivity
    linarith [hτInf.2]
  have hrpow : ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt (m + 1 : ℝ) ^ 3 := by
    have hcast : ((m + 1 : ℕ) : ℝ) = (m + 1 : ℝ) := by push_cast; rfl
    rw [hcast, show (3 / 2 : ℝ) = (1 / 2 : ℝ) * (3 : ℕ) by norm_num, Real.rpow_mul hm1_pos.le,
      Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hsqrt_div :
      Real.sqrt ((m + 1 : ℝ) / (m : ℝ)) = Real.sqrt (m + 1 : ℝ) / Real.sqrt (m : ℝ) :=
    Real.sqrt_div hm1_pos.le (m : ℝ)
  have hsq_m : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
  have hsq_m1 : Real.sqrt (m + 1 : ℝ) ^ 2 = (m + 1 : ℝ) := Real.sq_sqrt hm1_pos.le
  have hdiff_tau : 1 / τ (m + 1) - 1 / τ m =
      -(Real.sqrt (m + 1 : ℝ) - Real.sqrt (m : ℝ)) /
        (Real.sqrt (m + 1 : ℝ) * Real.sqrt (m : ℝ) * τ (m + 1) * τ m) := by
    have hsub_tau : τ m - τ (m + 1) = 1 / Real.sqrt (m + 1 : ℝ) - 1 / Real.sqrt (m : ℝ) := by
      rw [hτm_eq, hτm1_eq]; ring
    calc
      1 / τ (m + 1) - 1 / τ m = (τ m - τ (m + 1)) / (τ (m + 1) * τ m) := by
        field_simp [hτm_ne, hτm1_ne]
      _ = (1 / Real.sqrt (m + 1 : ℝ) - 1 / Real.sqrt (m : ℝ)) / (τ (m + 1) * τ m) := by
        rw [hsub_tau]
      _ = -(Real.sqrt (m + 1 : ℝ) - Real.sqrt (m : ℝ)) /
            (Real.sqrt (m + 1 : ℝ) * Real.sqrt (m : ℝ) * τ (m + 1) * τ m) := by
        field_simp [hsm_pos.ne', hsm1_pos.ne', hτm_ne, hτm1_ne]; ring
  have hrat : Real.sqrt (m + 1 : ℝ) - Real.sqrt (m : ℝ) =
      1 / (Real.sqrt (m + 1 : ℝ) + Real.sqrt (m : ℝ)) := by
    have hsum_ne : Real.sqrt (m + 1 : ℝ) + Real.sqrt (m : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hsum_ne]
    calc
      (Real.sqrt (m + 1 : ℝ) - Real.sqrt (m : ℝ)) * (Real.sqrt (m + 1 : ℝ) + Real.sqrt (m : ℝ))
        = Real.sqrt (m + 1 : ℝ) ^ 2 - Real.sqrt (m : ℝ) ^ 2 := by ring
      _ = 1 := by rw [hsq_m1, hsq_m]; ring
  rw [hrpow, hdiff_tau, hrat, hsqrt_div]
  have hsum_ne : Real.sqrt (m + 1 : ℝ) + Real.sqrt (m : ℝ) ≠ 0 := by positivity
  have hsum_ne' : Real.sqrt (m + 1 : ℝ) / Real.sqrt (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hsm_pos.ne', hsm1_pos.ne', hτm_ne, hτm1_ne, hsum_ne, hsum_ne']

/-- Three-step Stolz–Cesàro bootstrap for `errU τ β m`:
`errU τ β m → 0`, `m * errU τ β m → 0`, and `m^{3/2} * errU τ β m → (1 - τInf) / (4 τInf^3)`. -/
private theorem tendsto_errU_bootstrap {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) {β : ℝ}
    {τInf : ℝ} (hτInf : -1 < τInf ∧ τInf < 0) {m₀ : ℕ}
    (hτ_eq : ∀ m ≥ m₀, τ m = τInf - 1 / Real.sqrt (m : ℝ)) :
    Tendsto (fun m ↦ errU τ β m) atTop (𝓝 0) ∧
    Tendsto (fun m : ℕ ↦ (m : ℝ) * errU τ β m) atTop (𝓝 0) ∧
    Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (3 / 2 : ℝ) * errU τ β m)
      atTop (𝓝 ((1 - τInf) / (4 * τInf ^ 3))) := by
  obtain ⟨hvp_mono, hvp_top⟩ := tendsto_vpOne_even_sq_atTop hτ hτInf hτ_eq
  have hτ_lim : Tendsto τ atTop (𝓝 τInf) := tendsto_tau_of_eventually_eq hτ_eq
  have hτ_ne : τInf ≠ 0 := hτInf.2.ne
  have hτm_ne : ∀ m ≥ m₀, τ m ≠ 0 := fun m hm ↦ by
    rw [hτ_eq m hm]
    have : 0 ≤ 1 / Real.sqrt (m : ℝ) := by positivity
    linarith [hτInf.2]
  have h32_inv :
      Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * (1 / τ (m + 1) - 1 / τ m))
        atTop (𝓝 (-1 / (2 * τInf ^ 2))) :=
    tendsto_succ_rpow_three_halves_mul_inv_tau_sub hτInf hτ_eq
  have hfac1 : Tendsto (fun m ↦ (1 - τ m) / (-2 * τ m)) atTop (𝓝 ((1 - τInf) / (-2 * τInf))) :=
    (tendsto_const_nhds.sub hτ_lim).div (hτ_lim.const_mul (-2)) (by simp [hτ_ne])
  have hfac2 : Tendsto (fun m ↦ (1 + τ m) / (-2 * τ m)) atTop (𝓝 ((1 + τInf) / (-2 * τInf))) :=
    (tendsto_const_nhds.add hτ_lim).div (hτ_lim.const_mul (-2)) (by simp [hτ_ne])
  -- Step 1: `errU τ β m → 0`
  have hU0 : Tendsto (fun m ↦ errU τ β m) atTop (𝓝 0) := by
    have hinv_tau : Tendsto (fun m ↦ 1 / τ (m + 1) - 1 / τ m) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m ↦ 1 / τ m) atTop (𝓝 (1 / τInf)) :=
        tendsto_const_nhds.div hτ_lim hτ_ne
      simpa using ((tendsto_add_atTop_iff_nat 1).mpr h1).sub h1
    have hq0 : Tendsto (fun m ↦ (errV τ β (m + 1) - errV τ β m) /
        (vpOne τ (2 * (m + 1)) ^ 2 - vpOne τ (2 * m) ^ 2)) atTop (𝓝 0) := by
      have hprod : Tendsto (fun m ↦ (1 / τ (m + 1) - 1 / τ m) * ((1 - τ m) / (-2 * τ m)))
          atTop (𝓝 0) := by
        simpa using hinv_tau.mul hfac1
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop m₀] with m hm
      have hw := weighted_errV_div_sub hτ β (fun _ ↦ (1 : ℝ)) (hτm_ne m hm)
      simpa using hw.symm
    have hsc := tendsto_stolz_cesaro_div_eventually hvp_mono hvp_top hq0
    refine hsc.congr fun m ↦ ?_
    rw [errV_eq_errU_mul hτ β m, mul_div_cancel_right₀ _ (vpOne_sq_pos hτ (2 * m)).ne']
  -- Step 2: `(m : ℝ) * errU τ β m → 0`
  have hU1 : Tendsto (fun m : ℕ ↦ (m : ℝ) * errU τ β m) atTop (𝓝 0) := by
    have hm_inv_tau : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (1 / τ (m + 1) - 1 / τ m))
        atTop (𝓝 0) := by
      have hsqrt_inv : Tendsto (fun m : ℕ ↦ (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
        (tendsto_add_atTop_iff_nat 1).mpr
          (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
      have hprod := h32_inv.mul hsqrt_inv
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with m _
      have hpos : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
      have hrpow : ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) =
          ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
          Real.sqrt_eq_rpow]
      rw [hrpow]
      have hsne : Real.sqrt ((m + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hsne]
    have hq1 : Tendsto (fun m : ℕ ↦
        (((m + 1 : ℕ) : ℝ) * errV τ β (m + 1) - (m : ℝ) * errV τ β m) /
          (vpOne τ (2 * (m + 1)) ^ 2 - vpOne τ (2 * m) ^ 2)) atTop (𝓝 0) := by
      have hcomb : Tendsto (fun m : ℕ ↦
          ((m + 1 : ℕ) : ℝ) * (1 / τ (m + 1) - 1 / τ m) * ((1 - τ m) / (-2 * τ m)) +
            errU τ β m * ((1 + τ m) / (-2 * τ m))) atTop (𝓝 0) := by
        simpa using (hm_inv_tau.mul hfac1).add (hU0.mul hfac2)
      refine hcomb.congr' ?_
      filter_upwards [eventually_ge_atTop m₀] with m hm
      have hw := weighted_errV_div_sub hτ β (fun k : ℕ ↦ (k : ℝ)) (hτm_ne m hm)
      have hsub_one : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
      rw [hw, hsub_one, one_mul]
    have hsc := tendsto_stolz_cesaro_div_eventually
      (Γ := fun k : ℕ ↦ (k : ℝ) * errV τ β k) hvp_mono hvp_top hq1
    refine hsc.congr fun m ↦ ?_
    rw [errV_eq_errU_mul hτ β m, ← mul_assoc,
      mul_div_cancel_right₀ _ (vpOne_sq_pos hτ (2 * m)).ne']
  -- Step 3: `(m : ℝ) ^ (3 / 2 : ℝ) * errU τ β m → (1 - τInf) / (4 * τInf ^ 3)`
  have hU32 : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (3 / 2 : ℝ) * errU τ β m)
      atTop (𝓝 ((1 - τInf) / (4 * τInf ^ 3))) := by
    have hrem : Tendsto (fun m : ℕ ↦
        ((((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) - (m : ℝ) ^ (3 / 2 : ℝ)) * errU τ β m))
        atTop (𝓝 0) := by
      have hdiff_div_m : Tendsto (fun m : ℕ ↦
          (((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) - (m : ℝ) ^ (3 / 2 : ℝ)) / (m : ℝ))
          atTop (𝓝 0) := by
        have hzero : Tendsto (fun m : ℕ ↦ (3 : ℝ) * (Real.sqrt (m : ℝ))⁻¹) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 3
        refine squeeze_zero' ?_ ?_ hzero
        · filter_upwards [eventually_gt_atTop 0] with m hm
          have hle : (m : ℝ) ^ (3 / 2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg m)
              (Nat.cast_le.mpr (Nat.le_succ m)) (by positivity)
          exact div_nonneg (sub_nonneg.mpr hle) (Nat.cast_nonneg m)
        · filter_upwards [eventually_ge_atTop 1] with m hm
          have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
          have hm1_pos : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
          have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
          have hsm1_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
          have hr1 : ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 3 := by
            rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) * (3 : ℕ) by norm_num, Real.rpow_mul hm1_pos.le,
              Real.rpow_natCast, Real.sqrt_eq_rpow]
          have hr0 : (m : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt (m : ℝ) ^ 3 := by
            rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) * (3 : ℕ) by norm_num, Real.rpow_mul hm_pos.le,
              Real.rpow_natCast, Real.sqrt_eq_rpow]
          have hsq1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) :=
            Real.sq_sqrt hm1_pos.le
          have hsq0 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
          have hrat : Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ) =
              1 / (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) := by
            have hsum_ne : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≠ 0 := by positivity
            rw [eq_div_iff hsum_ne]
            calc
              (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
                  (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))
                = Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (m : ℝ) ^ 2 := by ring
              _ = 1 := by rw [hsq1, hsq0]; push_cast; ring
          have hcube : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 3 - Real.sqrt (m : ℝ) ^ 3 =
              (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
                (Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 +
                  Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) +
                  Real.sqrt (m : ℝ) ^ 2) := by ring
          have hle_s : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_succ m))
          have hle_m1 : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
            have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
            push_cast; linarith
          have hnum_le : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 3 - Real.sqrt (m : ℝ) ^ 3 ≤
              3 * (m : ℝ) / Real.sqrt (m : ℝ) := by
            rw [hcube, hrat, one_div_mul_eq_div]
            have hsum_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) := by positivity
            rw [div_le_div_iff₀ hsum_pos hsm_pos]
            have hprod_le : Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) =
                Real.sqrt ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
              rw [mul_assoc, ← sq, hsq0]
            nlinarith [hsq1, hsq0, hle_s, hle_m1, hprod_le]
          rw [hr1, hr0]
          calc
            (Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 3 - Real.sqrt (m : ℝ) ^ 3) / (m : ℝ)
              ≤ (3 * (m : ℝ) / Real.sqrt (m : ℝ)) / (m : ℝ) :=
                div_le_div_of_nonneg_right hnum_le hm_pos.le
            _ = (3 : ℝ) * (Real.sqrt (m : ℝ))⁻¹ := by
                field_simp [hm_pos.ne', hsm_pos.ne']
      have hprod := hdiff_div_m.mul hU1
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with m hm
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      field_simp [hm0]
    have hq32 : Tendsto (fun m : ℕ ↦
        (((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * errV τ β (m + 1) -
          (m : ℝ) ^ (3 / 2 : ℝ) * errV τ β m) /
          (vpOne τ (2 * (m + 1)) ^ 2 - vpOne τ (2 * m) ^ 2))
        atTop (𝓝 ((1 - τInf) / (4 * τInf ^ 3))) := by
      have hcomb := (h32_inv.mul hfac1).add (hrem.mul hfac2)
      have htarget : (-1 / (2 * τInf ^ 2)) * ((1 - τInf) / (-2 * τInf)) +
          0 * ((1 + τInf) / (-2 * τInf)) = (1 - τInf) / (4 * τInf ^ 3) := by
        field_simp [hτ_ne]; ring
      rw [htarget] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_ge_atTop m₀] with m hm
      exact (weighted_errV_div_sub hτ β (fun k : ℕ ↦ (k : ℝ) ^ (3 / 2 : ℝ)) (hτm_ne m hm)).symm
    have hsc := tendsto_stolz_cesaro_div_eventually
      (Γ := fun k : ℕ ↦ (k : ℝ) ^ (3 / 2 : ℝ) * errV τ β k) hvp_mono hvp_top hq32
    refine hsc.congr fun m ↦ ?_
    rw [errV_eq_errU_mul hτ β m, ← mul_assoc,
      mul_div_cancel_right₀ _ (vpOne_sq_pos hτ (2 * m)).ne']
  exact ⟨hU0, hU1, hU32⟩

/-- Pointwise factorization `Δ_{2m}(1) + τ_m = Δ_{2m}(1) * τ_m * U_m`. -/
private theorem deltaOne_even_add_tau_eq_mul_errU {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) {β : ℝ}
    (hβ : 0 < β ∧ β < 1) {m : ℕ} (hτm : τ m ≠ 0) :
    deltaOne τ β (2 * m) + τ m = deltaOne τ β (2 * m) * τ m * errU τ β m := by
  have hB : lemma1B τ β (2 * m) ≠ 0 := (lemma1B_pos hτ hβ (2 * m)).ne'
  have hvp : vpOne τ (2 * m) ≠ 0 := (vpOne_pos hτ (2 * m)).ne'
  rw [deltaOne_even, errU]
  field_simp [hB, hvp, hτm]
  ring

/-- **Section 4.1, Equation (4.26) (`\label{e6}`, lines 431–438).**
Under the hypotheses of Lemma 4.1, `B_{2m} / φ_{2m}(1)^2 → -1 / τInf` and
`K_{2m}(1, 1) / φ_{2m}(1)^2 → -1 / τInf` as `m → ∞`. -/
theorem tendsto_knOne_even_div_vpOne_sq {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) {β : ℝ}
    {τInf : ℝ} (hτInf : -1 < τInf ∧ τInf < 0) {m₀ : ℕ}
    (hτ_eq : ∀ m ≥ m₀, τ m = τInf - 1 / Real.sqrt (m : ℝ)) :
    Tendsto (fun m ↦ lemma1B τ β (2 * m) / vpOne τ (2 * m) ^ 2) atTop (𝓝 (-1 / τInf)) ∧
    Tendsto (fun m ↦ knOne τ (2 * m) / vpOne τ (2 * m) ^ 2) atTop (𝓝 (-1 / τInf)) := by
  obtain ⟨hU0, -, -⟩ := tendsto_errU_bootstrap (β := β) hτ hτInf hτ_eq
  have hτ_lim : Tendsto τ atTop (𝓝 τInf) := tendsto_tau_of_eventually_eq hτ_eq
  have hinv_tau : Tendsto (fun m ↦ 1 / τ m) atTop (𝓝 (1 / τInf)) :=
    tendsto_const_nhds.div hτ_lim hτInf.2.ne
  have hB : Tendsto (fun m ↦ lemma1B τ β (2 * m) / vpOne τ (2 * m) ^ 2)
      atTop (𝓝 (-1 / τInf)) := by
    have hsub := hU0.sub hinv_tau
    have htarget : 0 - 1 / τInf = -1 / τInf := by ring
    rw [htarget] at hsub
    exact hsub.congr fun m ↦ by dsimp [errU]; ring
  refine ⟨hB, ?_⟩
  obtain ⟨-, hvp_top⟩ := tendsto_vpOne_even_sq_atTop hτ hτInf hτ_eq
  have hconst : Tendsto (fun m ↦ ((1 - β) * β⁻¹) / vpOne τ (2 * m) ^ 2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hvp_top.inv_tendsto_atTop.const_mul ((1 - β) * β⁻¹)
  have hK := hB.sub hconst
  rw [sub_zero] at hK
  exact hK.congr fun m ↦ by simp only [lemma1B_def, add_div, add_sub_cancel_left]

/-- **Section 4.1, Equation (4.19) (line 384).**
Under the hypotheses of Lemma 4.1, `lim_{m → ∞} Δ_{2m}(1) = -τInf`. -/
theorem tendsto_deltaOne_even {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) {β : ℝ}
    {τInf : ℝ} (hτInf : -1 < τInf ∧ τInf < 0) {m₀ : ℕ}
    (hτ_eq : ∀ m ≥ m₀, τ m = τInf - 1 / Real.sqrt (m : ℝ)) :
    Tendsto (fun m ↦ deltaOne τ β (2 * m)) atTop (𝓝 (-τInf)) := by
  have hB := (tendsto_knOne_even_div_vpOne_sq (β := β) hτ hτInf hτ_eq).1
  have hne : -1 / τInf ≠ 0 := div_ne_zero (by norm_num) hτInf.2.ne
  have hinv := hB.inv₀ hne
  have htarget : (-1 / τInf)⁻¹ = -τInf := by field_simp [hτInf.2.ne]
  rw [htarget] at hinv
  exact hinv.congr fun m ↦ by rw [deltaOne_even, inv_div]

/-- **Section 4.1, Equations (4.33)–(4.36) (`L_3`, lines 478–493).**
For even `n = 2m`, `m^{3/2} (Δ_{2m}(1) + τInf - 1 / √m)` converges to `(τInf - 1) / (4 τInf)`. -/
theorem tendsto_rpow_mul_deltaOne_even_third_order {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1)
    {β : ℝ} (hβ : 0 < β ∧ β < 1) {τInf : ℝ} (hτInf : -1 < τInf ∧ τInf < 0) {m₀ : ℕ}
    (hτ_eq : ∀ m ≥ m₀, τ m = τInf - 1 / Real.sqrt (m : ℝ)) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (3 / 2 : ℝ) *
        (deltaOne τ β (2 * m) + τInf - 1 / Real.sqrt (m : ℝ)))
      atTop (𝓝 ((τInf - 1) / (4 * τInf))) := by
  obtain ⟨-, -, hU32⟩ := tendsto_errU_bootstrap (β := β) hτ hτInf hτ_eq
  have hΔ := tendsto_deltaOne_even (β := β) hτ hτInf hτ_eq
  have hτ_lim : Tendsto τ atTop (𝓝 τInf) := tendsto_tau_of_eventually_eq hτ_eq
  have hprod := (hΔ.mul hτ_lim).mul hU32
  have htarget : -τInf * τInf * ((1 - τInf) / (4 * τInf ^ 3)) = (τInf - 1) / (4 * τInf) := by
    field_simp [hτInf.2.ne]; ring
  rw [htarget] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop m₀] with m hm
  have hτm : τ m ≠ 0 := by
    rw [hτ_eq m hm]
    have : 0 ≤ 1 / Real.sqrt (m : ℝ) := by positivity
    linarith [hτInf.2]
  have heq : deltaOne τ β (2 * m) + τInf - 1 / Real.sqrt (m : ℝ) =
      deltaOne τ β (2 * m) + τ m := by rw [hτ_eq m hm]; ring
  rw [heq, deltaOne_even_add_tau_eq_mul_errU hτ hβ hτm]
  ring

/-- **Section 4.1, Equations (4.28)–(4.32) (`L_2 = 0`, `\label{e13}`, lines 454–475).**
For even `n = 2m`, `m (Δ_{2m}(1) + τInf - 1 / √m)` converges to `0`. -/
theorem tendsto_mul_deltaOne_even_second_order {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1)
    {β : ℝ} (hβ : 0 < β ∧ β < 1) {τInf : ℝ} (hτInf : -1 < τInf ∧ τInf < 0) {m₀ : ℕ}
    (hτ_eq : ∀ m ≥ m₀, τ m = τInf - 1 / Real.sqrt (m : ℝ)) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) * (deltaOne τ β (2 * m) + τInf - 1 / Real.sqrt (m : ℝ)))
      atTop (𝓝 0) := by
  obtain ⟨-, hU1, -⟩ := tendsto_errU_bootstrap (β := β) hτ hτInf hτ_eq
  have hΔ := tendsto_deltaOne_even (β := β) hτ hτInf hτ_eq
  have hτ_lim : Tendsto τ atTop (𝓝 τInf) := tendsto_tau_of_eventually_eq hτ_eq
  have hprod := (hΔ.mul hτ_lim).mul hU1
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop m₀] with m hm
  have hτm : τ m ≠ 0 := by
    rw [hτ_eq m hm]
    have : 0 ≤ 1 / Real.sqrt (m : ℝ) := by positivity
    linarith [hτInf.2]
  have heq : deltaOne τ β (2 * m) + τInf - 1 / Real.sqrt (m : ℝ) =
      deltaOne τ β (2 * m) + τ m := by rw [hτ_eq m hm]; ring
  rw [heq, deltaOne_even_add_tau_eq_mul_errU hτ hβ hτm]
  ring

/-- **Section 4.1, Equations (4.20)–(4.21) & (4.27) (`\label{e0}`, `\label{e1}`, lines 389–447).**
For even `n = 2m`, `√m (Δ_{2m}(1) + τInf)` converges to `1`. -/
theorem tendsto_sqrt_mul_deltaOne_even_add {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1)
    {β : ℝ} (hβ : 0 < β ∧ β < 1) {τInf : ℝ} (hτInf : -1 < τInf ∧ τInf < 0) {m₀ : ℕ}
    (hτ_eq : ∀ m ≥ m₀, τ m = τInf - 1 / Real.sqrt (m : ℝ)) :
    Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ) * (deltaOne τ β (2 * m) + τInf))
      atTop (𝓝 1) := by
  have hL2 := tendsto_mul_deltaOne_even_second_order hτ hβ hτInf hτ_eq
  have hsqrt_inv : Tendsto (fun m : ℕ ↦ (Real.sqrt (m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hcomb : Tendsto (fun m : ℕ ↦
      1 + (Real.sqrt (m : ℝ))⁻¹ *
        ((m : ℝ) * (deltaOne τ β (2 * m) + τInf - 1 / Real.sqrt (m : ℝ))))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hsqrt_inv.mul hL2)
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  let s : ℝ := Real.sqrt (m : ℝ)
  let d : ℝ := deltaOne τ β (2 * m) + τInf
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  have hsq : (m : ℝ) = s ^ 2 := (Real.sq_sqrt hm_pos.le).symm
  change 1 + s⁻¹ * ((m : ℝ) * (d - 1 / s)) = s * d
  rw [hsq]
  field_simp [hs_ne]
  ring

/-- **Section 4.2, Equation (4.40) (line 512).**
For odd `n = 2m + 1`, `lim_{m → ∞} Δ_{2m+1}(1) = -τInf`. -/
theorem tendsto_deltaOne_odd {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1) {β : ℝ}
    (hβ : 0 < β ∧ β < 1) {τInf : ℝ} (hτInf : -1 < τInf ∧ τInf < 0) {m₀ : ℕ}
    (hτ_eq : ∀ m ≥ m₀, τ m = τInf - 1 / Real.sqrt (m : ℝ)) :
    Tendsto (fun m ↦ deltaOne τ β (2 * m + 1)) atTop (𝓝 (-τInf)) := by
  have hΔ := tendsto_deltaOne_even (β := β) hτ hτInf hτ_eq
  have hτ_lim : Tendsto τ atTop (𝓝 τInf) := tendsto_tau_of_eventually_eq hτ_eq
  have h1 : 1 + -τInf ≠ 0 := by linarith [hτInf.2]
  have hq := (((tendsto_const_nhds (x := (1 : ℝ))).sub hτ_lim).mul hΔ).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add hΔ) h1
  have htarget : (1 - τInf) * -τInf / (1 + -τInf) = -τInf := by
    field_simp [h1]; ring
  rw [htarget] at hq
  exact hq.congr fun m ↦ (deltaOne_odd_eq_of_even hτ hβ m).symm

/-- **Section 4.2, Equations (4.54)–(4.55) (`L_3'`, lines 605–611).**
For odd `n = 2m + 1`, `m^{3/2} (Δ_{2m+1}(1) + τInf - 1 / √m)` converges to `-1 / (4 τInf)`. -/
theorem tendsto_rpow_mul_deltaOne_odd_third_order {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1)
    {β : ℝ} (hβ : 0 < β ∧ β < 1) {τInf : ℝ} (hτInf : -1 < τInf ∧ τInf < 0) {m₀ : ℕ}
    (hτ_eq : ∀ m ≥ m₀, τ m = τInf - 1 / Real.sqrt (m : ℝ)) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (3 / 2 : ℝ) *
        (deltaOne τ β (2 * m + 1) + τInf - 1 / Real.sqrt (m : ℝ)))
      atTop (𝓝 (-1 / (4 * τInf))) := by
  have hL3 := tendsto_rpow_mul_deltaOne_even_third_order hτ hβ hτInf hτ_eq
  have hΔ := tendsto_deltaOne_even (β := β) hτ hτInf hτ_eq
  have h1 : 1 + -τInf ≠ 0 := by linarith [hτInf.2]
  have hq := hL3.div ((tendsto_const_nhds (x := (1 : ℝ))).add hΔ) h1
  have htarget : ((τInf - 1) / (4 * τInf)) / (1 + -τInf) = -1 / (4 * τInf) := by
    field_simp [h1, hτInf.2.ne]; ring
  rw [htarget] at hq
  refine hq.congr' ?_
  filter_upwards [eventually_ge_atTop m₀] with m hm
  have heq_odd : deltaOne τ β (2 * m + 1) + τInf - 1 / Real.sqrt (m : ℝ) =
      deltaOne τ β (2 * m + 1) + τ m := by rw [hτ_eq m hm]; ring
  have heq_even : deltaOne τ β (2 * m) + τInf - 1 / Real.sqrt (m : ℝ) =
      deltaOne τ β (2 * m) + τ m := by rw [hτ_eq m hm]; ring
  rw [Pi.div_apply, heq_odd, heq_even, deltaOne_odd_add_tau_eq hτ hβ m, mul_div_assoc]

/-- **Section 4.2, Equations (4.48)–(4.53) (`L_2' = 0`, `\label{e15}`, lines 567–601).**
For odd `n = 2m + 1`, `m (Δ_{2m+1}(1) + τInf - 1 / √m)` converges to `0`. -/
theorem tendsto_mul_deltaOne_odd_second_order {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1)
    {β : ℝ} (hβ : 0 < β ∧ β < 1) {τInf : ℝ} (hτInf : -1 < τInf ∧ τInf < 0) {m₀ : ℕ}
    (hτ_eq : ∀ m ≥ m₀, τ m = τInf - 1 / Real.sqrt (m : ℝ)) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) * (deltaOne τ β (2 * m + 1) + τInf - 1 / Real.sqrt (m : ℝ)))
      atTop (𝓝 0) := by
  have hL2 := tendsto_mul_deltaOne_even_second_order hτ hβ hτInf hτ_eq
  have hΔ := tendsto_deltaOne_even (β := β) hτ hτInf hτ_eq
  have h1 : 1 + -τInf ≠ 0 := by linarith [hτInf.2]
  have hq := hL2.div ((tendsto_const_nhds (x := (1 : ℝ))).add hΔ) h1
  rw [zero_div] at hq
  refine hq.congr' ?_
  filter_upwards [eventually_ge_atTop m₀] with m hm
  have heq_odd : deltaOne τ β (2 * m + 1) + τInf - 1 / Real.sqrt (m : ℝ) =
      deltaOne τ β (2 * m + 1) + τ m := by rw [hτ_eq m hm]; ring
  have heq_even : deltaOne τ β (2 * m) + τInf - 1 / Real.sqrt (m : ℝ) =
      deltaOne τ β (2 * m) + τ m := by rw [hτ_eq m hm]; ring
  rw [Pi.div_apply, heq_odd, heq_even, deltaOne_odd_add_tau_eq hτ hβ m, mul_div_assoc]

/-- **Section 4.2, Equations (4.39) & (4.47) (`\label{e7}`, lines 517 and 562).**
For odd `n = 2m + 1`, `√m (Δ_{2m+1}(1) + τInf)` converges to `1`. -/
theorem tendsto_sqrt_mul_deltaOne_odd_add {τ : ℕ → ℝ} (hτ : ∀ j, |τ j| < 1)
    {β : ℝ} (hβ : 0 < β ∧ β < 1) {τInf : ℝ} (hτInf : -1 < τInf ∧ τInf < 0) {m₀ : ℕ}
    (hτ_eq : ∀ m ≥ m₀, τ m = τInf - 1 / Real.sqrt (m : ℝ)) :
    Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ) * (deltaOne τ β (2 * m + 1) + τInf))
      atTop (𝓝 1) := by
  have hL2 := tendsto_mul_deltaOne_odd_second_order hτ hβ hτInf hτ_eq
  have hsqrt_inv : Tendsto (fun m : ℕ ↦ (Real.sqrt (m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hcomb : Tendsto (fun m : ℕ ↦
      1 + (Real.sqrt (m : ℝ))⁻¹ *
        ((m : ℝ) * (deltaOne τ β (2 * m + 1) + τInf - 1 / Real.sqrt (m : ℝ))))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hsqrt_inv.mul hL2)
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  let s : ℝ := Real.sqrt (m : ℝ)
  let d : ℝ := deltaOne τ β (2 * m + 1) + τInf
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  have hsq : (m : ℝ) = s ^ 2 := (Real.sq_sqrt hm_pos.le).symm
  change 1 + s⁻¹ * ((m : ℝ) * (d - 1 / s)) = s * d
  rw [hsq]
  field_simp [hs_ne]
  ring

/-- **Concrete Counterexample to the Claimed Third-Order Coefficient `1 + 1 / (2 τ_∞)` in
Lemma 4.1 (`\label{lemma1}`, lines 323, 492, 610).**
At `τInf = -1 / 2` (corresponding to `y = √3`), `β = 1 / 2`, and
`τ_m = -1 / 2 - 1 / max 3 √m` (so `|τ_j| < 1` for all `j` and `τ_m = τInf - 1 / √m` for all
`m ≥ 9`), the paper's claimed third-order coefficient `1 + 1 / (2 τInf)` equals `0`, whereas
`m^{3/2} (Δ_{2m}(1) + τInf - 1 / √m)` converges to `3 / 4 ≠ 0` and
`m^{3/2} (Δ_{2m+1}(1) + τInf - 1 / √m)` converges to `1 / 2 ≠ 0`. -/
theorem exists_counterexample_lemma1_third_order :
    ∃ (τ : ℕ → ℝ) (τInf β : ℝ) (m₀ : ℕ),
      (-1 < τInf ∧ τInf < 0) ∧
      (0 < β ∧ β < 1) ∧
      (∀ j, |τ j| < 1) ∧
      (1 ≤ m₀ ∧ ∀ m ≥ m₀, τ m = τInf - 1 / Real.sqrt (m : ℝ)) ∧
      Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (3 / 2 : ℝ) *
        (deltaOne τ β (2 * m) + τInf - 1 / Real.sqrt (m : ℝ))) atTop (𝓝 (3 / 4)) ∧
      Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (3 / 2 : ℝ) *
        (deltaOne τ β (2 * m + 1) + τInf - 1 / Real.sqrt (m : ℝ))) atTop (𝓝 (1 / 2)) ∧
      ¬ Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (3 / 2 : ℝ) *
        (deltaOne τ β (2 * m) + τInf - 1 / Real.sqrt (m : ℝ)))
          atTop (𝓝 (1 + 1 / (2 * τInf))) ∧
      ¬ Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (3 / 2 : ℝ) *
        (deltaOne τ β (2 * m + 1) + τInf - 1 / Real.sqrt (m : ℝ)))
          atTop (𝓝 (1 + 1 / (2 * τInf))) := by
  let τ : ℕ → ℝ := fun m ↦ -1 / 2 - 1 / max 3 (Real.sqrt (m : ℝ))
  have hτ : ∀ j, |τ j| < 1 := by
    intro j
    have hmax_ge : (3 : ℝ) ≤ max 3 (Real.sqrt (j : ℝ)) := le_max_left 3 _
    have hinv_pos : 0 < 1 / max 3 (Real.sqrt (j : ℝ)) := by positivity
    have hinv_le : 1 / max 3 (Real.sqrt (j : ℝ)) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) hmax_ge
    rw [abs_lt]; dsimp [τ]; constructor <;> linarith
  have hτ_eq : ∀ m ≥ 9, τ m = -1 / 2 - 1 / Real.sqrt (m : ℝ) := fun m hm ↦ by
    have hsqrt3 : (3 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      have h9 : (3 : ℝ) = Real.sqrt 9 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h9]
      exact Real.sqrt_le_sqrt (Nat.cast_le.mpr hm)
    dsimp [τ]; rw [max_eq_right hsqrt3]
  have hβ : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
  have hτInf : (-1 : ℝ) < -1 / 2 ∧ (-1 / 2 : ℝ) < 0 := by norm_num
  have hlim_even : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (3 / 2 : ℝ) *
      (deltaOne τ (1 / 2) (2 * m) + (-1 / 2) - 1 / Real.sqrt (m : ℝ)))
      atTop (𝓝 (3 / 4)) := by
    have h := tendsto_rpow_mul_deltaOne_even_third_order hτ hβ hτInf hτ_eq
    simpa [show ((-1 / 2 : ℝ) - 1) / (4 * (-1 / 2)) = 3 / 4 by norm_num] using h
  have hlim_odd : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (3 / 2 : ℝ) *
      (deltaOne τ (1 / 2) (2 * m + 1) + (-1 / 2) - 1 / Real.sqrt (m : ℝ)))
      atTop (𝓝 (1 / 2)) := by
    have h := tendsto_rpow_mul_deltaOne_odd_third_order hτ hβ hτInf hτ_eq
    simpa [show (-1 : ℝ) / (4 * (-1 / 2)) = 1 / 2 by norm_num] using h
  refine ⟨τ, -1 / 2, 1 / 2, 9, hτInf, hβ, hτ, ⟨by decide, hτ_eq⟩, hlim_even, hlim_odd, ?_, ?_⟩
  · intro hbad
    have heq := tendsto_nhds_unique hlim_even hbad
    norm_num at heq
  · intro hbad
    have heq := tendsto_nhds_unique hlim_odd hbad
    norm_num at heq

end Papers.arxiv_1009_1631
