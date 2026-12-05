module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Forger, Mário Otávio Salles,
   "Hamiltonian Vector Fields on Multiphase Spaces of Classical Field Theory", arXiv:1010.0337
   (v1), https://arxiv.org/abs/1010.0337v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1010_0337.Defs
public import Papers.arxiv_1010_0337.MultisymplecticForms
public import Papers.arxiv_1010_0337.MultisymplecticComponents
public import Papers.arxiv_1010_0337.MultisymplecticReverse
public import Papers.arxiv_1010_0337.MultisymplecticPotentials
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Analysis.Calculus.DifferentialForm.LieDeriv
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import TauCeti.Analysis.Normed.Module.Alternating.Wedge

/-!
# Classification of Multisymplectic Hamiltonian Vector Fields

This module proves Theorem 1 of Forger and Salles (`arXiv:1010.0337v1`),
classifying locally, globally, and exact Hamiltonian vector fields on extended multiphase space
in canonical Darboux coordinates `(x^μ, q^i, p_i^μ, p)` when `2 ≤ n = k + 2` and `0 < N`, together
with literal `+`-sign counterexamples, the `n = 1` boundary counterexample, and a non-vacuous
joint witness.

## Main declarations

- `locallyMultihamiltonianOn_ball_iff_components`: Theorem 1 equivalence between
  `d(i_X ω) = 0` and the repaired component equations (Equations (13) and (14)) on a ball.
- `locallyMultihamiltonianOn_iff_locally_components`: Theorem 1 local equivalence on an open set
  `U`.
- `exactMultihamiltonianOn_of_components_iff`, `exactMultihamiltonianOn_ball_iff_components`:
  characterization of exact multihamiltonian vector fields (`L_X θ = 0 ↔ f₀ = 0`).
- `multisymplectic_literal_plus_counterexample`: literal `+`-sign counterexample for the
  `+ ∂f₀^μ/∂q^i` and `+ ∂f₀^μ/∂x^μ` signs in Equations (13)–(14).
- `multisymplectic_n_one_counterexample`: sharpness of `2 ≤ n` (`∂X^0/∂p_0^0 = 0` fails at
  `n = 1`).
- `multisymplectic_example_nonvacuous`: non-vacuous joint witness at `n = 2, N = 2`.

## Source correspondence

- Section 2 (`main.tex`, lines 321–364): Theorem 1
  and Equations (13) and (14).
-/

namespace Papers.arxiv_1010_0337

open TauCeti ContinuousAlternatingMap
open scoped Manifold

/-! ### Private Helpers for Exactness (`L_X θ = 0`) -/

private lemma canonicalMultihamiltonianForm_eq_interior_add {m N : ℕ}
    (X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N)
    (f₀ : Fin (m + 1) → ExtendedMultiphaseCoord (m + 1) N → ℝ)
    (z : ExtendedMultiphaseCoord (m + 1) N) :
    canonicalMultihamiltonianForm X f₀ z =
      interiorProduct X multicanonicalForm z +
        ∑ μ : Fin (m + 1), f₀ μ z • dnxSubForm μ := by
  cases m with
  | zero =>
    ext v
    have hwedge0 : ∀ (i : Fin N) (μ : Fin 1),
        ((dqForm (n := 1) i).wedge (dnxSubForm (m := 0) μ))
          (Matrix.vecCons (X z) v ∘ ⇑(finCongr (Nat.add_comm 1 0))) =
        extQ (X z) i := by
      intro i μ
      rw [Fin.eq_zero μ, wedge_def, pairedWedge_apply_zero_right, ContinuousLinearMap.mul_apply',
        dqForm_apply, dnxSubForm_apply, dnxForm_apply]
      let A : Matrix (Fin 1) (Fin 1) ℝ := fun i j ↦ (Matrix.vecCons (basisX (N := N) 0) 0 i).1 j
      change ((Matrix.vecCons (X z) v ∘ ⇑(finCongr (Nat.add_comm 1 0))) 0).2.1 i * A.det =
        extQ (X z) i
      rw [Matrix.det_fin_one]
      simp [A, basisX_def, extQ_apply]
    rw [canonicalMultihamiltonianForm_def]
    dsimp only
    simp only [ContinuousAlternatingMap.add_apply, add_zero]
    rw [interiorProduct_apply, multicanonicalForm_apply]
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, hwedge0]
    simp_rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    have hdnx0 : dnxSubForm (m := 0) (N := N) 0 v = 1 := by
      rw [dnxSubForm_apply, dnxForm_apply]
      let A : Matrix (Fin 1) (Fin 1) ℝ := fun i j ↦ (Matrix.vecCons (basisX (N := N) 0) v i).1 j
      change A.det = 1
      rw [Matrix.det_fin_one]
      simp [A, basisX_def]
    have hdnx1 : dnxForm (0 + 1) N (Matrix.vecCons (X z) v) = extX (X z) 0 := by
      rw [dnxForm_apply]
      let A : Matrix (Fin 1) (Fin 1) ℝ := fun i j ↦ (Matrix.vecCons (X z) v i).1 j
      change A.det = extX (X z) 0
      rw [Matrix.det_fin_one]
      simp [A, extX_apply]
    rw [hdnx0, hdnx1]
    simp only [extP_apply, extE_apply]
    ring
  | succ k =>
    ext v
    rw [canonicalMultihamiltonianForm_succ_eq,
      ← canonicalMultihamiltonianForm_zero_eq_interiorProduct_multicanonical,
      canonicalMultihamiltonianForm_succ_eq]
    simp only [Pi.zero_apply, add_zero, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [sub_add_eq_add_sub, ← Finset.sum_add_distrib]
    have hsum : (∑ μ : Fin (k + 2),
        (((∑ i : Fin N, extP z (i, μ) * extQ (X z) i) + extE z * extX (X z) μ) *
            dnxSubForm μ v + f₀ μ z * dnxSubForm μ v)) =
        ∑ μ : Fin (k + 2),
          ((∑ i : Fin N, extP z (i, μ) * extQ (X z) i) + extE z * extX (X z) μ + f₀ μ z) *
            dnxSubForm μ v := by
      refine Finset.sum_congr rfl fun μ _ ↦ by ring
    rw [hsum]

private lemma dnxSubForm_basisX_removeNth {m N : ℕ} (μ κ : Fin (m + 1)) :
    dnxSubForm (m := m) (N := N) μ (Fin.removeNth κ (basisX (n := m + 1) (N := N))) =
      if κ = μ then (-1 : ℝ) ^ (μ : ℕ) else 0 := by
  split_ifs with hκμ
  · subst hκμ
    rw [dnxSubForm_apply, dnxForm_apply]
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun r c ↦ (basisX (N := N) r).1 c
    have hperm : (fun r c : Fin (m + 1) ↦
        (Matrix.vecCons (basisX (N := N) κ)
          (Fin.removeNth κ (basisX (n := m + 1) (N := N))) r).1 c) =
        M.submatrix κ.cycleRange.symm id := by
      ext r c
      change (Matrix.vecCons (basisX (N := N) κ)
        (Fin.removeNth κ (basisX (n := m + 1) (N := N))) r).1 c =
        M (κ.cycleRange.symm r) c
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
      · rw [Fin.cycleRange_symm_zero]; simp [M, basisX_def]
      · rw [Fin.cycleRange_symm_succ]; simp [M, Fin.removeNth, basisX_def]
    rw [hperm, Matrix.det_permute, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
    have hid : M = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
      ext r c; simp [M, basisX_def, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [hid, Matrix.det_one, mul_one]
    push_cast
    rfl
  · rw [dnxSubForm_apply, dnxForm_apply]
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun r c ↦
      (Matrix.vecCons (basisX (N := N) μ)
        (Fin.removeNth κ (basisX (n := m + 1) (N := N))) r).1 c
    change B.det = 0
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hκμ)
    refine Matrix.det_zero_of_row_eq (i := 0) (j := j.succ) (Fin.succ_ne_zero _).symm ?_
    ext c
    simp [B, Fin.removeNth, hj]

private lemma dnxSubForm_basisX_succAbove_eval {m N : ℕ} (ν μ : Fin (m + 1)) :
    dnxSubForm (m := m) (N := N) ν (fun j : Fin m ↦ basisX (μ.succAbove j)) =
      if ν = μ then (-1 : ℝ) ^ (μ : ℕ) else 0 := by
  have heq : (fun j : Fin m ↦ basisX (n := m + 1) (N := N) (μ.succAbove j)) =
      Fin.removeNth μ (basisX (n := m + 1) (N := N)) := rfl
  rw [heq, dnxSubForm_basisX_removeNth]
  by_cases h1 : μ = ν
  · subst h1; simp
  · have h2 : ν ≠ μ := fun h ↦ h1 h.symm
    simp [h1, h2]

private lemma dnxSubForm_removeNth_eq_minor {m N : ℕ} (μ r : Fin (m + 1))
    (w : Fin (m + 1) → ExtendedMultiphaseCoord (m + 1) N) :
    dnxSubForm (m := m) (N := N) μ (Fin.removeNth r w) =
      (-1 : ℝ) ^ (μ : ℕ) *
        (Matrix.submatrix (fun a b : Fin (m + 1) ↦ (w a).1 b)
          r.succAbove μ.succAbove).det := by
  rw [dnxSubForm_apply, dnxForm_apply]
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun a b ↦ (Matrix.vecCons (basisX (N := N) μ) (Fin.removeNth r w) a).1 b
  change B.det = _
  rw [Matrix.det_succ_row_zero B, Finset.sum_eq_single μ]
  · have hB0 : B 0 μ = 1 := by simp [B, basisX_def]
    have hAB : Matrix.submatrix (fun a b : Fin (m + 1) ↦ (w a).1 b) r.succAbove μ.succAbove =
        B.submatrix Fin.succ μ.succAbove := by
      ext a b
      change (w (r.succAbove a)).1 (μ.succAbove b) = B a.succ (μ.succAbove b)
      simp [B, Fin.removeNth]
    rw [hB0, mul_one, hAB]
  · intro κ _ hκ
    have hB0 : B 0 κ = 0 := by dsimp only [B]; simp [basisX_def, hκ.symm]
    simp [hB0]
  · intro hmem; exact absurd (Finset.mem_univ μ) hmem

private lemma extDeriv_potentialForm_sum {m N : ℕ}
    {f₀ : Fin (m + 1) → ExtendedMultiphaseCoord (m + 1) N → ℝ}
    {z : ExtendedMultiphaseCoord (m + 1) N}
    (hf₀ : ∀ μ, DifferentiableAt ℝ (f₀ μ) z) :
    extDeriv (fun y : ExtendedMultiphaseCoord (m + 1) N ↦
        ∑ μ : Fin (m + 1), f₀ μ y • dnxSubForm (m := m) (N := N) μ) z =
      ∑ μ : Fin (m + 1), extDeriv (fun y ↦ f₀ μ y • dnxSubForm (m := m) (N := N) μ) z := by
  classical
  induction (Finset.univ : Finset (Fin (m + 1))) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [ContinuousAlternatingMap.extDeriv_const]; rfl
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h1 : (fun y ↦ f₀ a y • dnxSubForm (m := m) (N := N) a +
          ∑ μ ∈ s, f₀ μ y • dnxSubForm (m := m) (N := N) μ) =
        (fun y ↦ f₀ a y • dnxSubForm (m := m) (N := N) a) +
          fun y ↦ ∑ μ ∈ s, f₀ μ y • dnxSubForm (m := m) (N := N) μ := rfl
    rw [h1, extDeriv_add ((hf₀ a).smul_const _)
      (DifferentiableAt.fun_sum fun μ _ ↦ (hf₀ μ).smul_const _), ih]

private lemma extDeriv_smul_dnxSubForm_apply {m N : ℕ}
    {g : ExtendedMultiphaseCoord (m + 1) N → ℝ}
    {z : ExtendedMultiphaseCoord (m + 1) N} (hg : DifferentiableAt ℝ g z)
    (μ : Fin (m + 1)) (w : Fin (m + 1) → ExtendedMultiphaseCoord (m + 1) N) :
    extDeriv (fun y ↦ g y • dnxSubForm (m := m) (N := N) μ) z w =
      ∑ r : Fin (m + 1), (-1 : ℝ) ^ (r : ℕ) *
        fderiv ℝ g z (w r) * dnxSubForm (m := m) (N := N) μ (Fin.removeNth r w) := by
  have hleib := TauCeti.extDeriv_function_smul (c := g)
    (ω := fun _ ↦ dnxSubForm (m := m) (N := N) μ) hg (differentiableAt_const _) (x := z)
  have hc : extDeriv (fun _ : ExtendedMultiphaseCoord (m + 1) N ↦
      dnxSubForm (m := m) (N := N) μ) z = 0 := by
    rw [ContinuousAlternatingMap.extDeriv_const]; rfl
  rw [hc, smul_zero, zero_add] at hleib
  change extDeriv (g • fun _ ↦ dnxSubForm (m := m) (N := N) μ) z w = _
  simp only [hleib, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply, zsmul_eq_mul,
    smul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, mul_assoc]

private lemma potentialForm_extDeriv_basisX {m N : ℕ}
    {f₀ : Fin (m + 1) → ExtendedMultiphaseCoord (m + 1) N → ℝ}
    {z : ExtendedMultiphaseCoord (m + 1) N}
    (hf₀ : ∀ μ, DifferentiableAt ℝ (f₀ μ) z) :
    extDeriv (fun y : ExtendedMultiphaseCoord (m + 1) N ↦
        ∑ μ : Fin (m + 1), f₀ μ y • dnxSubForm (m := m) (N := N) μ) z (basisX (N := N)) =
      ∑ μ : Fin (m + 1), fderiv ℝ (f₀ μ) z (basisX μ) := by
  rw [extDeriv_potentialForm_sum hf₀, ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [extDeriv_smul_dnxSubForm_apply (hf₀ μ) μ]
  simp_rw [dnxSubForm_basisX_removeNth]
  rw [Finset.sum_eq_single μ (fun κ _ hκ ↦ by simp [hκ])
    (fun h ↦ absurd (Finset.mem_univ μ) h)]
  simp only [↓reduceIte]
  have hsq : (-1 : ℝ) ^ (μ : ℕ) * (-1 : ℝ) ^ (μ : ℕ) = 1 := by
    rw [← sq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  calc
    (-1 : ℝ) ^ (μ : ℕ) * fderiv ℝ (f₀ μ) z (basisX μ) * (-1 : ℝ) ^ (μ : ℕ) =
        ((-1 : ℝ) ^ (μ : ℕ) * (-1 : ℝ) ^ (μ : ℕ)) * fderiv ℝ (f₀ μ) z (basisX μ) := by ring
    _ = fderiv ℝ (f₀ μ) z (basisX μ) := by rw [hsq, one_mul]

private lemma potentialForm_extDeriv_basisQ {m N : ℕ}
    {f₀ : Fin (m + 1) → ExtendedMultiphaseCoord (m + 1) N → ℝ}
    {z : ExtendedMultiphaseCoord (m + 1) N}
    (hf₀ : ∀ μ, DifferentiableAt ℝ (f₀ μ) z) (i : Fin N) (μ : Fin (m + 1)) :
    extDeriv (fun y : ExtendedMultiphaseCoord (m + 1) N ↦
        ∑ ν : Fin (m + 1), f₀ ν y • dnxSubForm (m := m) (N := N) ν) z
      (Matrix.vecCons (basisQ (n := m + 1) i)
        (fun j : Fin m ↦ basisX (n := m + 1) (N := N) (μ.succAbove j))) =
      (-1 : ℝ) ^ (μ : ℕ) * fderiv ℝ (f₀ μ) z (basisQ i) := by
  rw [extDeriv_potentialForm_sum hf₀, ContinuousAlternatingMap.sum_apply]
  have hterm : ∀ ν : Fin (m + 1),
      extDeriv (fun y ↦ f₀ ν y • dnxSubForm (m := m) (N := N) ν) z
        (Matrix.vecCons (basisQ (n := m + 1) i)
          (fun j : Fin m ↦ basisX (n := m + 1) (N := N) (μ.succAbove j))) =
      if ν = μ then (-1 : ℝ) ^ (μ : ℕ) * fderiv ℝ (f₀ μ) z (basisQ i) else 0 := by
    intro ν
    rw [extDeriv_smul_dnxSubForm_apply (hf₀ ν) ν, Fin.sum_univ_succ]
    have hrest : (∑ s : Fin m, (-1 : ℝ) ^ (s.succ : ℕ) *
        fderiv ℝ (f₀ ν) z
          (Matrix.vecCons (basisQ (n := m + 1) i)
            (fun j : Fin m ↦ basisX (n := m + 1) (N := N) (μ.succAbove j)) s.succ) *
        dnxSubForm (m := m) (N := N) ν
          (Fin.removeNth s.succ
            (Matrix.vecCons (basisQ (n := m + 1) i)
              (fun j : Fin m ↦ basisX (n := m + 1) (N := N) (μ.succAbove j))))) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have h0 : dnxSubForm (m := m) (N := N) ν
          (Fin.removeNth s.succ
            (Matrix.vecCons (basisQ (n := m + 1) i)
              (fun j : Fin m ↦ basisX (n := m + 1) (N := N) (μ.succAbove j)))) = 0 := by
        rw [dnxSubForm_apply, dnxForm_apply]
        let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun r c ↦
          (Matrix.vecCons (basisX (N := N) ν)
            (Fin.removeNth s.succ
              (Matrix.vecCons (basisQ (n := m + 1) i)
                (fun j : Fin m ↦ basisX (n := m + 1) (N := N) (μ.succAbove j)))) r).1 c
        change B.det = 0
        let z0 : Fin m := ⟨0, s.pos⟩
        refine Matrix.det_eq_zero_of_row_eq_zero (i := z0.succ) fun c ↦ ?_
        have hzero : s.succ.succAbove z0 = 0 :=
          Fin.succAbove_of_castSucc_lt s.succ z0 (Nat.zero_lt_succ s.1)
        dsimp only [B]
        rw [Matrix.cons_val_succ, Fin.removeNth, hzero, Matrix.cons_val_zero]
        simp [basisQ_def]
      rw [h0, mul_zero]
    rw [hrest, add_zero]
    have hrem0 : Fin.removeNth (0 : Fin (m + 1))
        (Matrix.vecCons (basisQ (n := m + 1) i)
          (fun j : Fin m ↦ basisX (n := m + 1) (N := N) (μ.succAbove j))) =
        fun j : Fin m ↦ basisX (n := m + 1) (N := N) (μ.succAbove j) := by
      funext j; simp [Fin.removeNth]
    rw [hrem0, dnxSubForm_basisX_succAbove_eval]
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.cons_val_zero]
    split_ifs with hνμ
    · subst hνμ; ring
    · simp
  simp_rw [hterm]
  simp

private lemma potentialForm_extDeriv_eq_zero_of_conds {m N : ℕ}
    {f₀ : Fin (m + 1) → ExtendedMultiphaseCoord (m + 1) N → ℝ}
    {z : ExtendedMultiphaseCoord (m + 1) N}
    (hf₀ : ∀ μ, DifferentiableAt ℝ (f₀ μ) z)
    (hf₀q : ∀ i μ, fderiv ℝ (f₀ μ) z (basisQ i) = 0)
    (hf₀p : ∀ μ i κ, fderiv ℝ (f₀ μ) z (basisP i κ) = 0)
    (hf₀e : ∀ μ, fderiv ℝ (f₀ μ) z (basisE (m + 1) N) = 0)
    (hf₀x : ∑ μ : Fin (m + 1), fderiv ℝ (f₀ μ) z (basisX μ) = 0) :
    extDeriv (fun y : ExtendedMultiphaseCoord (m + 1) N ↦
        ∑ μ : Fin (m + 1), f₀ μ y • dnxSubForm (m := m) (N := N) μ) z = 0 := by
  ext w
  rw [extDeriv_potentialForm_sum hf₀, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun r c ↦ (w r).1 c
  have hterm : ∀ μ : Fin (m + 1),
      extDeriv (fun y ↦ f₀ μ y • dnxSubForm (m := m) (N := N) μ) z w =
        fderiv ℝ (f₀ μ) z (basisX μ) * dnxForm (m + 1) N w := by
    intro μ
    rw [extDeriv_smul_dnxSubForm_apply (hf₀ μ) μ]
    have hfd : ∀ r : Fin (m + 1), fderiv ℝ (f₀ μ) z (w r) =
        ∑ κ : Fin (m + 1), extX (w r) κ * fderiv ℝ (f₀ μ) z (basisX κ) := by
      intro r
      rw [fderiv_ext_eq_sum]
      simp_rw [hf₀q _ μ, hf₀p μ, hf₀e μ, mul_zero, Finset.sum_const_zero, add_zero]
    simp_rw [hfd, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_eq_single μ]
    · rw [dnxForm_apply]
      change _ = fderiv ℝ (f₀ μ) z (basisX μ) * A.det
      rw [Matrix.det_succ_column A μ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hAsub : (A.submatrix r.succAbove μ.succAbove).det =
          (Matrix.submatrix (fun a b : Fin (m + 1) ↦ (w a).1 b)
            r.succAbove μ.succAbove).det := rfl
      have hAr : A r μ = extX (w r) μ := (extX_apply (w r)).symm ▸ rfl
      rw [dnxSubForm_removeNth_eq_minor, hAsub, hAr, pow_add]
      ring
    · intro κ _ hκμ
      let C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        fun r c ↦ if c = μ then extX (w r) κ else (w r).1 c
      have hC0 : C.det = 0 := by
        refine Matrix.det_zero_of_column_eq (i := μ) (j := κ) hκμ.symm fun r ↦ ?_
        simp [C, extX_apply]
      have hC_lap : C.det = ∑ r : Fin (m + 1),
          (-1 : ℝ) ^ (r : ℕ) * extX (w r) κ *
            dnxSubForm (m := m) (N := N) μ (Fin.removeNth r w) := by
        rw [Matrix.det_succ_column C μ]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hCr : C r μ = extX (w r) κ := by simp [C]
        have hCA : (C.submatrix r.succAbove μ.succAbove).det =
            (Matrix.submatrix (fun a b : Fin (m + 1) ↦ (w a).1 b)
              r.succAbove μ.succAbove).det := by
          congr 1; ext a b
          have hne : μ.succAbove b ≠ μ := Fin.succAbove_ne μ b
          change C (r.succAbove a) (μ.succAbove b) = (w (r.succAbove a)).1 (μ.succAbove b)
          simp [C, hne]
        rw [dnxSubForm_removeNth_eq_minor, hCr, hCA, pow_add]
        ring
      have hsum : (∑ r : Fin (m + 1),
          (-1 : ℝ) ^ (r : ℕ) * (extX (w r) κ * fderiv ℝ (f₀ μ) z (basisX κ)) *
            dnxSubForm (m := m) (N := N) μ (Fin.removeNth r w)) =
          (∑ r : Fin (m + 1),
            (-1 : ℝ) ^ (r : ℕ) * extX (w r) κ *
              dnxSubForm (m := m) (N := N) μ (Fin.removeNth r w)) *
            fderiv ℝ (f₀ μ) z (basisX κ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hsum, ← hC_lap, hC0, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ μ) hmem
  simp_rw [hterm, ← Finset.sum_mul, hf₀x, zero_mul]

public section

/-! ### Main Classification Theorem 1 -/

/-- Theorem 1 on a ball: when `2 ≤ n = k + 2` and `0 < N`, a smooth vector field
`X` on `Metric.ball z₀ r` is locally multihamiltonian (`d(i_X ω) = 0`) iff it satisfies the
repaired component equations (Equations (13) and (14)). -/
theorem locallyMultihamiltonianOn_ball_iff_components {k N : ℕ} (hN : 0 < N)
    {z₀ : ExtendedMultiphaseCoord (k + 2) N} {r : ℝ}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X (Metric.ball z₀ r)) :
    IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm (k + 1) N)
      (Metric.ball z₀ r) X ↔
      IsMultihamiltonianComponentsOn (Metric.ball z₀ r) X :=
  ⟨exists_components_of_locallyMultihamiltonianOn_ball hN hX, fun hcomp ↦
    (hcomp.isGloballyMultihamiltonianOn Metric.isOpen_ball hX).isLocallyMultihamiltonianOn
      Metric.isOpen_ball⟩

/-- Theorem 1 on an arbitrary open set `U`: when `2 ≤ n = k + 2` and `0 < N`,
`X` is locally multihamiltonian on `U` iff every point of `U` admits an open neighborhood
`V ⊆ U` on which the repaired component equations hold. -/
theorem locallyMultihamiltonianOn_iff_locally_components {k N : ℕ} (hN : 0 < N)
    {U : Set (ExtendedMultiphaseCoord (k + 2) N)}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U) :
    IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm (k + 1) N) U X ↔
      ∀ z ∈ U, ∃ V, z ∈ V ∧ IsOpen V ∧ V ⊆ U ∧ IsMultihamiltonianComponentsOn V X := by
  constructor
  · intro hloc z hz
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz
    have hX_ball : ContDiffOn ℝ (⊤ : ℕ∞) X (Metric.ball z r) := hX.mono hball
    have hloc_ball : IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm (k + 1) N)
        (Metric.ball z r) X := by
      rw [isLocallyMultihamiltonianOn_iff] at hloc ⊢
      exact fun y hy ↦ hloc y (hball hy)
    exact ⟨Metric.ball z r, Metric.mem_ball_self hr, Metric.isOpen_ball, hball,
      exists_components_of_locallyMultihamiltonianOn_ball hN hX_ball hloc_ball⟩
  · intro hcov
    rw [isLocallyMultihamiltonianOn_iff]
    intro z hz
    obtain ⟨V, hzV, hVo, hVU, hcomp⟩ := hcov z hz
    have hlocV :=
      (hcomp.isGloballyMultihamiltonianOn hVo (hX.mono hVU)).isLocallyMultihamiltonianOn hVo
    rw [isLocallyMultihamiltonianOn_iff] at hlocV
    exact hlocV z hzV

/-! ### Exact Multisymplectic Hamiltonian Vector Fields (`L_X θ = 0 ↔ f₀ = 0`) -/

private lemma multicanonicalForm_contDiff (m N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (multicanonicalForm (m := m) (N := N)) := by
  have heq : (multicanonicalForm (m := m) (N := N) :
      ExtendedMultiphaseCoord (m + 1) N →
        ExtendedMultiphaseCoord (m + 1) N [⋀^Fin (m + 1)]→L[ℝ] ℝ) =
      fun y ↦
        (∑ i : Fin N, ∑ μ : Fin (m + 1), extP y (i, μ) •
          reindexFin (Nat.add_comm 1 m) (wedge (dqForm i) (dnxSubForm μ))) +
        extE y • dnxForm (m + 1) N := by
    funext y; exact multicanonicalForm_def y
  rw [heq]
  exact (ContDiff.sum fun i _ ↦ ContDiff.sum fun μ _ ↦
    (extP_coord_contDiff (m + 1) N i μ).smul contDiff_const).add
    ((extE_coord_contDiff (m + 1) N).smul contDiff_const)

/-- Given potentials `f₀^μ` satisfying `IsMultihamiltonianComponentsWithOn U X f₀`, `X` is exact
multihamiltonian (`L_X θ = 0`) iff the `(m)`-form `f₀^μ d^n x_μ` is closed on `U`, i.e.,
`∂f₀^μ/∂q^i = 0` and `∑_μ ∂f₀^μ/∂x^μ = 0` (`main.tex:362–364`). -/
theorem exactMultihamiltonianOn_of_components_iff {m N : ℕ}
    {U : Set (ExtendedMultiphaseCoord (m + 1) N)}
    {X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N}
    {f₀ : Fin (m + 1) → ExtendedMultiphaseCoord (m + 1) N → ℝ}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hcomp : IsMultihamiltonianComponentsWithOn U X f₀) :
    IsExactMultihamiltonianOn multicanonicalForm U X ↔
      (∀ z ∈ U, ∀ (i : Fin N) (μ : Fin (m + 1)), fderiv ℝ (f₀ μ) z (basisQ i) = 0) ∧
      (∀ z ∈ U, ∑ μ : Fin (m + 1), fderiv ℝ (f₀ μ) z (basisX μ) = 0) := by
  have hcomp' := (isMultihamiltonianComponentsWithOn_iff U X f₀).mp hcomp
  have hθ_smooth := multicanonicalForm_contDiff m N
  have hlink : ∀ z ∈ U, TauCeti.lieDerivForm X multicanonicalForm z =
      -extDeriv (fun y ↦ ∑ μ : Fin (m + 1), f₀ μ y • dnxSubForm μ) z := by
    intro z hz
    have hXz : DifferentiableAt ℝ X z :=
      (hX.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hf₀z : ∀ μ, DifferentiableAt ℝ (f₀ μ) z := fun μ ↦
      ((hcomp'.1 μ).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    rw [TauCeti.lieDerivForm_eq_curryLeft_extDeriv_add
        (hθ_smooth.differentiable (by simp) z) hXz,
      extDeriv_multicanonicalForm z]
    have hneg_cur : (-multisymplecticForm m N).curryLeft (X z) =
        -interiorProduct X (fun _ ↦ multisymplecticForm m N) z := by
      ext v; simp [interiorProduct_apply]
    have hcan : canonicalMultihamiltonianForm X f₀ =
        interiorProduct X multicanonicalForm +
          fun y ↦ ∑ μ : Fin (m + 1), f₀ μ y • dnxSubForm μ := by
      ext y v; exact canonicalMultihamiltonianForm_eq_interior_add X f₀ y ▸ rfl
    have hdiff_int : DifferentiableAt ℝ (interiorProduct X multicanonicalForm) z := by
      have hcan_diff : DifferentiableAt ℝ (canonicalMultihamiltonianForm X f₀) z := by
        have h1 : DifferentiableAt ℝ (fun y ↦ ∑ μ : Fin (m + 1),
            ((∑ i : Fin N, extP y (i, μ) * extQ (X y) i) + extE y * extX (X y) μ + f₀ μ y) •
              dnxSubForm (m := m) (N := N) μ) z :=
          DifferentiableAt.fun_sum fun μ _ ↦
            (((DifferentiableAt.fun_sum fun i _ ↦
              ((extP_coord_contDiff (m + 1) N i μ).contDiffAt.differentiableAt (by simp)).mul
                (extQ_differentiableAt hXz i)).add
              (((extE_coord_contDiff (m + 1) N).contDiffAt.differentiableAt (by simp)).mul
                (extX_differentiableAt hXz μ))).add (hf₀z μ)).smul_const _
        have hform : canonicalMultihamiltonianForm X f₀ =
            (fun y ↦ ∑ μ : Fin (m + 1),
              ((∑ i : Fin N, extP y (i, μ) * extQ (X y) i) + extE y * extX (X y) μ + f₀ μ y) •
                dnxSubForm (m := m) (N := N) μ) +
            fun y ↦ match m with
              | 0 => 0
              | k + 1 =>
                (1 / 2 : ℝ) •
                  ∑ i : Fin N, ∑ μ : Fin (k + 2), ∑ ν : Fin (k + 2),
                    (extP y (i, ν) * extX (X y) μ - extP y (i, μ) * extX (X y) ν) •
                      reindexFin (Nat.add_comm 1 k)
                        (wedge (dqForm i) (dnxSubSubForm (m := k) (N := N) μ ν)) := by
          ext y w; rw [Pi.add_apply, ContinuousAlternatingMap.add_apply,
            canonicalMultihamiltonianForm_def]
          cases m <;> rfl
        rw [hform]
        refine h1.add ?_
        cases m with
        | zero => exact differentiableAt_const _
        | succ k =>
          refine (DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun μ _ ↦
            DifferentiableAt.fun_sum fun ν _ ↦
              ((((extP_coord_contDiff (k + 2) N i ν).contDiffAt.differentiableAt (by simp)).mul
                  (extX_differentiableAt hXz μ)).sub
                (((extP_coord_contDiff (k + 2) N i μ).contDiffAt.differentiableAt (by simp)).mul
                  (extX_differentiableAt hXz ν))).smul_const _).const_smul (1 / 2 : ℝ)
      have hpot_diff : DifferentiableAt ℝ
          (fun y ↦ ∑ μ : Fin (m + 1), f₀ μ y • dnxSubForm (m := m) (N := N) μ) z :=
        DifferentiableAt.fun_sum fun μ _ ↦ (hf₀z μ).smul_const _
      have heq : interiorProduct X multicanonicalForm =
          canonicalMultihamiltonianForm X f₀ -
            fun y ↦ ∑ μ : Fin (m + 1), f₀ μ y • dnxSubForm (m := m) (N := N) μ := by
        rw [hcan]; ext y v; simp
      rw [heq]; exact hcan_diff.sub hpot_diff
    have hdiff_pot : DifferentiableAt ℝ
        (fun y ↦ ∑ μ : Fin (m + 1), f₀ μ y • dnxSubForm (m := m) (N := N) μ) z :=
      DifferentiableAt.fun_sum fun μ _ ↦ (hf₀z μ).smul_const _
    have hint_eq : (fun y : ExtendedMultiphaseCoord (m + 1) N ↦
        (multicanonicalForm y).curryLeft (X y)) = interiorProduct X multicanonicalForm := by
      funext y; exact (interiorProduct_def X multicanonicalForm y).symm
    rw [hneg_cur, interiorProduct_eq_extDeriv_canonicalMultihamiltonianForm hU hX hcomp hz,
      hcan, extDeriv_add hdiff_int hdiff_pot, hint_eq]
    module
  rw [isExactMultihamiltonianOn_iff]
  constructor
  · intro hex
    refine ⟨fun z hz i μ ↦ ?_, fun z hz ↦ ?_⟩
    · have hf₀z : ∀ ν, DifferentiableAt ℝ (f₀ ν) z := fun ν ↦
        ((hcomp'.1 ν).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
      have h0 : extDeriv (fun y ↦ ∑ ν : Fin (m + 1), f₀ ν y • dnxSubForm ν) z = 0 :=
        neg_eq_zero.mp ((hlink z hz).symm.trans (hex z hz))
      have hev := DFunLike.congr_fun h0
        (Matrix.vecCons (basisQ (n := m + 1) i)
          (fun j : Fin m ↦ basisX (n := m + 1) (N := N) (μ.succAbove j)))
      rw [potentialForm_extDeriv_basisQ hf₀z i μ, ContinuousAlternatingMap.coe_zero,
        Pi.zero_apply, mul_eq_zero] at hev
      exact hev.resolve_left (pow_ne_zero _ (by norm_num))
    · have hf₀z : ∀ ν, DifferentiableAt ℝ (f₀ ν) z := fun ν ↦
        ((hcomp'.1 ν).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
      have h0 : extDeriv (fun y ↦ ∑ ν : Fin (m + 1), f₀ ν y • dnxSubForm ν) z = 0 :=
        neg_eq_zero.mp ((hlink z hz).symm.trans (hex z hz))
      have hev := DFunLike.congr_fun h0 (basisX (N := N))
      rwa [potentialForm_extDeriv_basisX hf₀z, ContinuousAlternatingMap.coe_zero,
        Pi.zero_apply] at hev
  · rintro ⟨hq0, hx0⟩ z hz
    have hf₀z : ∀ ν, DifferentiableAt ℝ (f₀ ν) z := fun ν ↦
      ((hcomp'.1 ν).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    obtain ⟨_, _, _, _, hf₀p, hf₀e, _, _, _⟩ := hcomp'.2 z hz
    rw [hlink z hz,
      potentialForm_extDeriv_eq_zero_of_conds hf₀z (hq0 z hz) hf₀p hf₀e (hx0 z hz),
      neg_zero]

/-- Theorem 1 exactness characterization on a ball: when `2 ≤ n = k + 2` and `0 < N`, a smooth
vector field `X` on `Metric.ball z₀ r` is exact multihamiltonian (`L_X θ = 0`) iff it satisfies
the component equations with vanishing potentials `f₀ = 0` (`main.tex:362–364`). -/
theorem exactMultihamiltonianOn_ball_iff_components {k N : ℕ} (hN : 0 < N)
    {z₀ : ExtendedMultiphaseCoord (k + 2) N} {r : ℝ}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    (hX : ContDiffOn ℝ (⊤ : ℕ∞) X (Metric.ball z₀ r)) :
    IsExactMultihamiltonianOn multicanonicalForm (Metric.ball z₀ r) X ↔
      IsMultihamiltonianComponentsWithOn (Metric.ball z₀ r) X 0 := by
  constructor
  · intro hex
    have hglob : IsGloballyMultihamiltonianOn (fun _ ↦ multisymplecticForm (k + 1) N)
        (Metric.ball z₀ r) X :=
      hex.isGloballyMultihamiltonianOn Metric.isOpen_ball
        (multicanonicalForm_contDiff (k + 1) N).contDiffOn hX
        (fun z _ ↦ by rw [extDeriv_multicanonicalForm z, neg_neg])
    have hloc : IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm (k + 1) N)
        (Metric.ball z₀ r) X :=
      hglob.isLocallyMultihamiltonianOn Metric.isOpen_ball
    obtain ⟨f₀, hf₀⟩ := (isMultihamiltonianComponentsOn_iff _ _).mp
      (exists_components_of_locallyMultihamiltonianOn_ball hN hX hloc)
    have ⟨hq0, hx0⟩ := (exactMultihamiltonianOn_of_components_iff Metric.isOpen_ball hX hf₀).mp hex
    have hf₀' := (isMultihamiltonianComponentsWithOn_iff _ _ _).mp hf₀
    rw [isMultihamiltonianComponentsWithOn_iff]
    refine ⟨fun _ ↦ contDiff_const.contDiffOn, fun z hz ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, _, h6, h7, h8, h9⟩ := hf₀'.2 z hz
    refine ⟨h1, h2, h3, h4, fun _ _ _ ↦ by simp, fun _ ↦ by simp, h7, fun i μ ↦ ?_, ?_⟩
    · rw [h8 i μ, hq0 z hz i μ]; simp
    · rw [h9, hx0 z hz]; simp
  · intro hcomp0
    exact (exactMultihamiltonianOn_of_components_iff Metric.isOpen_ball hX hcomp0).mpr
      ⟨fun _ _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-! ### Sign Counterexample, `n = 1` Boundary Counterexample, and Non-Vacuous Witness -/

/-- Literal `+`-sign counterexample (Equations (13) and (14), `main.tex:344, 351`): with
`n = 2, N = 1` (`k = 0, N = 1`) and `f₀^0(x, q) = (q^0)^2 / 2`, `f₀^1(x, q) = x^1`, defining
`X_lit` using the literal `+ ∂f₀^μ/∂q^i` and `+ ∂f₀^μ/∂x^μ` signs printed in Equations (13)–(14)
fails `i_X ω = d(canonicalMultihamiltonianForm X f₀)`, whereas the repaired `-`
signs satisfy `IsMultihamiltonianComponentsWithOn` and `i_X ω = df`. -/
theorem multisymplectic_literal_plus_counterexample :
    ∃ (X_lit X_rep : ExtendedMultiphaseCoord 2 1 → ExtendedMultiphaseCoord 2 1)
      (f₀ : Fin 2 → ExtendedMultiphaseCoord 2 1 → ℝ) (z : ExtendedMultiphaseCoord 2 1),
      (∀ y : ExtendedMultiphaseCoord 2 1,
        extX (X_lit y) = 0 ∧ extQ (X_lit y) = 0 ∧
        (∀ (i : Fin 1) (μ : Fin 2),
          extP (X_lit y) (i, μ) = fderiv ℝ (f₀ μ) y (basisQ i)) ∧
        extE (X_lit y) = ∑ μ : Fin 2, fderiv ℝ (f₀ μ) y (basisX μ)) ∧
      interiorProduct X_lit (fun _ ↦ multisymplecticForm 1 1) z ≠
        extDeriv (canonicalMultihamiltonianForm X_lit f₀) z ∧
      IsMultihamiltonianComponentsWithOn Set.univ X_rep f₀ ∧
      ∀ y : ExtendedMultiphaseCoord 2 1,
        interiorProduct X_rep (fun _ ↦ multisymplecticForm 1 1) y =
          extDeriv (canonicalMultihamiltonianForm X_rep f₀) y := by
  let f₀ : Fin 2 → ExtendedMultiphaseCoord 2 1 → ℝ := fun μ y ↦
    if μ = 0 then (extQ y 0) ^ 2 / 2 else extX y 1
  let X_lit : ExtendedMultiphaseCoord 2 1 → ExtendedMultiphaseCoord 2 1 := fun y ↦
    (0, 0, fun (_, μ) ↦ if μ = 0 then extQ y 0 else 0, 1)
  let X_rep : ExtendedMultiphaseCoord 2 1 → ExtendedMultiphaseCoord 2 1 := fun y ↦
    (0, 0, fun (_, μ) ↦ if μ = 0 then -extQ y 0 else 0, -1)
  let z : ExtendedMultiphaseCoord 2 1 := (0, fun _ ↦ 1, 0, 0)
  let x1CLM : ExtendedMultiphaseCoord 2 1 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) _)
  let q0CLM : ExtendedMultiphaseCoord 2 1 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) _).comp
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _))
  have hx1 : (fun y : ExtendedMultiphaseCoord 2 1 ↦ extX y 1) = x1CLM := by
    ext y; simp [x1CLM, extX_apply]
  have hq0 : (fun y : ExtendedMultiphaseCoord 2 1 ↦ extQ y 0) = q0CLM := by
    ext y; simp [q0CLM, extQ_apply]
  have hf₀_0_eq : f₀ 0 = (1 / 2 : ℝ) • (⇑q0CLM * ⇑q0CLM) := by
    ext y; simp [f₀, q0CLM, extQ_apply, pow_two]; ring
  have hf₀_1_eq : f₀ 1 = x1CLM := by
    ext y; simp [f₀, x1CLM, extX_apply]
  have hf₀_smooth : ∀ μ : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (f₀ μ) := by
    intro μ; fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [hf₀_0_eq]; exact ((q0CLM.contDiff.mul q0CLM.contDiff).const_smul (1 / 2 : ℝ))
    · rw [hf₀_1_eq]; exact x1CLM.contDiff
  have hf₀_deriv : ∀ (μ : Fin 2) (y v : ExtendedMultiphaseCoord 2 1),
      fderiv ℝ (f₀ μ) y v = if μ = 0 then extQ y 0 * extQ v 0 else extX v 1 := by
    intro μ y v; fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [hf₀_0_eq, fderiv_const_smul (q0CLM.differentiableAt.mul q0CLM.differentiableAt),
        fderiv_mul q0CLM.differentiableAt q0CLM.differentiableAt]
      simp [q0CLM, extQ_apply]; ring
    · rw [hf₀_1_eq, x1CLM.fderiv]; simp [x1CLM, extX_apply]
  have hXrep_smooth : ContDiffOn ℝ (⊤ : ℕ∞) X_rep Set.univ := by
    refine ContDiff.contDiffOn (contDiff_const.prodMk (contDiff_const.prodMk
      ((contDiff_pi.mpr fun p ↦ ?_).prodMk contDiff_const)))
    by_cases hp : p.2 = 0
    · have heq : (fun y : ExtendedMultiphaseCoord 2 1 ↦
          if p.2 = 0 then -extQ y 0 else 0) = fun y ↦ -q0CLM y := by
        ext y; simp [hp, q0CLM, extQ_apply]
      rw [heq]; exact q0CLM.contDiff.neg
    · have heq : (fun y : ExtendedMultiphaseCoord 2 1 ↦
          if p.2 = 0 then -extQ y 0 else 0) = 0 := by
        ext y; simp [hp]
      rw [heq]; exact contDiff_const
  have hXrep_comp : IsMultihamiltonianComponentsWithOn Set.univ X_rep f₀ := by
    rw [isMultihamiltonianComponentsWithOn_iff]
    refine ⟨fun μ ↦ (hf₀_smooth μ).contDiffOn, fun y _ ↦ ?_⟩
    refine ⟨fun _ _ _ ↦ by simp [X_rep], fun _ ↦ by simp [X_rep],
      fun _ _ _ ↦ by simp [X_rep], fun _ ↦ by simp [X_rep],
      fun μ i κ ↦ by rw [hf₀_deriv]; simp [basisP_def],
      fun μ ↦ by rw [hf₀_deriv]; simp [basisE_def],
      fun _ _ _ ↦ by simp [X_rep],
      fun i μ ↦ ?_, ?_⟩
    · rw [Fin.eq_zero i, hf₀_deriv]
      fin_cases μ <;> simp [X_rep, basisQ_def, extP_apply, extQ_apply]
    · rw [Fin.sum_univ_two]
      have h0 : fderiv ℝ (f₀ 0) y (basisX 0) = 0 := by
        simpa [basisX_def, extQ_apply] using hf₀_deriv 0 y (basisX 0)
      have h1 : fderiv ℝ (f₀ 1) y (basisX 1) = 1 := by
        simpa [basisX_def, extX_apply] using hf₀_deriv 1 y (basisX 1)
      simp only [basisX_def] at h0 h1
      simp [X_rep, h0, h1, extE_apply]
  refine ⟨X_lit, X_rep, f₀, z, fun y ↦ ?_, ?_, hXrep_comp,
    fun y ↦ interiorProduct_eq_extDeriv_canonicalMultihamiltonianForm isOpen_univ
      hXrep_smooth hXrep_comp (Set.mem_univ y)⟩
  · refine ⟨extX_apply _, extQ_apply _, fun i μ ↦ ?_, ?_⟩
    · rw [Fin.eq_zero i, hf₀_deriv]
      fin_cases μ <;> simp [X_lit, basisQ_def, extP_apply, extQ_apply]
    · rw [Fin.sum_univ_two]
      have h0 : fderiv ℝ (f₀ 0) y (basisX 0) = 0 := by
        simpa [basisX_def, extQ_apply] using hf₀_deriv 0 y (basisX 0)
      have h1 : fderiv ℝ (f₀ 1) y (basisX 1) = 1 := by
        simpa [basisX_def, extX_apply] using hf₀_deriv 1 y (basisX 1)
      simp only [basisX_def] at h0 h1
      simp [X_lit, h0, h1, extE_apply]
  · intro heq
    have h0 := DFunLike.congr_fun heq (basisX (n := 2) (N := 1))
    have hcan_eq : canonicalMultihamiltonianForm X_lit f₀ =
        fun y ↦ ∑ μ : Fin 2, f₀ μ y • dnxSubForm (m := 1) (N := 1) μ := by
      ext y w
      rw [canonicalMultihamiltonianForm_def]
      simp [X_lit, extQ_apply, extX_apply]
    have hwedge0 : ∀ (i : Fin 1) (μ : Fin 2),
        reindexFin (Nat.add_comm 1 1) (wedge (dqForm (n := 2) i) (dnxSubForm (m := 1) μ))
          (basisX (n := 2) (N := 1)) = 0 := by
      intro i μ
      rw [reindexFin_apply, wedge_def, pairedWedge_apply]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ ↦ ?_)
      have hdq : dqForm (n := 2) (N := 1) i
          (fun j ↦ (basisX ∘ ⇑(finCongr (Nat.add_comm 1 1))) (σ (Fin.castAdd 1 j))) = 0 := by
        simp [dqForm_apply, basisX_def]
      simp only [ContinuousLinearMap.mul_apply']
      change Equiv.Perm.sign σ • ((dqForm (n := 2) (N := 1) i
          (fun j ↦ (basisX ∘ ⇑(finCongr (Nat.add_comm 1 1))) (σ (Fin.castAdd 1 j)))) * _) = 0
      rw [hdq, zero_mul, smul_zero]
    have hdnx1 : dnxForm 2 1 (basisX (n := 2) (N := 1)) = 1 := by
      rw [dnxForm_apply]
      have hid : (fun i j : Fin 2 ↦ (basisX (n := 2) (N := 1) i).1 j) =
          (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j; simp [basisX_def, Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [hid, Matrix.det_one]
    rw [hcan_eq,
      potentialForm_extDeriv_basisX (fun μ ↦ (hf₀_smooth μ).differentiable (by simp) z),
      interiorProduct_multisymplecticForm] at h0
    simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      hwedge0, mul_zero, Finset.sum_const_zero, sub_zero, hdnx1, mul_one] at h0
    have hd0 : fderiv ℝ (f₀ 0) z (basisX (n := 0 + 2) (N := 1) 0) = 0 := by
      simpa [basisX_def, extQ_apply] using hf₀_deriv 0 z (basisX 0)
    have hd1 : fderiv ℝ (f₀ 1) z (basisX (n := 0 + 2) (N := 1) 1) = 1 := by
      simpa [basisX_def, extX_apply] using hf₀_deriv 1 z (basisX 1)
    simp only [basisX_def] at hd0 hd1
    have h0' : (-1 : ℝ) =
        fderiv ℝ (f₀ 0) z (Pi.single 0 1, 0, 0, 0) +
          fderiv ℝ (f₀ 1) z (Pi.single 1 1, 0, 0, 0) := by
      simpa [X_lit, extX_apply, extQ_apply, extE_apply] using h0
    rw [hd0, hd1] at h0'
    norm_num at h0'

/-- Sharpness of `2 ≤ n` (Theorem 1, `main.tex:321–364`): at `n = 1, N = 1` (`m = 0, N = 1`),
`ExtendedMultiphaseCoord 1 1` is a valid multisymplectic bundle (`IsMultisymplecticBundleForm`),
and `X = p_0^0 ∂/∂q^0 - q^0 ∂/∂p_0^0` is globally and locally multihamiltonian (with
`f^0 = ((p_0^0)^2 + (q^0)^2) / 2`), yet violates condition (1) (`∂X^0/∂p_0^0 = 1 ≠ 0`). -/
theorem multisymplectic_n_one_counterexample :
    IsMultisymplecticBundleForm 𝓘(ℝ, Fin 1 → ℝ)
      (fun z : ExtendedMultiphaseCoord 1 1 ↦ z.1) 0 1 (multisymplecticSmoothForm 0 1) ∧
    (let X : ExtendedMultiphaseCoord 1 1 → ExtendedMultiphaseCoord 1 1 := fun z ↦
      (0, fun _ ↦ extP z (0, 0), fun _ ↦ -extQ z 0, 0);
    IsGloballyMultihamiltonianOn (fun _ ↦ multisymplecticForm 0 1) Set.univ X ∧
    IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm 0 1) Set.univ X ∧
    ¬ IsMultihamiltonianComponentsOn Set.univ X) := by
  refine ⟨isMultisymplecticBundleForm_multisymplecticForm 0 1, ?_⟩
  dsimp only
  let q0CLM : ExtendedMultiphaseCoord 1 1 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) _).comp
        (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) _))
  let p00CLM : ExtendedMultiphaseCoord 1 1 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 × Fin 1 ↦ ℝ) (0, 0)).comp
      ((ContinuousLinearMap.fst ℝ (Fin 1 × Fin 1 → ℝ) ℝ).comp
        ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) _).comp
          (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) _)))
  let X : ExtendedMultiphaseCoord 1 1 → ExtendedMultiphaseCoord 1 1 := fun z ↦
    (0, fun _ ↦ extP z (0, 0), fun _ ↦ -extQ z 0, 0)
  let f : ExtendedMultiphaseCoord 1 1 → ExtendedMultiphaseCoord 1 1 [⋀^Fin 0]→L[ℝ] ℝ :=
    fun z ↦ constOfIsEmpty ℝ (ExtendedMultiphaseCoord 1 1) (Fin 0)
      (((extP z (0, 0)) ^ 2 + (extQ z 0) ^ 2) / 2)
  have hp' : ∀ z : ExtendedMultiphaseCoord 1 1, extP z (0, 0) = p00CLM z := fun z ↦ by
    simp [p00CLM, extP_apply]
  have hq' : ∀ z : ExtendedMultiphaseCoord 1 1, extQ z 0 = q0CLM z := fun z ↦ by
    simp [q0CLM, extQ_apply]
  have hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f Set.univ := by
    let constCLM := (constOfIsEmptyLIE ℝ (ExtendedMultiphaseCoord 1 1) ℝ (Fin 0)).toLinearIsometry
      |>.toContinuousLinearMap
    have hsc : ContDiff ℝ (⊤ : ℕ∞) (fun z : ExtendedMultiphaseCoord 1 1 ↦
        ((extP z (0, 0)) ^ 2 + (extQ z 0) ^ 2) / 2) := by
      simp_rw [hp', hq']
      exact ((p00CLM.contDiff.pow 2).add (q0CLM.contDiff.pow 2)).div_const 2
    have hcomp : f = constCLM ∘ fun z ↦ ((extP z (0, 0)) ^ 2 + (extQ z 0) ^ 2) / 2 := rfl
    rw [hcomp]
    exact (constCLM.contDiff.comp hsc).contDiffOn
  have hX_smooth : ContDiffOn ℝ (⊤ : ℕ∞) X Set.univ := by
    have hXeq : X = fun z ↦ (0, fun _ ↦ p00CLM z, fun _ ↦ -q0CLM z, 0) := by
      ext z <;> simp [X, hp', hq']
    rw [hXeq]
    exact (contDiff_const.prodMk ((contDiff_pi.mpr fun _ ↦ p00CLM.contDiff).prodMk
      ((contDiff_pi.mpr fun _ ↦ q0CLM.contDiff.neg).prodMk contDiff_const))).contDiffOn
  have hglob : IsGloballyMultihamiltonianOn (fun _ ↦ multisymplecticForm 0 1) Set.univ X := by
    rw [isGloballyMultihamiltonianOn_iff]
    refine ⟨f, hf_smooth, fun z _ ↦ ?_⟩
    let constCLM := (constOfIsEmptyLIE ℝ (ExtendedMultiphaseCoord 1 1) ℝ (Fin 0)).toLinearIsometry
      |>.toContinuousLinearMap
    have hfun : (fun y : ExtendedMultiphaseCoord 1 1 ↦
        ((extP y (0, 0)) ^ 2 + (extQ y 0) ^ 2) / 2) =
        (1 / 2 : ℝ) • ((fun y ↦ p00CLM y * p00CLM y) + fun y ↦ q0CLM y * q0CLM y) := by
      ext y; simp [hp', hq', pow_two]; ring
    have hsc_deriv : fderiv ℝ (fun y : ExtendedMultiphaseCoord 1 1 ↦
        ((extP y (0, 0)) ^ 2 + (extQ y 0) ^ 2) / 2) z =
        p00CLM z • p00CLM + q0CLM z • q0CLM := by
      have hp2 : HasFDerivAt (fun y ↦ p00CLM y * p00CLM y)
          (p00CLM z • p00CLM + p00CLM z • p00CLM) z :=
        p00CLM.hasFDerivAt.mul p00CLM.hasFDerivAt
      have hq2 : HasFDerivAt (fun y ↦ q0CLM y * q0CLM y)
          (q0CLM z • q0CLM + q0CLM z • q0CLM) z :=
        q0CLM.hasFDerivAt.mul q0CLM.hasFDerivAt
      rw [hfun, ((hp2.add hq2).const_smul (1 / 2 : ℝ)).fderiv]
      refine ContinuousLinearMap.ext fun w ↦ ?_
      simp; ring
    have hsc_diff : DifferentiableAt ℝ
        (fun y : ExtendedMultiphaseCoord 1 1 ↦ ((extP y (0, 0)) ^ 2 + (extQ y 0) ^ 2) / 2) z := by
      rw [hfun]
      exact ((p00CLM.differentiableAt.mul p00CLM.differentiableAt).add
        (q0CLM.differentiableAt.mul q0CLM.differentiableAt)).const_smul (1 / 2 : ℝ)
    ext v
    have hv : v = ![v 0] := by funext j; fin_cases j; rfl
    have hcomp : f = constCLM ∘ fun y ↦ ((extP y (0, 0)) ^ 2 + (extQ y 0) ^ 2) / 2 := rfl
    rw [hv, hcomp, TauCeti.extDeriv_apply_fin_one, fderiv_comp z constCLM.differentiableAt hsc_diff,
      ContinuousLinearMap.comp_apply, constCLM.fderiv, hsc_deriv]
    have hval : constCLM ((p00CLM z • p00CLM + q0CLM z • q0CLM) (v 0)) ![] =
        (p00CLM z • p00CLM + q0CLM z • q0CLM) (v 0) := rfl
    rw [hval, interiorProduct_multisymplecticForm_zero]
    simp [X, p00CLM, q0CLM, extE_apply, extQ_apply, extX_apply, extP_apply]
  refine ⟨hglob, hglob.isLocallyMultihamiltonianOn isOpen_univ, ?_⟩
  intro hcomp
  rw [isMultihamiltonianComponentsOn_iff] at hcomp
  rcases hcomp with ⟨f₀, hf₀⟩
  rw [isMultihamiltonianComponentsWithOn_iff] at hf₀
  have h0 := (hf₀.2 0 (Set.mem_univ 0)).2.2.1 0 0 0
  have hXq : (fun y : ExtendedMultiphaseCoord 1 1 ↦ extQ (X y) 0) = p00CLM := by
    ext y; simp [X, p00CLM, extQ_apply, extP_apply]
  rw [hXq, p00CLM.fderiv] at h0
  simp [p00CLM, basisP_def] at h0

/-- Non-vacuous multisymplectic Hamiltonian example (`n = 2, N = 2`):
`X^0 = x^0, X^1 = 0`, `X^i = q^i`, `f₀^0 = q^0, f₀^1 = 0`,
`X_i^0 = -p_i^0 - δ_{i,0}`, `X_i^1 = -2 p_i^1`, `X_0 = -p` satisfy
`IsMultihamiltonianComponentsWithOn`, `IsGloballyMultihamiltonianOn`, and
`IsLocallyMultihamiltonianOn` on `Set.univ`. -/
theorem multisymplectic_example_nonvacuous :
    let X : ExtendedMultiphaseCoord 2 2 → ExtendedMultiphaseCoord 2 2 := fun z ↦
      (fun μ ↦ if μ = 0 then extX z 0 else 0,
       fun i ↦ extQ z i,
       fun (i, μ) ↦ -(if μ = 0 then (1 : ℝ) else 2) * extP z (i, μ) -
         (if μ = 0 ∧ i = 0 then 1 else 0),
       -extE z)
    let f₀ : Fin 2 → ExtendedMultiphaseCoord 2 2 → ℝ := fun μ z ↦
      if μ = 0 then extQ z 0 else 0
    IsMultihamiltonianComponentsWithOn Set.univ X f₀ ∧
    IsGloballyMultihamiltonianOn (fun _ ↦ multisymplecticForm 1 2) Set.univ X ∧
    IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm 1 2) Set.univ X := by
  dsimp only
  let x0CLM : ExtendedMultiphaseCoord 2 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) _)
  let qCLM : Fin 2 → ExtendedMultiphaseCoord 2 2 →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) _).comp
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _))
  let pCLM : Fin 2 × Fin 2 → ExtendedMultiphaseCoord 2 2 →L[ℝ] ℝ := fun ip ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 × Fin 2 ↦ ℝ) ip).comp
      ((ContinuousLinearMap.fst ℝ (Fin 2 × Fin 2 → ℝ) ℝ).comp
        ((ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _).comp
          (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _)))
  let eCLM : ExtendedMultiphaseCoord 2 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (Fin 2 × Fin 2 → ℝ) ℝ).comp
      ((ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _).comp
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _))
  let X : ExtendedMultiphaseCoord 2 2 → ExtendedMultiphaseCoord 2 2 := fun z ↦
    (fun μ ↦ if μ = 0 then extX z 0 else 0,
     fun i ↦ extQ z i,
     fun (i, μ) ↦ -(if μ = 0 then (1 : ℝ) else 2) * extP z (i, μ) -
       (if μ = 0 ∧ i = 0 then 1 else 0),
     -extE z)
  let f₀ : Fin 2 → ExtendedMultiphaseCoord 2 2 → ℝ := fun μ z ↦
    if μ = 0 then extQ z 0 else 0
  have hx0 : (fun y : ExtendedMultiphaseCoord 2 2 ↦ extX y 0) = x0CLM := by
    ext y; simp [x0CLM, extX_apply]
  have hq : ∀ i, (fun y : ExtendedMultiphaseCoord 2 2 ↦ extQ y i) = qCLM i := fun i ↦ by
    ext y; simp [qCLM, extQ_apply]
  have hp' : ∀ ip y, extP y ip = pCLM ip y := fun ip y ↦ by
    simp [pCLM, extP_apply]
  have he' : ∀ y, extE y = eCLM y := fun y ↦ by
    simp [eCLM, extE_apply]
  have hX_smooth : ContDiffOn ℝ (⊤ : ℕ∞) X Set.univ := by
    refine ContDiff.contDiffOn ((contDiff_pi.mpr fun μ ↦ ?_).prodMk
      ((contDiff_pi.mpr fun i ↦ by rw [hq i]; exact (qCLM i).contDiff).prodMk
        ((contDiff_pi.mpr fun ⟨i, μ⟩ ↦ by
            simp only [hp']
            exact ((contDiff_const.mul (pCLM (i, μ)).contDiff).sub contDiff_const)).prodMk
          (by simp only [he']; exact eCLM.contDiff.neg))))
    fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one]
    · simp only [↓reduceIte]; rw [hx0]; exact x0CLM.contDiff
    · simp only [Fin.reduceEq, ↓reduceIte]; exact contDiff_const
  have hf₀_smooth : ∀ μ, ContDiffOn ℝ (⊤ : ℕ∞) (f₀ μ) Set.univ := by
    intro μ; fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have heq : f₀ 0 = qCLM 0 := by ext y; simp [f₀, qCLM, extQ_apply]
      rw [heq]; exact (qCLM 0).contDiff.contDiffOn
    · have heq : f₀ 1 = 0 := by ext y; simp [f₀]
      rw [heq]; exact contDiff_const.contDiffOn
  have hcomp : IsMultihamiltonianComponentsWithOn Set.univ X f₀ := by
    rw [isMultihamiltonianComponentsWithOn_iff]
    refine ⟨hf₀_smooth, fun z _ ↦ ?_⟩
    have hX_der : ∀ (μ : Fin 2) (v : ExtendedMultiphaseCoord 2 2),
        fderiv ℝ (fun y ↦ extX (X y) μ) z v = if μ = 0 then extX v 0 else 0 := by
      intro μ v; fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one]
      · have heq : (fun y ↦ extX (X y) 0) = x0CLM := by ext y; simp [X, x0CLM, extX_apply]
        rw [heq, x0CLM.fderiv]; simp [x0CLM, extX_apply]
      · have heq : (fun y ↦ extX (X y) 1) = 0 := by ext y; simp [X, extX_apply]
        rw [heq]; simp
    have hQ_der : ∀ (i : Fin 2) (v : ExtendedMultiphaseCoord 2 2),
        fderiv ℝ (fun y ↦ extQ (X y) i) z v = extQ v i := by
      intro i v
      have heq : (fun y ↦ extQ (X y) i) = qCLM i := by ext y; simp [X, qCLM, extQ_apply]
      rw [heq, (qCLM i).fderiv]; simp [qCLM, extQ_apply]
    have hf₀_der : ∀ (μ : Fin 2) (v : ExtendedMultiphaseCoord 2 2),
        fderiv ℝ (f₀ μ) z v = if μ = 0 then extQ v 0 else 0 := by
      intro μ v; fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one]
      · have heq : f₀ 0 = qCLM 0 := by ext y; simp [f₀, qCLM, extQ_apply]
        rw [heq, (qCLM 0).fderiv]; simp [qCLM, extQ_apply]
      · have heq : f₀ 1 = 0 := by ext y; simp [f₀]
        rw [heq]; simp
    refine ⟨fun μ k κ ↦ by rw [hX_der]; simp [basisP_def],
      fun μ ↦ by rw [hX_der]; simp [basisE_def],
      fun i k κ ↦ by rw [hQ_der]; simp [basisP_def],
      fun i ↦ by rw [hQ_der]; simp [basisE_def],
      fun μ k κ ↦ by rw [hf₀_der]; simp [basisP_def],
      fun μ ↦ by rw [hf₀_der]; simp [basisE_def],
      fun _ μ k ↦ by rw [hX_der]; simp [basisQ_def],
      fun i μ ↦ ?_, ?_⟩
    · simp_rw [hX_der, hQ_der, hf₀_der, Fin.sum_univ_two]
      fin_cases i <;> fin_cases μ <;>
        simp [X, basisQ_def, basisX_def, extP_apply, extQ_apply, extE_apply] <;> ring
    · simp_rw [hX_der, hQ_der, hf₀_der, Fin.sum_univ_two]
      simp [X, basisX_def, extE_apply]
  have hglob : IsGloballyMultihamiltonianOn (fun _ ↦ multisymplecticForm 1 2) Set.univ X :=
    IsMultihamiltonianComponentsOn.isGloballyMultihamiltonianOn isOpen_univ hX_smooth
      ((isMultihamiltonianComponentsOn_iff Set.univ X).mpr ⟨f₀, hcomp⟩)
  exact ⟨hcomp, hglob, hglob.isLocallyMultihamiltonianOn isOpen_univ⟩

end

end Papers.arxiv_1010_0337
