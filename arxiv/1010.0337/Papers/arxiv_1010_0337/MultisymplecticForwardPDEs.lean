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
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import TauCeti.Analysis.Normed.Module.Alternating.Wedge
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Uncurry

/-!
# Forward Condition (1) PDEs for Multisymplectic Hamiltonian Vector Fields

This module extracts the coordinate independence equations forced by `d(i_X ω) = 0` on an open
subset `U ⊆ ExtendedMultiphaseCoord (k + 2) N` (`2 ≤ n = k + 2`), corresponding to condition (1)
of Theorem 1 in Forger and Salles (`arXiv:1010.0337v1`).

## Main declarations

- `multi_x_e_indep_of_loc`: `∂X^ν / ∂p = 0` (`0 < N`, `2 ≤ n`).
- `multi_q_p_indep_of_loc`: `∂X^j / ∂p_r^κ = 0` (`2 ≤ n`).
- `multi_x_p_ne_indep_of_loc`: `∂X^ν / ∂p_r^κ = 0` for `κ ≠ ν` (`2 ≤ n`).
- `multi_q_e_and_x_p_diag_of_loc`: `∂X^j / ∂p = 0` and `∂X^ν / ∂p_j^ν = 0` (`2 ≤ n`).
- `multi_x_p_indep_of_loc`: `∂X^ν / ∂p_r^κ = 0` (`2 ≤ n`).
- `multi_x_q_indep_of_loc`: `∂X^μ / ∂q^r = 0` (`1 < N`, `2 ≤ n`).

## Source correspondence

- Section 2 (`main.tex`, lines 321–364): forward direction,
  condition (1) of Theorem 1.
-/

namespace Papers.arxiv_1010_0337

open TauCeti ContinuousAlternatingMap

/-! ### Private Coordinate Calculus, Contraction & Exterior Derivative Helpers -/

private lemma fderiv_extX_apply {n N : ℕ}
    {X : ExtendedMultiphaseCoord n N → ExtendedMultiphaseCoord n N}
    {z : ExtendedMultiphaseCoord n N} (hXz : DifferentiableAt ℝ X z)
    (ν : Fin n) (v : ExtendedMultiphaseCoord n N) :
    fderiv ℝ (fun y ↦ extX (X y) ν) z v = extX (fderiv ℝ X z v) ν := by
  let L : ExtendedMultiphaseCoord n N →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ν).comp (projXCLM n N)
  have hfun : (fun y ↦ extX (X y) ν) = L ∘ X := by ext y; simp [L]
  rw [hfun, fderiv_comp z L.differentiableAt hXz, ContinuousLinearMap.comp_apply, L.fderiv]
  simp [L, extX_apply]

private lemma fderiv_extQ_apply {n N : ℕ}
    {X : ExtendedMultiphaseCoord n N → ExtendedMultiphaseCoord n N}
    {z : ExtendedMultiphaseCoord n N} (hXz : DifferentiableAt ℝ X z)
    (j : Fin N) (v : ExtendedMultiphaseCoord n N) :
    fderiv ℝ (fun y ↦ extQ (X y) j) z v = extQ (fderiv ℝ X z v) j := by
  let L : ExtendedMultiphaseCoord n N →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).comp
      ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) ((Fin N × Fin n → ℝ) × ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ)
          ((Fin N → ℝ) × (Fin N × Fin n → ℝ) × ℝ)))
  have hfun : (fun y ↦ extQ (X y) j) = L ∘ X := by ext y; simp [L]
  rw [hfun, fderiv_comp z L.differentiableAt hXz, ContinuousLinearMap.comp_apply, L.fderiv]
  simp [L, extQ_apply]

private lemma reindexFin_rfl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a : ℕ} (h : a = a) (α : E [⋀^Fin a]→L[ℝ] ℝ) :
    reindexFin h α = α := by ext v; simp [reindexFin_apply]

private lemma curryLeft_reindexFin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a b : ℕ} (h : a = b) (hl : a + 1 = b + 1)
    (α : E [⋀^Fin (a + 1)]→L[ℝ] ℝ) (v : E) :
    (reindexFin hl α).curryLeft v = reindexFin h (α.curryLeft v) := by
  ext w; simp only [curryLeft_apply_apply, reindexFin_apply]
  congr 1; ext i; cases i using Fin.cases <;> simp

private lemma curryLeft_reindexFin_wedge_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a l n : ℕ} (hl : a = l + 1) (h : 1 + a = n + 1)
    (α : E [⋀^Fin 1]→L[ℝ] ℝ) (ψ : E [⋀^Fin a]→L[ℝ] ℝ) (v : E) :
    (reindexFin h (wedge α ψ)).curryLeft v =
      α ![v] • reindexFin (by omega : a = n) ψ -
        reindexFin (by omega : 1 + l = n) (wedge α ((reindexFin hl ψ).curryLeft v)) := by
  subst hl; ext w
  rw [curryLeft_reindexFin (show 1 + l = n by omega) h, reindexFin_apply, wedge_def,
    curryLeft_pairedWedge, reindexFin_rfl]
  have h0 : α.curryLeft v 0 = α ![v] := by
    rw [curryLeft_apply_apply]; congr 1; ext i; fin_cases i; rfl
  rw [pairedWedge_apply_zero_left, ContinuousLinearMap.mul_apply', h0,
    show (-1 : ℝ) ^ (0 + 1) = -1 by norm_num, neg_one_smul ℝ,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    reindexFin_apply, reindexFin_apply, wedge_def, sub_eq_add_neg]
  congr 1

private lemma multisymplecticForm_swap_zero_one {m N : ℕ}
    (u v : ExtendedMultiphaseCoord (m + 1) N)
    (w : Fin m → ExtendedMultiphaseCoord (m + 1) N) :
    multisymplecticForm m N (Matrix.vecCons u (Matrix.vecCons v w)) =
      -multisymplecticForm m N (Matrix.vecCons v (Matrix.vecCons u w)) := by
  simpa [Matrix.cons_cons_comp_swap_zero_one] using
    (multisymplecticForm m N).map_swap (Matrix.vecCons v (Matrix.vecCons u w))
      (i := 0) (j := 1) Fin.zero_ne_one

private lemma reindexFin_wedge_one_vecCons_of_forall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {l : ℕ} (α : E [⋀^Fin 1]→L[ℝ] ℝ)
    (ψ : E [⋀^Fin l]→L[ℝ] ℝ) (v : E) (w : Fin l → E) (hw : ∀ j : Fin l, α ![w j] = 0) :
    reindexFin (Nat.add_comm 1 l) (wedge α ψ) (Matrix.vecCons v w) = α ![v] * ψ w := by
  rw [reindexFin_apply, wedge_def]; exact pairedWedge_apply_vecCons_of_forall _ _ α ψ v w hw

private lemma multisymplecticForm_curryLeft_vert {k N : ℕ}
    {b : ExtendedMultiphaseCoord (k + 2) N} (hb : b.1 = 0) :
    (multisymplecticForm (k + 1) N).curryLeft b =
      (∑ i : Fin N, ∑ α : Fin (k + 2),
        (extQ b i • reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dpForm i α) (dnxSubForm α)) -
          extP b (i, α) •
            reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i) (dnxSubForm α)))) -
      extE b • dnxForm (k + 2) N := by
  have h := interiorProduct_multisymplecticForm (fun _ ↦ b) 0
  rw [interiorProduct_def] at h
  have h0 : ∀ ν : Fin (k + 2), extX b ν = 0 := fun ν ↦ by
    rw [extX_apply]; exact congrFun hb ν
  simp only [h0, zero_smul, Finset.sum_const_zero, zero_sub, add_zero, neg_add_eq_sub,
    Finset.sum_sub_distrib] at h ⊢
  rw [h]

private lemma wedge_one_dnxSubForm_vecCons_vert {k N : ℕ}
    (α : ExtendedMultiphaseCoord (k + 2) N [⋀^Fin 1]→L[ℝ] ℝ)
    (μ : Fin (k + 2)) (u : ExtendedMultiphaseCoord (k + 2) N)
    {c : ExtendedMultiphaseCoord (k + 2) N} (hc : c.1 = 0)
    (xs : Fin k → ExtendedMultiphaseCoord (k + 2) N) :
    reindexFin (Nat.add_comm 1 (k + 1)) (wedge α (dnxSubForm (m := k + 1) μ))
        (Matrix.vecCons u (Matrix.vecCons c xs)) =
      -(α ![c] * dnxSubForm (m := k + 1) μ (Matrix.vecCons u xs)) := by
  have hswap :
      reindexFin (Nat.add_comm 1 (k + 1)) (wedge α (dnxSubForm (m := k + 1) μ))
          (Matrix.vecCons u (Matrix.vecCons c xs)) =
        -(reindexFin (Nat.add_comm 1 (k + 1)) (wedge α (dnxSubForm (m := k + 1) μ))
          (Matrix.vecCons c (Matrix.vecCons u xs))) := by
    simpa [Matrix.cons_cons_comp_swap_zero_one] using
      (reindexFin (Nat.add_comm 1 (k + 1)) (wedge α (dnxSubForm (m := k + 1) μ))).map_swap
        (Matrix.vecCons c (Matrix.vecCons u xs)) (i := 0) (j := 1) Fin.zero_ne_one
  rw [hswap, ← curryLeft_apply_apply,
    curryLeft_reindexFin_wedge_one rfl (Nat.add_comm 1 (k + 1)), reindexFin_rfl,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hcur0 : (dnxSubForm (m := k + 1) (N := N) μ).curryLeft c = 0 := by
    rw [dnxSubForm_curryLeft]
    have hc0 : ∀ ν, extX c ν = 0 := fun ν ↦ by rw [extX_apply]; exact congrFun hc ν
    simp [hc0]
  rw [hcur0]
  simp [reindexFin_apply, wedge_def]

private lemma multisymplecticForm_tuple3 {k N : ℕ}
    (u : ExtendedMultiphaseCoord (k + 2) N)
    {b c : ExtendedMultiphaseCoord (k + 2) N} (hb : b.1 = 0) (hc : c.1 = 0)
    (xs : Fin k → ExtendedMultiphaseCoord (k + 2) N) :
    multisymplecticForm (k + 1) N (Matrix.vecCons u (Matrix.vecCons b (Matrix.vecCons c xs))) =
      ∑ i : Fin N, ∑ α : Fin (k + 2), ∑ β : Fin (k + 2),
        (extQ b i * extP c (i, α) - extP b (i, α) * extQ c i) * extX u β *
          dnxSubSubForm (m := k) α β xs := by
  rw [multisymplecticForm_swap_zero_one, ← curryLeft_apply_apply,
    multisymplecticForm_curryLeft_vert hb]
  have hdnx0 : dnxForm (k + 2) N (Matrix.vecCons u (Matrix.vecCons c xs)) = 0 := by
    rw [dnxForm_apply]
    exact Matrix.det_eq_zero_of_row_eq_zero (1 : Fin (k + 2)) fun j ↦ by simp [hc]
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, hdnx0, mul_zero, sub_zero]
  have hdp : ∀ (i : Fin N) (α : Fin (k + 2)),
      reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dpForm (n := k + 2) i α)
        (dnxSubForm (m := k + 1) α)) (Matrix.vecCons u (Matrix.vecCons c xs)) =
        -extP c (i, α) * dnxSubForm (m := k + 1) α (Matrix.vecCons u xs) := fun i α ↦ by
    rw [wedge_one_dnxSubForm_vecCons_vert _ α u hc xs]
    have hc1 : dpForm (n := k + 2) (N := N) i α ![c] = extP c (i, α) := by simp
    rw [hc1]; ring
  have hdq : ∀ (i : Fin N) (α : Fin (k + 2)),
      reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm (n := k + 2) i)
        (dnxSubForm (m := k + 1) α)) (Matrix.vecCons u (Matrix.vecCons c xs)) =
        -extQ c i * dnxSubForm (m := k + 1) α (Matrix.vecCons u xs) := fun i α ↦ by
    rw [wedge_one_dnxSubForm_vecCons_vert _ α u hc xs]
    have hc1 : dqForm (n := k + 2) (N := N) i ![c] = extQ c i := by simp
    rw [hc1]; ring
  simp_rw [hdp, hdq, ← curryLeft_apply_apply, dnxSubForm_curryLeft]
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ by ring

private lemma multisymplecticForm_tuple2_basisX {k N : ℕ}
    (u : ExtendedMultiphaseCoord (k + 2) N)
    {b : ExtendedMultiphaseCoord (k + 2) N} (hb : b.1 = 0) (σ : Fin (k + 2)) :
    multisymplecticForm (k + 1) N
        (Matrix.vecCons u (Matrix.vecCons b (fun r : Fin (k + 1) ↦ basisX (σ.succAbove r)))) =
      (-1 : ℝ) ^ (σ : ℕ) *
        (extE b * extX u σ -
          ∑ i : Fin N, (extQ b i * extP u (i, σ) - extP b (i, σ) * extQ u i)) := by
  set xs : Fin (k + 1) → ExtendedMultiphaseCoord (k + 2) N :=
    fun r ↦ basisX (σ.succAbove r)
  rw [multisymplecticForm_swap_zero_one, ← curryLeft_apply_apply,
    multisymplecticForm_curryLeft_vert hb]
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hdp : ∀ (i : Fin N) (α : Fin (k + 2)),
      reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dpForm (n := k + 2) i α)
        (dnxSubForm (m := k + 1) α)) (Matrix.vecCons u xs) =
        extP u (i, α) * (if α = σ then (-1 : ℝ) ^ (σ : ℕ) else 0) := by
    intro i α
    rw [reindexFin_wedge_one_vecCons_of_forall _ _ _ _ fun r ↦ by simp [xs, basisX_def]]
    have hu : dpForm (n := k + 2) (N := N) i α ![u] = extP u (i, α) := by simp
    rw [hu]
    by_cases hασ : α = σ
    · subst hασ; simp only [xs]; rw [dnxSubForm_basisX_succAbove]; simp
    · simp only [xs]; rw [dnxSubForm_basisX_succAbove_of_ne hασ]; simp [hασ]
  have hdq : ∀ (i : Fin N) (α : Fin (k + 2)),
      reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm (n := k + 2) i)
        (dnxSubForm (m := k + 1) α)) (Matrix.vecCons u xs) =
        extQ u i * (if α = σ then (-1 : ℝ) ^ (σ : ℕ) else 0) := by
    intro i α
    rw [reindexFin_wedge_one_vecCons_of_forall _ _ _ _ fun r ↦ by simp [xs, basisX_def]]
    have hu : dqForm (n := k + 2) (N := N) i ![u] = extQ u i := by simp
    rw [hu]
    by_cases hασ : α = σ
    · subst hασ; simp only [xs]; rw [dnxSubForm_basisX_succAbove]; simp
    · simp only [xs]; rw [dnxSubForm_basisX_succAbove_of_ne hασ]; simp [hασ]
  have hdnx : dnxForm (k + 2) N (Matrix.vecCons u xs) =
      extX u σ * (-1 : ℝ) ^ (σ : ℕ) := by
    rw [← curryLeft_apply_apply, dnxForm_curryLeft, ContinuousAlternatingMap.sum_apply]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    simp only [xs]
    rw [Finset.sum_eq_single σ
      (fun α _ hα ↦ by rw [dnxSubForm_basisX_succAbove_of_ne hα, mul_zero])
      (fun hσ ↦ absurd (Finset.mem_univ σ) hσ),
      dnxSubForm_basisX_succAbove]
  rw [hdnx]
  have hsum1 :
      (∑ i : Fin N, ∑ α : Fin (k + 2),
        (extQ b i *
            (reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dpForm i α) (dnxSubForm α)))
              (Matrix.vecCons u xs) -
          extP b (i, α) *
            (reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i) (dnxSubForm α)))
              (Matrix.vecCons u xs))) =
      ∑ i : Fin N, ∑ α : Fin (k + 2),
        (extQ b i * (extP u (i, α) * (if α = σ then (-1 : ℝ) ^ (σ : ℕ) else 0)) -
          extP b (i, α) * (extQ u i * (if α = σ then (-1 : ℝ) ^ (σ : ℕ) else 0))) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    rw [hdp i α, hdq i α]
  rw [hsum1]
  rw [Finset.sum_congr rfl fun i _ ↦
    Finset.sum_eq_single σ (fun α _ hα ↦ by simp [hα]) (fun hσ ↦ absurd (Finset.mem_univ σ) hσ)]
  simp only [↓reduceIte]
  have hsum2 : (∑ i : Fin N, (extQ b i * (extP u (i, σ) * (-1 : ℝ) ^ (σ : ℕ)) -
        extP b (i, σ) * (extQ u i * (-1 : ℝ) ^ (σ : ℕ)))) =
      (∑ i : Fin N, (extQ b i * extP u (i, σ) - extP b (i, σ) * extQ u i)) *
        (-1 : ℝ) ^ (σ : ℕ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum2]
  ring

private lemma extDeriv_interiorProduct_multisymplecticForm_apply {k N : ℕ}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    {z : ExtendedMultiphaseCoord (k + 2) N} (hX : DifferentiableAt ℝ X z)
    (v : Fin (k + 3) → ExtendedMultiphaseCoord (k + 2) N) :
    extDeriv (interiorProduct X (fun _ ↦ multisymplecticForm (k + 1) N)) z v =
      ∑ j : Fin (k + 3), (-1 : ℝ) ^ (j : ℕ) *
        multisymplecticForm (k + 1) N
          (Matrix.vecCons (fderiv ℝ X z (v j)) (j.removeNth v)) := by
  let clm : ExtendedMultiphaseCoord (k + 2) N →L[ℝ]
      (ExtendedMultiphaseCoord (k + 2) N [⋀^Fin (k + 2)]→L[ℝ] ℝ) :=
    (curryLeftLI (𝕜 := ℝ) (E := ExtendedMultiphaseCoord (k + 2) N) (F := ℝ) (n := k + 2))
      (multisymplecticForm (k + 1) N)
  have hform : interiorProduct X (fun _ ↦ multisymplecticForm (k + 1) N) = clm ∘ X := by
    ext y w; simp [interiorProduct_def, clm]
  have hdiff : DifferentiableAt ℝ
      (interiorProduct X (fun _ ↦ multisymplecticForm (k + 1) N)) z := by
    rw [hform]; exact clm.differentiableAt.comp z hX
  rw [extDeriv_apply hdiff v]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let ev : (ExtendedMultiphaseCoord (k + 2) N [⋀^Fin (k + 2)]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousAlternatingMap.apply ℝ (ExtendedMultiphaseCoord (k + 2) N) ℝ (j.removeNth v)
  have hcomp : (fun y ↦ interiorProduct X (fun _ ↦ multisymplecticForm (k + 1) N) y
      (j.removeNth v)) = (ev.comp clm) ∘ X := by
    ext y; simp [ev, clm, interiorProduct_def]
  rw [hcomp, fderiv_comp z (ev.comp clm).differentiableAt hX, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.fderiv]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

private lemma removeNth_zero_vecCons {α : Type*} {n : ℕ} (a : α) (w : Fin n → α) :
    (0 : Fin (n + 1)).removeNth (Matrix.vecCons a w) = w := by
  ext i; simp

private lemma removeNth_succ_vecCons {α : Type*} {m : ℕ} (j : Fin (m + 1)) (a : α)
    (w : Fin (m + 1) → α) :
    j.succ.removeNth (Matrix.vecCons a w) = Matrix.vecCons a (j.removeNth w) := by
  ext i
  cases i using Fin.cases with
  | zero =>
    change (Matrix.vecCons a w) (j.succ.succAbove 0) = a
    rw [Fin.succAbove]
    split_ifs with h
    · simp
    · simp [Fin.castSucc_zero] at h
  | succ r =>
    change (Matrix.vecCons a w) (j.succ.succAbove r.succ) = w (j.succAbove r)
    rw [Fin.succAbove, Fin.succAbove]
    have hiff : r.succ.castSucc < j.succ ↔ r.castSucc < j := by simp [Fin.lt_def]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl

private lemma dnxSubSubForm_complement_ne_zero {k N : ℕ} {μ ν : Fin (k + 2)}
    (hμν : μ ≠ ν) :
    ∃ xs : Fin k → ExtendedMultiphaseCoord (k + 2) N,
      (∀ r, (xs r).2 = 0) ∧
      (∀ α β : Fin (k + 2), dnxSubSubForm (m := k) (N := N) α β xs =
        if α = μ ∧ β = ν then dnxSubSubForm (m := k) (N := N) μ ν xs
        else if α = ν ∧ β = μ then -dnxSubSubForm (m := k) (N := N) μ ν xs else 0) ∧
      dnxSubSubForm (m := k) (N := N) μ ν xs ≠ 0 := by
  obtain ⟨ν', hν'⟩ := Fin.exists_succAbove_eq hμν.symm
  let xs : Fin k → ExtendedMultiphaseCoord (k + 2) N :=
    fun r ↦ basisX (μ.succAbove (ν'.succAbove r))
  have hxs2 : ∀ r, (xs r).2 = 0 := fun r ↦ by simp [xs, basisX_def]
  have hne0 : dnxSubSubForm (m := k) (N := N) μ ν xs ≠ 0 := by
    rw [dnxSubSubForm_apply, dnxSubForm_apply, dnxForm_apply]
    let A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
      fun r c ↦ (Matrix.vecCons (basisX (N := N) μ)
        (Matrix.vecCons (basisX (N := N) ν) xs) r).1 c
    change A.det ≠ 0
    have h0 : ∀ c : Fin (k + 2), A 0 c = if c = μ then 1 else 0 := fun c ↦ by
      simp [A, basisX_def, Pi.single_apply]
    rw [Matrix.det_succ_row_zero A]
    rw [Finset.sum_eq_single μ
      (fun c _ hc ↦ by simp [h0 c, hc])
      (fun hμ ↦ absurd (Finset.mem_univ μ) hμ)]
    simp only [h0 μ, ↓reduceIte, mul_one]
    let B := A.submatrix Fin.succ μ.succAbove
    have hB0 : ∀ c : Fin (k + 1), B 0 c = if c = ν' then 1 else 0 := fun c ↦ by
      dsimp only [B, A, Matrix.submatrix]
      simp [← hν', basisX_def, Pi.single_apply, Fin.succAbove_right_injective.eq_iff]
    have hBsub : B.submatrix Fin.succ ν'.succAbove = 1 := by
      ext r c
      dsimp only [B, A, xs, Matrix.submatrix]
      simp [basisX_def, Matrix.one_apply, Pi.single_apply,
        Fin.succAbove_right_injective.eq_iff, eq_comm]
    rw [Matrix.det_succ_row_zero B]
    rw [Finset.sum_eq_single ν'
      (fun c _ hc ↦ by simp [hB0 c, hc])
      (fun hν ↦ absurd (Finset.mem_univ ν') hν)]
    simp only [hB0 ν', ↓reduceIte, mul_one, hBsub, Matrix.det_one]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  refine ⟨xs, hxs2, fun α β ↦ ?_, hne0⟩
  by_cases h1 : α = μ ∧ β = ν
  · simp [h1]
  by_cases h2 : α = ν ∧ β = μ
  · rcases h2 with ⟨rfl, rfl⟩
    rw [dnxSubSubForm_antisymm]
    simp [hμν.symm]
  simp only [h1, ↓reduceIte, h2]
  by_cases hαβ : α = β
  · subst hαβ; simp [dnxSubSubForm_self α]
  have hit : ∀ γ : Fin (k + 2), γ ≠ μ → γ ≠ ν → ∃ r : Fin k, xs r = basisX γ := by
    intro γ hγμ hγν
    obtain ⟨γ', hγ'⟩ := Fin.exists_succAbove_eq hγμ
    have hγ'ν : γ' ≠ ν' := fun heq ↦ hγν (by rw [← hγ', heq, hν'])
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hγ'ν
    exact ⟨r, by simp [xs, hr, hγ']⟩
  by_cases hα : α ≠ μ ∧ α ≠ ν
  · obtain ⟨r, hr⟩ := hit α hα.1 hα.2
    rw [dnxSubSubForm_apply, dnxSubForm_apply, dnxForm_apply]
    exact Matrix.det_zero_of_row_eq (i := 0) (j := r.succ.succ) (Fin.succ_ne_zero _).symm
      (funext fun c ↦ by simp [hr])
  · push Not at hα
    have hβ : β ≠ μ ∧ β ≠ ν := by
      rcases eq_or_ne α μ with rfl | hαμ
      · exact ⟨Ne.symm hαβ, fun hβν ↦ h1 ⟨rfl, hβν⟩⟩
      · have hαν : α = ν := hα hαμ
        subst hαν
        exact ⟨fun hβμ ↦ h2 ⟨rfl, hβμ⟩, Ne.symm hαβ⟩
    obtain ⟨r, hr⟩ := hit β hβ.1 hβ.2
    rw [dnxSubSubForm_apply, dnxSubForm_apply, dnxForm_apply]
    exact Matrix.det_zero_of_row_eq (i := 1) (j := r.succ.succ)
      (by intro h; exact Fin.succ_ne_zero r (Fin.succ_inj.mp h.symm))
      (funext fun c ↦ by simp [hr])

private lemma extDeriv_tuple3_vert {k N : ℕ}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    {z : ExtendedMultiphaseCoord (k + 2) N} (hX : DifferentiableAt ℝ X z)
    {a b c : ExtendedMultiphaseCoord (k + 2) N}
    (ha : a.1 = 0) (hb : b.1 = 0) (hc : c.1 = 0)
    (xs : Fin k → ExtendedMultiphaseCoord (k + 2) N) :
    extDeriv (interiorProduct X (fun _ ↦ multisymplecticForm (k + 1) N)) z
        (Matrix.vecCons a (Matrix.vecCons b (Matrix.vecCons c xs))) =
      multisymplecticForm (k + 1) N
        (Matrix.vecCons (fderiv ℝ X z a) (Matrix.vecCons b (Matrix.vecCons c xs))) -
      multisymplecticForm (k + 1) N
        (Matrix.vecCons (fderiv ℝ X z b) (Matrix.vecCons a (Matrix.vecCons c xs))) +
      multisymplecticForm (k + 1) N
        (Matrix.vecCons (fderiv ℝ X z c) (Matrix.vecCons a (Matrix.vecCons b xs))) := by
  let v := Matrix.vecCons a (Matrix.vecCons b (Matrix.vecCons c xs))
  rw [extDeriv_interiorProduct_multisymplecticForm_apply hX v]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  cases k with
  | zero =>
    have h1 : (1 : Fin 3).removeNth v = Matrix.vecCons a (Matrix.vecCons c xs) := by
      ext i <;> fin_cases i <;> simp [v, Fin.removeNth, Fin.succAbove]
    have h2 : (2 : Fin 3).removeNth v = Matrix.vecCons a (Matrix.vecCons b xs) := by
      ext i <;> fin_cases i <;> simp [v, Fin.removeNth, Fin.succAbove]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.val_zero, pow_zero, one_mul,
      Fin.val_succ]
    change multisymplecticForm 1 N (Matrix.vecCons (fderiv ℝ X z a)
        (Matrix.vecCons b (Matrix.vecCons c xs))) +
      ((-1 : ℝ) ^ (0 + 1) * multisymplecticForm 1 N (Matrix.vecCons (fderiv ℝ X z b)
        ((1 : Fin 3).removeNth v)) +
      (-1 : ℝ) ^ (0 + 1 + 1) * multisymplecticForm 1 N (Matrix.vecCons (fderiv ℝ X z c)
        ((2 : Fin 3).removeNth v))) = _
    rw [h1, h2]
    norm_num
    ring
  | succ m =>
    have htail : ∀ j : Fin (m + 1),
        multisymplecticForm (m + 2) N (Matrix.vecCons (fderiv ℝ X z (xs j))
          (Matrix.vecCons a (Matrix.vecCons b (Matrix.vecCons c (j.removeNth xs))))) = 0 := by
      intro j
      have h12 : (1 : Fin (m + 4)) ≠ 2 := Fin.ne_of_val_ne (by
        simp [Nat.mod_eq_of_lt (by omega : 1 < m + 4), Nat.mod_eq_of_lt (by omega : 2 < m + 4)])
      have h13 : (1 : Fin (m + 4)) ≠ 3 := Fin.ne_of_val_ne (by
        simp [Nat.mod_eq_of_lt (by omega : 1 < m + 4), Nat.mod_eq_of_lt (by omega : 3 < m + 4)])
      have h23 : (2 : Fin (m + 4)) ≠ 3 := Fin.ne_of_val_ne (by
        simp [Nat.mod_eq_of_lt (by omega : 2 < m + 4), Nat.mod_eq_of_lt (by omega : 3 < m + 4)])
      have hcard : ({(1 : Fin (m + 4)), 2, 3} : Finset (Fin (m + 4))).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      refine multisymplecticForm_horizontal _ {1, 2, 3} hcard ?_
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact ha
      · rcases Finset.mem_insert.mp hs with rfl | hs
        · exact hb
        · rw [Finset.mem_singleton] at hs; subst hs; exact hc
    simp only [v, Fin.val_zero, pow_zero, one_mul, removeNth_zero_vecCons, Fin.val_succ,
      removeNth_succ_vecCons, Matrix.cons_val_zero, Matrix.cons_val_succ]
    have hrest : ∑ j : Fin (m + 1), (-1 : ℝ) ^ ((j : ℕ) + 1 + 1 + 1) *
        multisymplecticForm (m + 1 + 1) N (Matrix.vecCons (fderiv ℝ X z (xs j))
          (Matrix.vecCons a (Matrix.vecCons b (Matrix.vecCons c (j.removeNth xs))))) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [htail j, mul_zero]
    rw [hrest, add_zero]
    norm_num
    ring

private lemma extDeriv_tuple2_basisX_vert {k N : ℕ}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    {z : ExtendedMultiphaseCoord (k + 2) N} (hX : DifferentiableAt ℝ X z)
    {a b : ExtendedMultiphaseCoord (k + 2) N} (_ha : a.1 = 0) (_hb : b.1 = 0) (σ : Fin (k + 2)) :
    let xs : Fin (k + 1) → ExtendedMultiphaseCoord (k + 2) N :=
      fun r ↦ basisX (σ.succAbove r)
    extDeriv (interiorProduct X (fun _ ↦ multisymplecticForm (k + 1) N)) z
        (Matrix.vecCons a (Matrix.vecCons b xs)) =
      multisymplecticForm (k + 1) N (Matrix.vecCons (fderiv ℝ X z a) (Matrix.vecCons b xs)) -
      multisymplecticForm (k + 1) N (Matrix.vecCons (fderiv ℝ X z b) (Matrix.vecCons a xs)) +
      ∑ r : Fin (k + 1), (-1 : ℝ) ^ ((r : ℕ) + 2) *
        multisymplecticForm (k + 1) N (Matrix.vecCons (fderiv ℝ X z (xs r))
          (Matrix.vecCons a (Matrix.vecCons b (r.removeNth xs)))) := by
  intro xs
  let v := Matrix.vecCons a (Matrix.vecCons b xs)
  rw [extDeriv_interiorProduct_multisymplecticForm_apply hX v, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [v, Fin.val_zero, pow_zero, one_mul, removeNth_zero_vecCons, Fin.val_succ,
    removeNth_succ_vecCons, Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [← add_assoc, sub_eq_add_neg]
  congr 1
  congr 1
  norm_num

public section

/-! ### Condition (1) Independence PDEs (Theorem 1) -/

/-- Under `0 < N` and `2 ≤ n = k + 2`, locally multihamiltonian vector fields have `X^ν`
independent of the energy coordinate `p`. -/
theorem multi_x_e_indep_of_loc {k N : ℕ} (hN : 0 < N)
    {U : Set (ExtendedMultiphaseCoord (k + 2) N)}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hloc : IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm (k + 1) N) U X)
    {z : ExtendedMultiphaseCoord (k + 2) N} (hz : z ∈ U) (ν : Fin (k + 2)) :
    fderiv ℝ (fun y ↦ extX (X y) ν) z (basisE (k + 2) N) = 0 := by
  rw [isLocallyMultihamiltonianOn_iff] at hloc
  let i₀ : Fin N := ⟨0, hN⟩
  let μ : Fin (k + 2) := if ν = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hμν : μ ≠ ν := by
    dsimp only [μ]; split_ifs with hν
    · subst hν; intro h; exact absurd (congrArg Fin.val h) (by norm_num)
    · exact Ne.symm hν
  obtain ⟨xs, _, hxs_val, hxs_ne⟩ := dnxSubSubForm_complement_ne_zero (N := N) hμν
  have hXz : DifferentiableAt ℝ X z :=
    (hX.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have h0 := hloc z hz
  have heval := congrArg (fun φ ↦ φ (Matrix.vecCons (basisE (k + 2) N)
    (Matrix.vecCons (basisQ i₀) (Matrix.vecCons (basisP i₀ μ) xs)))) h0
  rw [extDeriv_tuple3_vert hXz (by simp [basisE_def]) (by simp [basisQ_def])
    (by simp [basisP_def]) xs, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at heval
  have hterm0 : multisymplecticForm (k + 1) N (Matrix.vecCons (fderiv ℝ X z (basisE (k + 2) N))
      (Matrix.vecCons (basisQ i₀) (Matrix.vecCons (basisP i₀ μ) xs))) =
      fderiv ℝ (fun y ↦ extX (X y) ν) z (basisE (k + 2) N) *
        dnxSubSubForm (m := k) (N := N) μ ν xs := by
    rw [multisymplecticForm_tuple3 _ (by simp [basisQ_def]) (by simp [basisP_def]) xs]
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ Finset.sum_eq_zero fun α _ ↦
        Finset.sum_eq_zero fun β _ ↦ by simp [basisQ_def, basisP_def, hi.symm])
      (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]
    rw [Finset.sum_eq_single μ (fun α _ hα ↦ Finset.sum_eq_zero fun β _ ↦ by
        simp [basisQ_def, basisP_def, hα.symm])
      (fun hμ ↦ absurd (Finset.mem_univ μ) hμ)]
    rw [Finset.sum_eq_single ν (fun β _ hβ ↦ by
        rw [hxs_val μ β]; simp [hμν, hβ])
      (fun hν ↦ absurd (Finset.mem_univ ν) hν)]
    rw [fderiv_extX_apply hXz]
    simp [basisQ_def, basisP_def]
  have hterm1 : multisymplecticForm (k + 1) N (Matrix.vecCons (fderiv ℝ X z (basisQ i₀))
      (Matrix.vecCons (basisE (k + 2) N) (Matrix.vecCons (basisP i₀ μ) xs))) = 0 := by
    rw [multisymplecticForm_tuple3 _ (by simp [basisE_def]) (by simp [basisP_def]) xs]
    simp [basisE_def]
  have hterm2 : multisymplecticForm (k + 1) N (Matrix.vecCons (fderiv ℝ X z (basisP i₀ μ))
      (Matrix.vecCons (basisE (k + 2) N) (Matrix.vecCons (basisQ i₀) xs))) = 0 := by
    rw [multisymplecticForm_tuple3 _ (by simp [basisE_def]) (by simp [basisQ_def]) xs]
    simp [basisE_def]
  rw [hterm0, hterm1, hterm2, sub_zero, add_zero, mul_eq_zero] at heval
  exact heval.resolve_right hxs_ne

/-- Under `2 ≤ n = k + 2`, locally multihamiltonian vector fields have `X^j` independent of
`p_r^κ`. -/
theorem multi_q_p_indep_of_loc {k N : ℕ}
    {U : Set (ExtendedMultiphaseCoord (k + 2) N)}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hloc : IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm (k + 1) N) U X)
    {z : ExtendedMultiphaseCoord (k + 2) N} (hz : z ∈ U)
    (j r : Fin N) (κ : Fin (k + 2)) :
    fderiv ℝ (fun y ↦ extQ (X y) j) z (basisP r κ) = 0 := by
  rw [isLocallyMultihamiltonianOn_iff] at hloc
  let σ : Fin (k + 2) := if κ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hκσ : κ ≠ σ := by
    dsimp only [σ]; split_ifs with hκ
    · subst hκ; intro h; exact absurd (congrArg Fin.val h) (by norm_num)
    · exact hκ
  have hXz : DifferentiableAt ℝ X z :=
    (hX.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have heval := congrArg (fun φ ↦ φ (Matrix.vecCons (basisP r κ)
    (Matrix.vecCons (basisP j σ) (fun s : Fin (k + 1) ↦ basisX (σ.succAbove s))))) (hloc z hz)
  rw [extDeriv_tuple2_basisX_vert hXz (by simp [basisP_def]) (by simp [basisP_def]) σ,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at heval
  dsimp only at heval
  have hterm0 : multisymplecticForm (k + 1) N (Matrix.vecCons (fderiv ℝ X z (basisP r κ))
      (Matrix.vecCons (basisP j σ) (fun s ↦ basisX (σ.succAbove s)))) =
      (-1 : ℝ) ^ (σ : ℕ) * fderiv ℝ (fun y ↦ extQ (X y) j) z (basisP r κ) := by
    rw [multisymplecticForm_tuple2_basisX _ (by simp [basisP_def]) σ, fderiv_extQ_apply hXz]
    simp [basisP_def, Pi.single_apply, Prod.mk.injEq, Finset.sum_neg_distrib]
  have hterm1 : multisymplecticForm (k + 1) N (Matrix.vecCons (fderiv ℝ X z (basisP j σ))
      (Matrix.vecCons (basisP r κ) (fun s ↦ basisX (σ.succAbove s)))) = 0 := by
    rw [multisymplecticForm_tuple2_basisX _ (by simp [basisP_def]) σ]
    simp [basisP_def, hκσ.symm]
  have hterm_tail : ∀ s : Fin (k + 1), multisymplecticForm (k + 1) N
      (Matrix.vecCons (fderiv ℝ X z (basisX (σ.succAbove s)))
        (Matrix.vecCons (basisP r κ) (Matrix.vecCons (basisP j σ)
          (s.removeNth fun t ↦ basisX (σ.succAbove t))))) = 0 := fun s ↦ by
    rw [multisymplecticForm_tuple3 _ (by simp [basisP_def]) (by simp [basisP_def]) _]
    simp [basisP_def]
  simp_rw [hterm0, hterm1, hterm_tail, mul_zero, Finset.sum_const_zero, sub_zero, add_zero,
    mul_eq_zero] at heval
  exact heval.resolve_left (pow_ne_zero _ (by norm_num))

/-- Under `2 ≤ n = k + 2`, `X^ν` has zero derivative along `p_r^κ` whenever `κ ≠ ν`. -/
theorem multi_x_p_ne_indep_of_loc {k N : ℕ}
    {U : Set (ExtendedMultiphaseCoord (k + 2) N)}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hloc : IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm (k + 1) N) U X)
    {z : ExtendedMultiphaseCoord (k + 2) N} (hz : z ∈ U)
    (r : Fin N) {κ ν : Fin (k + 2)} (hκν : κ ≠ ν) :
    fderiv ℝ (fun y ↦ extX (X y) ν) z (basisP r κ) = 0 := by
  rw [isLocallyMultihamiltonianOn_iff] at hloc
  have hXz : DifferentiableAt ℝ X z :=
    (hX.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have heval := congrArg (fun φ ↦ φ (Matrix.vecCons (basisP r κ)
    (Matrix.vecCons (basisE (k + 2) N) (fun s : Fin (k + 1) ↦ basisX (ν.succAbove s)))))
    (hloc z hz)
  rw [extDeriv_tuple2_basisX_vert hXz (by simp [basisP_def]) (by simp [basisE_def]) ν,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at heval
  dsimp only at heval
  have hterm0 : multisymplecticForm (k + 1) N (Matrix.vecCons (fderiv ℝ X z (basisP r κ))
      (Matrix.vecCons (basisE (k + 2) N) (fun s ↦ basisX (ν.succAbove s)))) =
      (-1 : ℝ) ^ (ν : ℕ) * fderiv ℝ (fun y ↦ extX (X y) ν) z (basisP r κ) := by
    rw [multisymplecticForm_tuple2_basisX _ (by simp [basisE_def]) ν, fderiv_extX_apply hXz]
    simp [basisE_def]
  have hterm1 : multisymplecticForm (k + 1) N (Matrix.vecCons (fderiv ℝ X z (basisE (k + 2) N))
      (Matrix.vecCons (basisP r κ) (fun s ↦ basisX (ν.succAbove s)))) = 0 := by
    rw [multisymplecticForm_tuple2_basisX _ (by simp [basisP_def]) ν]
    simp [basisP_def, hκν.symm]
  have hterm_tail : ∀ s : Fin (k + 1), multisymplecticForm (k + 1) N
      (Matrix.vecCons (fderiv ℝ X z (basisX (ν.succAbove s)))
        (Matrix.vecCons (basisP r κ) (Matrix.vecCons (basisE (k + 2) N)
          (s.removeNth fun t ↦ basisX (ν.succAbove t))))) = 0 := fun s ↦ by
    rw [multisymplecticForm_tuple3 _ (by simp [basisP_def]) (by simp [basisE_def]) _]
    simp [basisE_def]
  simp_rw [hterm0, hterm1, hterm_tail, mul_zero, Finset.sum_const_zero, sub_zero, add_zero,
    mul_eq_zero] at heval
  exact heval.resolve_left (pow_ne_zero _ (by norm_num))

/-- Under `2 ≤ n = k + 2`, locally multihamiltonian vector fields satisfy both
`∂X^j/∂p = 0` and `∂X^ν/∂p_j^ν = 0`. -/
theorem multi_q_e_and_x_p_diag_of_loc {k N : ℕ}
    {U : Set (ExtendedMultiphaseCoord (k + 2) N)}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hloc : IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm (k + 1) N) U X)
    {z : ExtendedMultiphaseCoord (k + 2) N} (hz : z ∈ U)
    (j : Fin N) (ν : Fin (k + 2)) :
    fderiv ℝ (fun y ↦ extQ (X y) j) z (basisE (k + 2) N) = 0 ∧
    fderiv ℝ (fun y ↦ extX (X y) ν) z (basisP j ν) = 0 := by
  rw [isLocallyMultihamiltonianOn_iff] at hloc
  have hXz : DifferentiableAt ℝ X z :=
    (hX.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hlink : ∀ σ : Fin (k + 2),
      fderiv ℝ (fun y ↦ extX (X y) σ) z (basisP j σ) =
        fderiv ℝ (fun y ↦ extQ (X y) j) z (basisE (k + 2) N) := by
    intro σ
    have heval := congrArg (fun φ ↦ φ (Matrix.vecCons (basisP j σ)
      (Matrix.vecCons (basisE (k + 2) N) (fun s : Fin (k + 1) ↦ basisX (σ.succAbove s)))))
      (hloc z hz)
    rw [extDeriv_tuple2_basisX_vert hXz (by simp [basisP_def]) (by simp [basisE_def]) σ,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at heval
    dsimp only at heval
    have hterm0 : multisymplecticForm (k + 1) N (Matrix.vecCons (fderiv ℝ X z (basisP j σ))
        (Matrix.vecCons (basisE (k + 2) N) (fun s ↦ basisX (σ.succAbove s)))) =
        (-1 : ℝ) ^ (σ : ℕ) * fderiv ℝ (fun y ↦ extX (X y) σ) z (basisP j σ) := by
      rw [multisymplecticForm_tuple2_basisX _ (by simp [basisE_def]) σ, fderiv_extX_apply hXz]
      simp [basisE_def]
    have hterm1 : multisymplecticForm (k + 1) N (Matrix.vecCons (fderiv ℝ X z (basisE (k + 2) N))
        (Matrix.vecCons (basisP j σ) (fun s ↦ basisX (σ.succAbove s)))) =
        (-1 : ℝ) ^ (σ : ℕ) * fderiv ℝ (fun y ↦ extQ (X y) j) z (basisE (k + 2) N) := by
      rw [multisymplecticForm_tuple2_basisX _ (by simp [basisP_def]) σ, fderiv_extQ_apply hXz]
      simp [basisP_def, Pi.single_apply, Prod.mk.injEq]
    have hterm_tail : ∀ s : Fin (k + 1), multisymplecticForm (k + 1) N
        (Matrix.vecCons (fderiv ℝ X z (basisX (σ.succAbove s)))
          (Matrix.vecCons (basisP j σ) (Matrix.vecCons (basisE (k + 2) N)
            (s.removeNth fun t ↦ basisX (σ.succAbove t))))) = 0 := fun s ↦ by
      rw [multisymplecticForm_tuple3 _ (by simp [basisP_def]) (by simp [basisE_def]) _]
      simp [basisE_def]
    simp_rw [hterm0, hterm1, hterm_tail, mul_zero, Finset.sum_const_zero, add_zero, ← mul_sub,
      mul_eq_zero] at heval
    have hsub := heval.resolve_left (pow_ne_zero _ (by norm_num))
    linarith
  let μ : Fin (k + 2) := if ν = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hμν : μ ≠ ν := by
    dsimp only [μ]; split_ifs with hν
    · subst hν; intro h; exact absurd (congrArg Fin.val h) (by norm_num)
    · exact Ne.symm hν
  obtain ⟨xs, _, hxs_val, hxs_ne⟩ := dnxSubSubForm_complement_ne_zero (N := N) hμν
  have heval3 := congrArg (fun φ ↦ φ (Matrix.vecCons (basisP j μ)
    (Matrix.vecCons (basisQ j) (Matrix.vecCons (basisP j ν) xs)))) (hloc z hz)
  rw [extDeriv_tuple3_vert hXz (by simp [basisP_def]) (by simp [basisQ_def])
    (by simp [basisP_def]) xs, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at heval3
  have h3_0 : multisymplecticForm (k + 1) N (Matrix.vecCons (fderiv ℝ X z (basisP j μ))
      (Matrix.vecCons (basisQ j) (Matrix.vecCons (basisP j ν) xs))) =
      fderiv ℝ (fun y ↦ extX (X y) μ) z (basisP j μ) *
        dnxSubSubForm (m := k) (N := N) ν μ xs := by
    rw [multisymplecticForm_tuple3 _ (by simp [basisQ_def]) (by simp [basisP_def]) xs]
    rw [Finset.sum_eq_single j (fun i _ hi ↦ Finset.sum_eq_zero fun α _ ↦
        Finset.sum_eq_zero fun β _ ↦ by simp [basisQ_def, basisP_def, hi.symm])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    rw [Finset.sum_eq_single ν (fun α _ hα ↦ Finset.sum_eq_zero fun β _ ↦ by
        simp [basisQ_def, basisP_def, hα.symm])
      (fun hν ↦ absurd (Finset.mem_univ ν) hν)]
    rw [Finset.sum_eq_single μ (fun β _ hβ ↦ by
        rw [hxs_val ν β]; simp [hμν.symm, hβ])
      (fun hμ ↦ absurd (Finset.mem_univ μ) hμ)]
    rw [fderiv_extX_apply hXz]
    simp [basisQ_def, basisP_def]
  have h3_1 : multisymplecticForm (k + 1) N (Matrix.vecCons (fderiv ℝ X z (basisQ j))
      (Matrix.vecCons (basisP j μ) (Matrix.vecCons (basisP j ν) xs))) = 0 := by
    rw [multisymplecticForm_tuple3 _ (by simp [basisP_def]) (by simp [basisP_def]) xs]
    simp [basisP_def]
  have h3_2 : multisymplecticForm (k + 1) N (Matrix.vecCons (fderiv ℝ X z (basisP j ν))
      (Matrix.vecCons (basisP j μ) (Matrix.vecCons (basisQ j) xs))) =
      -fderiv ℝ (fun y ↦ extX (X y) ν) z (basisP j ν) *
        dnxSubSubForm (m := k) (N := N) μ ν xs := by
    rw [multisymplecticForm_tuple3 _ (by simp [basisP_def]) (by simp [basisQ_def]) xs]
    rw [Finset.sum_eq_single j (fun i _ hi ↦ Finset.sum_eq_zero fun α _ ↦
        Finset.sum_eq_zero fun β _ ↦ by simp [basisQ_def, basisP_def, hi.symm])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    rw [Finset.sum_eq_single μ (fun α _ hα ↦ Finset.sum_eq_zero fun β _ ↦ by
        simp [basisQ_def, basisP_def, hα.symm])
      (fun hμ ↦ absurd (Finset.mem_univ μ) hμ)]
    rw [Finset.sum_eq_single ν (fun β _ hβ ↦ by
        rw [hxs_val μ β]; simp [hμν, hβ])
      (fun hν ↦ absurd (Finset.mem_univ ν) hν)]
    rw [fderiv_extX_apply hXz]
    simp [basisQ_def, basisP_def]
  rw [h3_0, h3_1, h3_2, sub_zero, dnxSubSubForm_antisymm ν μ, ContinuousAlternatingMap.neg_apply,
    hlink μ, hlink ν] at heval3
  have heq : 2 * fderiv ℝ (fun y ↦ extQ (X y) j) z (basisE (k + 2) N) *
      dnxSubSubForm (m := k) (N := N) μ ν xs = 0 := by
    calc 2 * fderiv ℝ (fun y ↦ extQ (X y) j) z (basisE (k + 2) N) *
          dnxSubSubForm (m := k) (N := N) μ ν xs
      _ = -(fderiv ℝ (fun y ↦ extQ (X y) j) z (basisE (k + 2) N) *
            -dnxSubSubForm (m := k) (N := N) μ ν xs +
          -fderiv ℝ (fun y ↦ extQ (X y) j) z (basisE (k + 2) N) *
            dnxSubSubForm (m := k) (N := N) μ ν xs) := by ring
      _ = -0 := congrArg Neg.neg heval3
      _ = 0 := neg_zero
  have hqe : fderiv ℝ (fun y ↦ extQ (X y) j) z (basisE (k + 2) N) = 0 := by
    have h20 : (2 : ℝ) * fderiv ℝ (fun y ↦ extQ (X y) j) z (basisE (k + 2) N) = 0 :=
      (mul_eq_zero.mp heq).resolve_right hxs_ne
    linarith
  refine ⟨hqe, ?_⟩
  rw [hlink ν, hqe]

/-- Complete `p_r^κ`-independence of `X^ν` (`2 ≤ n = k + 2`). -/
theorem multi_x_p_indep_of_loc {k N : ℕ}
    {U : Set (ExtendedMultiphaseCoord (k + 2) N)}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hloc : IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm (k + 1) N) U X)
    {z : ExtendedMultiphaseCoord (k + 2) N} (hz : z ∈ U)
    (ν : Fin (k + 2)) (r : Fin N) (κ : Fin (k + 2)) :
    fderiv ℝ (fun y ↦ extX (X y) ν) z (basisP r κ) = 0 := by
  by_cases hκν : κ = ν
  · subst hκν; exact (multi_q_e_and_x_p_diag_of_loc hU hX hloc hz r κ).2
  · exact multi_x_p_ne_indep_of_loc hU hX hloc hz r hκν

/-- Under `1 < N` and `2 ≤ n = k + 2`, locally multihamiltonian vector fields have `X^μ`
independent of configuration coordinates `q^r`. -/
theorem multi_x_q_indep_of_loc {k N : ℕ} (hN : 1 < N)
    {U : Set (ExtendedMultiphaseCoord (k + 2) N)}
    {X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N}
    (hU : IsOpen U) (hX : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (hloc : IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm (k + 1) N) U X)
    {z : ExtendedMultiphaseCoord (k + 2) N} (hz : z ∈ U)
    (μ : Fin (k + 2)) (r : Fin N) :
    fderiv ℝ (fun y ↦ extX (X y) μ) z (basisQ r) = 0 := by
  rw [isLocallyMultihamiltonianOn_iff] at hloc
  let i : Fin N := if r = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hir : i ≠ r := by
    dsimp only [i]; split_ifs with hr
    · subst hr; intro h; exact absurd (congrArg Fin.val h) (by norm_num)
    · exact Ne.symm hr
  let ν : Fin (k + 2) := if μ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hνμ : ν ≠ μ := by
    dsimp only [ν]; split_ifs with hμ
    · subst hμ; intro h; exact absurd (congrArg Fin.val h) (by norm_num)
    · exact Ne.symm hμ
  obtain ⟨xs, _, hxs_val, hxs_ne⟩ := dnxSubSubForm_complement_ne_zero (N := N) hνμ
  have hXz : DifferentiableAt ℝ X z :=
    (hX.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have heval := congrArg (fun φ ↦ φ (Matrix.vecCons (basisQ r)
    (Matrix.vecCons (basisQ i) (Matrix.vecCons (basisP i ν) xs)))) (hloc z hz)
  rw [extDeriv_tuple3_vert hXz (by simp [basisQ_def]) (by simp [basisQ_def])
    (by simp [basisP_def]) xs, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at heval
  have h0 : multisymplecticForm (k + 1) N (Matrix.vecCons (fderiv ℝ X z (basisQ r))
      (Matrix.vecCons (basisQ i) (Matrix.vecCons (basisP i ν) xs))) =
      fderiv ℝ (fun y ↦ extX (X y) μ) z (basisQ r) *
        dnxSubSubForm (m := k) (N := N) ν μ xs := by
    rw [multisymplecticForm_tuple3 _ (by simp [basisQ_def]) (by simp [basisP_def]) xs]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ Finset.sum_eq_zero fun α _ ↦
        Finset.sum_eq_zero fun β _ ↦ by simp [basisQ_def, basisP_def, hj.symm])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    rw [Finset.sum_eq_single ν (fun α _ hα ↦ Finset.sum_eq_zero fun β _ ↦ by
        simp [basisQ_def, basisP_def, hα.symm])
      (fun hν ↦ absurd (Finset.mem_univ ν) hν)]
    rw [Finset.sum_eq_single μ (fun β _ hβ ↦ by
        rw [hxs_val ν β]; simp [hνμ, hβ])
      (fun hμ ↦ absurd (Finset.mem_univ μ) hμ)]
    rw [fderiv_extX_apply hXz]
    simp [basisQ_def, basisP_def]
  have h1 : multisymplecticForm (k + 1) N (Matrix.vecCons (fderiv ℝ X z (basisQ i))
      (Matrix.vecCons (basisQ r) (Matrix.vecCons (basisP i ν) xs))) = 0 := by
    rw [multisymplecticForm_tuple3 _ (by simp [basisQ_def]) (by simp [basisP_def]) xs]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun α _ ↦
      Finset.sum_eq_zero fun β _ ↦ ?_
    by_cases hjr : j = r
    · subst hjr; simp [basisQ_def, basisP_def, hir.symm]
    · simp [basisQ_def, basisP_def, hjr]
  have h2 : multisymplecticForm (k + 1) N (Matrix.vecCons (fderiv ℝ X z (basisP i ν))
      (Matrix.vecCons (basisQ r) (Matrix.vecCons (basisQ i) xs))) = 0 := by
    rw [multisymplecticForm_tuple3 _ (by simp [basisQ_def]) (by simp [basisQ_def]) xs]
    simp [basisQ_def]
  rw [h0, h1, h2, sub_zero, add_zero, dnxSubSubForm_antisymm ν μ,
    ContinuousAlternatingMap.neg_apply, mul_neg, neg_eq_zero, mul_eq_zero] at heval
  have hxs_ne' : dnxSubSubForm (m := k) (N := N) μ ν xs ≠ 0 := by
    rw [dnxSubSubForm_antisymm μ ν]
    simp only [ContinuousAlternatingMap.neg_apply, neg_ne_zero]
    exact hxs_ne
  exact heval.resolve_right hxs_ne'

end

end Papers.arxiv_1010_0337
