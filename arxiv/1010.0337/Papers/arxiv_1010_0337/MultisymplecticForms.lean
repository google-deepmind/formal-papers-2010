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
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import TauCeti.Analysis.Normed.Module.Alternating.Wedge
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Uncurry

/-!
# Canonical Multisymplectic and Multicanonical Forms

Properties of the canonical multicanonical `(m + 1)`-form `θ` (Equation (5)) and multisymplectic
`(m + 2)`-form `ω` (Equation (3)) on `ExtendedMultiphaseCoord (m + 1) N` (`n = m + 1`):
- `extDeriv_multicanonicalForm` (`dθ = -ω`, Equation (4)), `extDeriv_multisymplecticForm`
  (`dω = 0`);
- `multisymplecticForm_nondegenerate` and `multisymplecticForm_horizontal`;
- `verticalSubspace`, `multilagrangianSubspace`, `multilagrangian_isotropic`,
  `isContMDiffDistribution_multilagrangianSubspace`, and
  `isInvolutiveDistribution_multilagrangianSubspace`;
- `multisymplecticSmoothForm`, `multicanonicalSmoothForm`, and
  `isMultisymplecticBundleForm_multisymplecticForm`;
- `interiorProduct_multisymplecticForm` (Equation (11)),
  `interiorProduct_multisymplecticForm_zero`, and
  `interiorProduct_multicanonicalForm` (Equation (12));
- `isLocallyMultihamiltonian_multisymplecticSmoothForm_iff`,
  `isGloballyMultihamiltonian_multisymplecticSmoothForm_iff`, and
  `isExactMultihamiltonian_multicanonicalSmoothForm_iff` over `Set.univ`.

## Source correspondence

- Section 2 (`main.tex`, lines 229–318): Equations (3)–(5), (11),
  (12), and multisymplectic fiber bundle axioms.
-/

namespace Papers.arxiv_1010_0337

open TauCeti ContinuousAlternatingMap
open scoped Manifold

public section

/-! ### Private Algebraic & Exterior Calculus Helpers -/

private noncomputable def dpCLM {n N : ℕ} (i : Fin N) (μ : Fin n) :
    ExtendedMultiphaseCoord n N →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N × Fin n ↦ ℝ) (i, μ)).comp
    ((ContinuousLinearMap.fst ℝ (Fin N × Fin n → ℝ) ℝ).comp
      ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) ((Fin N × Fin n → ℝ) × ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin N → ℝ) × (Fin N × Fin n → ℝ) × ℝ))))

private noncomputable def deCLM (n N : ℕ) : ExtendedMultiphaseCoord n N →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (Fin N × Fin n → ℝ) ℝ).comp
    ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) ((Fin N × Fin n → ℝ) × ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin N → ℝ) × (Fin N × Fin n → ℝ) × ℝ)))

private lemma dpCLM_apply {n N : ℕ} (i : Fin N) (μ : Fin n) (z : ExtendedMultiphaseCoord n N) :
    dpCLM i μ z = extP z (i, μ) := by simp [dpCLM]

private lemma deCLM_apply (n N : ℕ) (z : ExtendedMultiphaseCoord n N) :
    deCLM n N z = extE z := by simp [deCLM]

private lemma ofSubsingleton_dpCLM {n N : ℕ} (i : Fin N) (μ : Fin n) :
    ofSubsingleton ℝ (ExtendedMultiphaseCoord n N) ℝ (0 : Fin 1) (dpCLM i μ) = dpForm i μ := by
  ext v; simp [dpCLM]

private lemma ofSubsingleton_deCLM (n N : ℕ) :
    ofSubsingleton ℝ (ExtendedMultiphaseCoord n N) ℝ (0 : Fin 1) (deCLM n N) = deForm n N := by
  ext v; simp [deCLM]

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma extDeriv_clm_smul_const [FiniteDimensional ℝ E] {l : ℕ} (f : E →L[ℝ] ℝ)
    (α : E [⋀^Fin l]→L[ℝ] ℝ) (z : E) :
    extDeriv (fun y ↦ f y • α) z =
      reindexFin (Nat.add_comm 1 l) (wedge (ofSubsingleton ℝ E ℝ (0 : Fin 1) f) α) := by
  have hleib := TauCeti.extDeriv_function_smul (c := fun y ↦ f y) (ω := fun _ ↦ α)
    f.differentiableAt (differentiableAt_const α) (x := z)
  have hconst : extDeriv (fun _ : E ↦ α) z = 0 := by
    rw [ContinuousAlternatingMap.extDeriv_const]; rfl
  rw [hconst, smul_zero, zero_add, ContinuousLinearMap.fderiv] at hleib
  ext w; change extDeriv ((fun y ↦ f y) • (fun _ ↦ α)) z w = _
  rw [hleib, alternatizeUncurryFin_smulRight_apply, reindexFin_apply, wedge_def,
    pairedWedge_apply, pairedWedge_apply]; simp

private lemma extDeriv_fun_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {ι : Type*} (s : Finset ι) (g : ι → E → E [⋀^Fin n]→L[ℝ] F) (z : E)
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) z) :
    extDeriv (fun y ↦ ∑ i ∈ s, g i y) z = ∑ i ∈ s, extDeriv (g i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [ContinuousAlternatingMap.extDeriv_const]; rfl
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hsum : (fun y ↦ g a y + ∑ i ∈ s, g i y) = g a + fun y ↦ ∑ i ∈ s, g i y := rfl
    rw [hsum, extDeriv_add (hg a (Finset.mem_insert_self a s))
      (DifferentiableAt.fun_sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma reindexFin_rfl [FiniteDimensional ℝ E] {a : ℕ} (h : a = a)
    (α : E [⋀^Fin a]→L[ℝ] ℝ) : reindexFin h α = α := by ext v; simp [reindexFin_apply]

private lemma reindexFin_sub [FiniteDimensional ℝ E] {a b : ℕ} (h : a = b)
    (α β : E [⋀^Fin a]→L[ℝ] ℝ) :
    reindexFin h (α - β) = reindexFin h α - reindexFin h β := by ext v; simp [reindexFin_apply]

private lemma reindexFin_smul [FiniteDimensional ℝ E] {a b : ℕ} (h : a = b) (c : ℝ)
    (α : E [⋀^Fin a]→L[ℝ] ℝ) :
    reindexFin h (c • α) = c • reindexFin h α := by ext v; simp [reindexFin_apply]

private lemma reindexFin_sum [FiniteDimensional ℝ E] {a b : ℕ} (h : a = b) {ι : Type*}
    (s : Finset ι) (f : ι → E [⋀^Fin a]→L[ℝ] ℝ) :
    reindexFin h (∑ i ∈ s, f i) = ∑ i ∈ s, reindexFin h (f i) := by ext v; simp [reindexFin_apply]

private lemma wedge_reindex_right_apply [FiniteDimensional ℝ E] {k a b : ℕ} (h : a = b)
    (φ : E [⋀^Fin k]→L[ℝ] ℝ) (ψ : E [⋀^Fin a]→L[ℝ] ℝ) (w : Fin (k + b) → E) :
    wedge φ (reindexFin h ψ) w = wedge φ ψ (w ∘ Fin.cast (congrArg (k + ·) h)) := by
  subst h; rw [reindexFin_rfl]; rfl

private lemma reindex_wedge_reindex_right [FiniteDimensional ℝ E] {k a b c : ℕ} (h1 : a = b)
    (h2 : k + b = c) (h3 : k + a = c) (φ : E [⋀^Fin k]→L[ℝ] ℝ) (ψ : E [⋀^Fin a]→L[ℝ] ℝ) :
    reindexFin h2 (wedge φ (reindexFin h1 ψ)) = reindexFin h3 (wedge φ ψ) := by
  ext w; rw [reindexFin_apply, reindexFin_apply, wedge_reindex_right_apply]; congr 1

private lemma wedge_one_wedge_one_anticomm [FiniteDimensional ℝ E] {m : ℕ}
    (α β : E [⋀^Fin 1]→L[ℝ] ℝ) (γ : E [⋀^Fin m]→L[ℝ] ℝ) :
    reindexFin (Nat.add_comm 1 (m + 1))
        (wedge α (reindexFin (Nat.add_comm 1 m) (wedge β γ))) =
      -reindexFin (show 1 + (1 + m) = m + 2 by omega) (wedge β (wedge α γ)) := by
  have hab : wedge α β = -wedge β α := by
    ext u; rw [ContinuousAlternatingMap.neg_apply, wedge_comm α β u]; simp
  ext w
  let u : Fin (1 + 1 + m) → E := w ∘ finCongr (show 1 + 1 + m = m + 2 by omega)
  have hu1 : (w ∘ finCongr (Nat.add_comm 1 (m + 1))) ∘
      Fin.cast (congrArg (1 + ·) (Nat.add_comm 1 m)) =
      u ∘ Fin.cast (Nat.add_assoc 1 1 m).symm := by ext i; simp [u]
  have hu2 : u ∘ Fin.cast (Nat.add_assoc 1 1 m).symm =
      w ∘ finCongr (show 1 + (1 + m) = m + 2 by omega) := by ext i; simp [u]
  rw [reindexFin_apply, wedge_reindex_right_apply, hu1, ← wedge_assoc α β γ u, hab,
    ← neg_one_smul ℝ (wedge β α), wedge_smul_left, ContinuousAlternatingMap.smul_apply,
    neg_one_smul, wedge_assoc β α γ u, hu2,
    ← reindexFin_apply (show 1 + (1 + m) = m + 2 by omega), ← ContinuousAlternatingMap.neg_apply]

end Helpers

/-! ### Exterior Derivatives of the Canonical Forms (Equation (4)) -/

/-- The exterior derivative of the canonical multicanonical form `θ` equals `-ω`
(Equation (4)). -/
theorem extDeriv_multicanonicalForm {m N : ℕ} (z : ExtendedMultiphaseCoord (m + 1) N) :
    extDeriv multicanonicalForm z = -multisymplecticForm m N := by
  have hθ : multicanonicalForm = fun y : ExtendedMultiphaseCoord (m + 1) N ↦
      (∑ i : Fin N, ∑ μ : Fin (m + 1), dpCLM i μ y •
        reindexFin (Nat.add_comm 1 m) (wedge (dqForm i) (dnxSubForm μ))) +
      deCLM (m + 1) N y • dnxForm (m + 1) N := by
    ext y w; rw [multicanonicalForm_def]; simp [dpCLM_apply, deCLM_apply]
  have hdiff : ∀ i : Fin N, DifferentiableAt ℝ (fun y : ExtendedMultiphaseCoord (m + 1) N ↦
      ∑ μ : Fin (m + 1), dpCLM i μ y •
        reindexFin (Nat.add_comm 1 m) (wedge (dqForm i) (dnxSubForm μ))) z := fun i ↦
    DifferentiableAt.fun_sum fun μ _ ↦ (dpCLM i μ).differentiableAt.smul_const _
  have hinner : ∀ i : Fin N, extDeriv (fun y ↦ ∑ μ : Fin (m + 1), dpCLM i μ y •
      reindexFin (Nat.add_comm 1 m) (wedge (dqForm i) (dnxSubForm μ))) z =
      ∑ μ : Fin (m + 1), extDeriv (fun y ↦ dpCLM i μ y •
        reindexFin (Nat.add_comm 1 m) (wedge (dqForm i) (dnxSubForm μ))) z := fun i ↦
    extDeriv_fun_sum Finset.univ _ z fun μ _ ↦ (dpCLM i μ).differentiableAt.smul_const _
  rw [hθ]
  change extDeriv ((fun y ↦ ∑ i : Fin N, ∑ μ : Fin (m + 1), dpCLM i μ y •
      reindexFin (Nat.add_comm 1 m) (wedge (dqForm i) (dnxSubForm μ))) +
      fun y ↦ deCLM (m + 1) N y • dnxForm (m + 1) N) z = _
  rw [extDeriv_add (DifferentiableAt.fun_sum fun i _ ↦ hdiff i)
      ((deCLM (m + 1) N).differentiableAt.smul_const _),
    extDeriv_fun_sum Finset.univ _ z fun i _ ↦ hdiff i]
  simp_rw [hinner, extDeriv_clm_smul_const, ofSubsingleton_dpCLM, ofSubsingleton_deCLM,
    wedge_one_wedge_one_anticomm]
  rw [multisymplecticForm_def]
  simp only [Finset.sum_neg_distrib]; abel

/-- The canonical multisymplectic form `ω` is closed (`dω = 0`). -/
theorem extDeriv_multisymplecticForm {m N : ℕ} (z : ExtendedMultiphaseCoord (m + 1) N) :
    extDeriv (fun _ : ExtendedMultiphaseCoord (m + 1) N ↦ multisymplecticForm m N) z = 0 := by
  rw [ContinuousAlternatingMap.extDeriv_const]; rfl

/-! ### Coordinate Exterior Calculus & Contraction Helpers -/

section CurryHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma curryLeft_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (f g : E [⋀^Fin (n + 1)]→L[ℝ] F) (v : E) :
    (f - g).curryLeft v = f.curryLeft v - g.curryLeft v :=
  DFunLike.congr_fun ((curryLeftLI (𝕜 := ℝ) (E := E) (F := F) (n := n)).map_sub f g) v

private lemma curryLeft_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {ι : Type*} (s : Finset ι) (f : ι → E [⋀^Fin (n + 1)]→L[ℝ] F) (v : E) :
    (∑ i ∈ s, f i).curryLeft v = ∑ i ∈ s, (f i).curryLeft v :=
  (DFunLike.congr_fun
    (_root_.map_sum (curryLeftLI (𝕜 := ℝ) (E := E) (F := F) (n := n)).toLinearMap f s) v).trans
    (by simp)

private lemma wedge_sub_right {k l : ℕ} (α : E [⋀^Fin k]→L[ℝ] ℝ)
    (β γ : E [⋀^Fin l]→L[ℝ] ℝ) : wedge α (β - γ) = wedge α β - wedge α γ := by
  rw [sub_eq_add_neg, wedge_add_right, ← neg_one_smul ℝ γ, wedge_smul_right,
    neg_one_smul ℝ (wedge α γ), sub_eq_add_neg]

private lemma wedge_sum_right {k l : ℕ} {ι : Type*} (s : Finset ι) (α : E [⋀^Fin k]→L[ℝ] ℝ)
    (f : ι → E [⋀^Fin l]→L[ℝ] ℝ) : wedge α (∑ i ∈ s, f i) = ∑ i ∈ s, wedge α (f i) := by
  rw [wedge_def]; simpa only [← wedge_def] using
    pairedWedge_sum_right (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      s α f

private lemma curryLeft_reindexFin [FiniteDimensional ℝ E] {a b : ℕ} (h : a = b)
    (hl : a + 1 = b + 1) (α : E [⋀^Fin (a + 1)]→L[ℝ] ℝ) (v : E) :
    (reindexFin hl α).curryLeft v = reindexFin h (α.curryLeft v) := by
  ext w; simp only [curryLeft_apply_apply, reindexFin_apply]
  congr 1; ext i; cases i using Fin.cases <;> simp

private lemma curryLeft_reindexFin_wedge_one [FiniteDimensional ℝ E] {a l n : ℕ} (hl : a = l + 1)
    (h : 1 + a = n + 1) (α : E [⋀^Fin 1]→L[ℝ] ℝ) (ψ : E [⋀^Fin a]→L[ℝ] ℝ) (v : E) :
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

end CurryHelpers

private lemma dnxForm_eq_zero_of_exists_fst_eq_zero {n N : ℕ}
    (w : Fin n → ExtendedMultiphaseCoord n N) (h : ∃ k : Fin n, (w k).1 = 0) :
    dnxForm n N w = 0 := by
  obtain ⟨k, hk⟩ := h; rw [dnxForm_apply]
  exact Matrix.det_eq_zero_of_row_eq_zero k fun j ↦ by simp [hk]

private lemma dnxSubForm_eq_zero_of_exists_fst_eq_zero {m N : ℕ} (μ : Fin (m + 1))
    (w : Fin m → ExtendedMultiphaseCoord (m + 1) N) (h : ∃ k : Fin m, (w k).1 = 0) :
    dnxSubForm μ w = 0 := by
  obtain ⟨k, hk⟩ := h; rw [dnxSubForm_apply, dnxForm_apply]
  exact Matrix.det_eq_zero_of_row_eq_zero k.succ fun j ↦ by simp [hk]

private lemma split_extX_add {n N : ℕ} (v : ExtendedMultiphaseCoord n N) :
    v = (∑ μ : Fin n, extX v μ • basisX μ) + (0, v.2) := by
  ext μ <;> simp [basisX_def, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

/-- Evaluating `d^n x` on `(∂/∂x^0, ..., ∂/∂x^{n-1})` yields `1`. -/
theorem dnxForm_basisX_id (n N : ℕ) : dnxForm n N basisX = 1 := by
  rw [dnxForm_apply]
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ (basisX (N := N) i).1 j
  have hmat : A = 1 := by ext i j; simp [A, Matrix.one_apply, Pi.single_apply, eq_comm]
  change Matrix.det A = 1; rw [hmat, Matrix.det_one]

/-- Evaluating `d^n x_μ` on `(∂/∂x^ν)_{ν ≠ μ}` yields `(-1)^μ`. -/
theorem dnxSubForm_basisX_succAbove {m N : ℕ} (μ : Fin (m + 1)) :
    dnxSubForm μ (fun j : Fin m ↦ basisX (N := N) (μ.succAbove j)) = (-1 : ℝ) ^ (μ : ℕ) := by
  rw [dnxSubForm_apply, dnxForm_apply]
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun i j ↦
    (Matrix.vecCons (basisX (N := N) μ) (fun j ↦ basisX (N := N) (μ.succAbove j)) i).1 j
  change Matrix.det A = (-1 : ℝ) ^ (μ : ℕ); rw [Matrix.det_succ_row_zero]
  have hsub : A.submatrix Fin.succ μ.succAbove = 1 := by
    ext i k; dsimp [A, Matrix.submatrix]
    simp [Matrix.one_apply, Pi.single_apply, Fin.succAbove_right_injective.eq_iff, eq_comm]
  have h0 : ∀ j : Fin (m + 1), A 0 j = if j = μ then 1 else 0 := fun j ↦ by
    simp [A, Pi.single_apply]
  simp_rw [h0]; simp [hsub]

/-- Evaluating `d^n x_ν` on `(∂/∂x^λ)_{λ ≠ μ}` vanishes whenever `ν ≠ μ`. -/
theorem dnxSubForm_basisX_succAbove_of_ne {m N : ℕ} {μ ν : Fin (m + 1)} (h : ν ≠ μ) :
    dnxSubForm ν (fun j : Fin m ↦ basisX (N := N) (μ.succAbove j)) = 0 := by
  rw [dnxSubForm_apply, dnxForm_apply]
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h
  refine Matrix.det_zero_of_row_eq (Fin.succ_ne_zero k).symm (funext fun j ↦ ?_); simp [hk]

/-- Contracting `d^n x` with `v` expands as `i_v d^n x = v^μ d^n x_μ`. -/
theorem dnxForm_curryLeft {m N : ℕ} (v : ExtendedMultiphaseCoord (m + 1) N) :
    (dnxForm (m + 1) N).curryLeft v = ∑ μ : Fin (m + 1), extX v μ • dnxSubForm μ := by
  have hzero : (dnxForm (m + 1) N).curryLeft (0, v.2) = 0 := by
    ext w; rw [curryLeft_apply_apply]; exact dnxForm_eq_zero_of_exists_fst_eq_zero _ ⟨0, rfl⟩
  conv_lhs => rw [split_extX_add v]
  simp only [map_add, _root_.map_sum, map_smul, hzero, add_zero, dnxSubForm_def]

/-- Contracting `d^n x_μ` (`n = k + 2`) with `v` expands as `i_v d^n x_μ = v^ν d^n x_{μν}`. -/
theorem dnxSubForm_curryLeft {k N : ℕ} (μ : Fin (k + 2))
    (v : ExtendedMultiphaseCoord (k + 2) N) :
    (dnxSubForm (m := k + 1) (N := N) μ).curryLeft v =
      ∑ ν : Fin (k + 2), extX v ν • dnxSubSubForm (m := k) μ ν := by
  have hzero : (dnxSubForm (m := k + 1) (N := N) μ).curryLeft (0, v.2) = 0 := by
    ext w; rw [curryLeft_apply_apply]; exact dnxSubForm_eq_zero_of_exists_fst_eq_zero μ _ ⟨0, rfl⟩
  conv_lhs => rw [split_extX_add v]
  simp only [map_add, _root_.map_sum, map_smul, hzero, add_zero, dnxSubSubForm_def]

/-- The twice-contracted base volume form `d^n x_{μν}` is antisymmetric in `(μ, ν)`. -/
theorem dnxSubSubForm_antisymm {m N : ℕ} (μ ν : Fin (m + 2)) :
    dnxSubSubForm (m := m) (N := N) μ ν = -dnxSubSubForm ν μ := by
  ext w; simp only [dnxSubSubForm_apply, dnxSubForm_apply, ContinuousAlternatingMap.neg_apply]
  simpa [Matrix.cons_cons_comp_swap_zero_one] using
    (dnxForm (m + 2) N).map_swap (Matrix.vecCons (basisX ν) (Matrix.vecCons (basisX μ) w))
      (i := 0) (j := 1) Fin.zero_ne_one

/-- The twice-contracted base volume form `d^n x_{μμ}` vanishes. -/
theorem dnxSubSubForm_self {m N : ℕ} (μ : Fin (m + 2)) :
    dnxSubSubForm (m := m) (N := N) μ μ = 0 := by
  ext w
  simp only [dnxSubSubForm_apply, dnxSubForm_apply, ContinuousAlternatingMap.coe_zero,
    Pi.zero_apply]
  exact (dnxForm (m + 2) N).map_eq_zero_of_eq _ (by simp) Fin.zero_ne_one

private lemma dnxSubForm_zero_eq_const (N : ℕ) :
    dnxSubForm (m := 0) (N := N) 0 =
      constOfIsEmpty ℝ (ExtendedMultiphaseCoord 1 N) (Fin 0) 1 := by
  ext w; rw [dnxSubForm_apply, dnxForm_apply]
  let A : Matrix (Fin 1) (Fin 1) ℝ := fun i j ↦ (Matrix.vecCons (basisX (N := N) 0) w i).1 j
  change Matrix.det A = _; rw [Matrix.det_fin_one]; simp [A]

private lemma curryLeft_wedge_one_dnx {m N : ℕ}
    (α : ExtendedMultiphaseCoord (m + 1) N [⋀^Fin 1]→L[ℝ] ℝ)
    (u : ExtendedMultiphaseCoord (m + 1) N) :
    (reindexFin (Nat.add_comm 1 (m + 1)) (wedge α (dnxForm (m + 1) N))).curryLeft u =
      α ![u] • dnxForm (m + 1) N -
        ∑ μ : Fin (m + 1), extX u μ • reindexFin (Nat.add_comm 1 m) (wedge α (dnxSubForm μ)) := by
  rw [curryLeft_reindexFin_wedge_one rfl (Nat.add_comm 1 (m + 1)), reindexFin_rfl,
    dnxForm_curryLeft, wedge_sum_right, reindexFin_sum]
  congr 1; refine Finset.sum_congr rfl fun μ _ ↦ ?_; rw [wedge_smul_right, reindexFin_smul]

private lemma curryLeft_wedge_one_dnxSub {k N : ℕ}
    (α : ExtendedMultiphaseCoord (k + 2) N [⋀^Fin 1]→L[ℝ] ℝ)
    (μ : Fin (k + 2)) (u : ExtendedMultiphaseCoord (k + 2) N) :
    (reindexFin (Nat.add_comm 1 (k + 1)) (wedge α (dnxSubForm μ))).curryLeft u =
      α ![u] • dnxSubForm μ - ∑ ν : Fin (k + 2), extX u ν •
        reindexFin (Nat.add_comm 1 k) (wedge α (dnxSubSubForm (m := k) μ ν)) := by
  rw [curryLeft_reindexFin_wedge_one rfl (Nat.add_comm 1 (k + 1)), reindexFin_rfl,
    dnxSubForm_curryLeft, wedge_sum_right, reindexFin_sum]
  congr 1; refine Finset.sum_congr rfl fun ν _ ↦ ?_; rw [wedge_smul_right, reindexFin_smul]

private lemma curryLeft_reindexFin_wedge_dp_dnxSub {m N : ℕ} (i : Fin N) (μ : Fin (m + 1))
    {u : ExtendedMultiphaseCoord (m + 1) N} (huX : u.1 = 0) :
    (reindexFin (Nat.add_comm 1 m) (wedge (dpForm i μ) (dnxSubForm μ))).curryLeft u =
      extP u (i, μ) • dnxSubForm μ := by
  cases m with
  | zero =>
    rw [Fin.eq_zero μ]; ext w
    rw [curryLeft_apply_apply, reindexFin_apply, wedge_def, pairedWedge_apply_zero_right,
      dnxSubForm_zero_eq_const]; simp [extP_apply]
  | succ k => rw [curryLeft_wedge_one_dnxSub]; simp [huX]

private lemma multisymplecticForm_curryLeft_of_fst_eq_zero {m N : ℕ}
    {u : ExtendedMultiphaseCoord (m + 1) N} (huX : u.1 = 0) :
    (multisymplecticForm m N).curryLeft u =
      (∑ i : Fin N, ∑ μ : Fin (m + 1),
        (extQ u i • reindexFin (Nat.add_comm 1 m) (wedge (dpForm i μ) (dnxSubForm μ)) -
          extP u (i, μ) • reindexFin (Nat.add_comm 1 m) (wedge (dqForm i) (dnxSubForm μ)))) -
      extE u • dnxForm (m + 1) N := by
  rw [multisymplecticForm_def, curryLeft_sub, curryLeft_sum]
  have h1 : ∀ i : Fin N, (∑ μ : Fin (m + 1),
      reindexFin (show 1 + (1 + m) = m + 2 by omega)
        (wedge (dqForm i) (wedge (dpForm i μ) (dnxSubForm μ)))).curryLeft u =
      ∑ μ : Fin (m + 1),
        (extQ u i • reindexFin (Nat.add_comm 1 m) (wedge (dpForm i μ) (dnxSubForm μ)) -
          extP u (i, μ) • reindexFin (Nat.add_comm 1 m) (wedge (dqForm i) (dnxSubForm μ))) := by
    intro i; rw [curryLeft_sum]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [curryLeft_reindexFin_wedge_one (Nat.add_comm 1 m)
        (show 1 + (1 + m) = (m + 1) + 1 by omega),
      curryLeft_reindexFin_wedge_dp_dnxSub i μ huX]
    simp [wedge_smul_right, reindexFin_smul]
  have h2 : (reindexFin (Nat.add_comm 1 (m + 1))
      (wedge (deForm (m + 1) N) (dnxForm (m + 1) N))).curryLeft u =
      extE u • dnxForm (m + 1) N := by rw [curryLeft_wedge_one_dnx]; simp [huX]
  simp_rw [h1, h2]

/-! ### Nondegeneracy and `(n - 1)`-Horizontality -/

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

/-- The canonical multisymplectic `(m + 2)`-form `ω` is non-degenerate (`i_v ω = 0 → v = 0`). -/
theorem multisymplecticForm_nondegenerate {m N : ℕ} (v : ExtendedMultiphaseCoord (m + 1) N)
    (hv : (multisymplecticForm m N).toAlternatingMap.curryLeft v = 0) : v = 0 := by
  have hcon : ∀ w : Fin (m + 1) → ExtendedMultiphaseCoord (m + 1) N,
      multisymplecticForm m N (Matrix.vecCons v w) = 0 := fun w ↦ by
    simpa [AlternatingMap.curryLeft_apply_apply] using DFunLike.congr_fun hv w
  have hvE : v.2.2.2 = 0 := by
    have h0 := hcon (fun μ ↦ basisX μ); rw [multisymplecticForm_apply] at h0
    have hzero : ∀ (α : ExtendedMultiphaseCoord (m + 1) N [⋀^Fin 1]→L[ℝ] ℝ) {a}
        (ψ : ExtendedMultiphaseCoord (m + 1) N [⋀^Fin a]→L[ℝ] ℝ) (h : 1 + a = m + 1),
        (∀ ν : Fin (m + 1), α ![basisX ν] = 0) →
        reindexFin h (wedge α ψ) (fun ν ↦ basisX ν) = 0 := fun α {a} ψ h hα ↦ by
      rw [reindexFin_apply, wedge_def]
      exact pairedWedge_apply_eq_zero_of_forall _ _ _ _ _ fun ν ↦ hα _
    have hsum : ∀ (i : Fin N) (μ : Fin (m + 1)),
        wedge (dqForm i) (wedge (dpForm i μ) (dnxSubForm μ))
          ((Matrix.vecCons v fun ν ↦ basisX ν) ∘
            finCongr (show 1 + (1 + m) = m + 2 by omega)) = 0 := fun i μ ↦ by
      rw [← reindexFin_apply (show 1 + (1 + m) = m + 2 by omega), ← curryLeft_apply_apply,
        curryLeft_reindexFin_wedge_one (Nat.add_comm 1 m)
          (show 1 + (1 + m) = (m + 1) + 1 by omega),
        ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
        hzero (dpForm i μ) (dnxSubForm μ) _ (fun _ ↦ by simp),
        hzero (dqForm i) _ _ (fun _ ↦ by simp), smul_zero, sub_zero]
    have hde : wedge (deForm (m + 1) N) (dnxForm (m + 1) N)
        ((Matrix.vecCons v fun ν ↦ basisX ν) ∘ finCongr (Nat.add_comm 1 (m + 1))) = v.2.2.2 := by
      rw [← reindexFin_apply (Nat.add_comm 1 (m + 1)),
        reindexFin_wedge_one_vecCons_of_forall _ _ _ _ fun _ ↦ by simp,
        dnxForm_basisX_id, mul_one]; simp
    simp only [hsum, Finset.sum_const_zero, zero_sub, neg_eq_zero, hde] at h0; exact h0
  have hvX : v.1 = 0 := by
    ext μ
    have h0 := hcon (Matrix.vecCons (basisE (m + 1) N) fun j : Fin m ↦ basisX (μ.succAbove j))
    rw [multisymplecticForm_swap_zero_one, neg_eq_zero, ← curryLeft_apply_apply,
      multisymplecticForm_curryLeft_of_fst_eq_zero (by simp [basisE_def])] at h0
    simp only [basisE_def, extQ_apply, extP_apply, extE_apply, Pi.zero_apply, zero_smul, sub_zero,
      Finset.sum_const_zero, zero_sub, one_smul, ContinuousAlternatingMap.neg_apply,
      neg_eq_zero, ← curryLeft_apply_apply] at h0
    rw [dnxForm_curryLeft, ContinuousAlternatingMap.sum_apply] at h0
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h0
    rw [Finset.sum_eq_single μ (fun ν _ hν ↦ by rw [dnxSubForm_basisX_succAbove_of_ne hν, mul_zero])
      (fun hμ ↦ absurd (Finset.mem_univ μ) hμ), dnxSubForm_basisX_succAbove, extX_apply,
      mul_eq_zero] at h0
    exact h0.resolve_right (pow_ne_zero _ (by norm_num))
  have hvQ : v.2.1 = 0 := by
    ext i
    have h0 := hcon (Matrix.vecCons (basisP i (0 : Fin (m + 1)))
      fun j : Fin m ↦ basisX ((0 : Fin (m + 1)).succAbove j))
    rw [multisymplecticForm_swap_zero_one, neg_eq_zero, ← curryLeft_apply_apply,
      multisymplecticForm_curryLeft_of_fst_eq_zero (by simp [basisP_def])] at h0
    simp only [basisP_def, extQ_apply, extP_apply, extE_apply, Pi.zero_apply, zero_smul, zero_sub,
      sub_zero, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, Finset.sum_neg_distrib, ContinuousAlternatingMap.neg_apply, neg_eq_zero] at h0
    rw [Finset.sum_eq_single i (fun x _ hx ↦ Finset.sum_eq_zero fun a _ ↦ by simp [hx])
        (fun hi ↦ absurd (Finset.mem_univ i) hi),
      Finset.sum_eq_single (0 : Fin (m + 1)) (fun a _ ha ↦ by simp [ha])
        (fun ha ↦ absurd (Finset.mem_univ _) ha),
      Pi.single_eq_same, one_mul,
      reindexFin_wedge_one_vecCons_of_forall _ _ _ _ fun _ ↦ by simp,
      dnxSubForm_basisX_succAbove] at h0
    simpa using h0
  have hvP : v.2.2.1 = 0 := by
    ext ⟨i, μ⟩
    have h0 := hcon (Matrix.vecCons (basisQ (n := m + 1) i)
      fun j : Fin m ↦ basisX (μ.succAbove j))
    rw [multisymplecticForm_swap_zero_one, neg_eq_zero, ← curryLeft_apply_apply,
      multisymplecticForm_curryLeft_of_fst_eq_zero (by simp [basisQ_def])] at h0
    simp only [basisQ_def, extQ_apply, extP_apply, extE_apply, Pi.zero_apply, zero_smul, sub_zero,
      ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h0
    rw [Finset.sum_eq_single i (fun x _ hx ↦ Finset.sum_eq_zero fun ν _ ↦ by simp [hx])
        (fun hi ↦ absurd (Finset.mem_univ i) hi),
      Finset.sum_eq_single μ (fun ν _ hν ↦ by
        rw [reindexFin_wedge_one_vecCons_of_forall _ _ _ _ fun _ ↦ by simp,
          dnxSubForm_basisX_succAbove_of_ne hν, mul_zero, mul_zero])
        (fun hμ ↦ absurd (Finset.mem_univ μ) hμ),
      Pi.single_eq_same, one_mul,
      reindexFin_wedge_one_vecCons_of_forall _ _ _ _ fun _ ↦ by simp,
      dnxSubForm_basisX_succAbove, dpForm_apply, Matrix.cons_val_zero, mul_eq_zero] at h0
    exact h0.resolve_right (pow_ne_zero _ (by norm_num))
  ext <;> simp [hvX, hvQ, hvP, hvE]

private lemma exists_natAdd_one_perm_eq {k : ℕ} (σ : Equiv.Perm (Fin (1 + k)))
    {x : Fin (1 + k)} (hx : x ≠ σ 0) : ∃ b : Fin k, σ (Fin.natAdd 1 b) = x := by
  have h0 : (σ.symm x).val ≠ 0 := fun h ↦
    hx (by rw [← Equiv.apply_symm_apply σ x]; congr 1; exact Fin.ext h)
  refine ⟨⟨(σ.symm x).val - 1, by have := (σ.symm x).isLt; omega⟩, ?_⟩
  have hinj : Fin.natAdd 1 ⟨(σ.symm x).val - 1, by have := (σ.symm x).isLt; omega⟩ =
      σ.symm x := Fin.ext (by simp; omega)
  rw [hinj, Equiv.apply_symm_apply]

private lemma wedge_one_dnxSubForm_eq_zero_of_two_fst {m N : ℕ}
    (α : ExtendedMultiphaseCoord (m + 1) N [⋀^Fin 1]→L[ℝ] ℝ) (μ : Fin (m + 1))
    (u : Fin (1 + m) → ExtendedMultiphaseCoord (m + 1) N)
    {a b : Fin (1 + m)} (hab : a ≠ b) (ha : (u a).1 = 0) (hb : (u b).1 = 0) :
    wedge α (dnxSubForm μ) u = 0 := by
  classical
  rw [wedge_def, pairedWedge_apply]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ ↦ ?_)
  have hmem : ∃ c : Fin m, (u (σ (Fin.natAdd 1 c))).1 = 0 := by
    by_cases hσ : σ 0 = a
    · obtain ⟨c, hc⟩ := exists_natAdd_one_perm_eq σ (fun h ↦ hab (hσ.symm.trans h.symm))
      exact ⟨c, by rw [hc]; exact hb⟩
    · obtain ⟨c, hc⟩ := exists_natAdd_one_perm_eq σ (Ne.symm hσ)
      exact ⟨c, by rw [hc]; exact ha⟩
  simp [ContinuousLinearMap.mul_apply', dnxSubForm_eq_zero_of_exists_fst_eq_zero μ _ hmem]

/-- The canonical multisymplectic `(m + 2)`-form `ω` is `(n - 1)`-horizontal (`n = m + 1`):
it vanishes whenever three of its argument vectors are vertical (`v.1 = 0`). -/
theorem multisymplecticForm_horizontal {m N : ℕ}
    (v : Fin (m + 2) → ExtendedMultiphaseCoord (m + 1) N)
    (s : Finset (Fin (m + 2))) (hs : s.card = 3) (hvert : ∀ j ∈ s, (v j).1 = 0) :
    multisymplecticForm m N v = 0 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs
  let τ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 a
  have hperm := (multisymplecticForm m N).toAlternatingMap.map_perm v τ
  have hva : ((v ∘ τ) 0).1 = 0 := by simp [τ, hvert a (by simp)]
  obtain ⟨k₁, hk₁⟩ := Fin.exists_succ_eq.mpr
    (fun h ↦ hab (by simpa [τ] using (congrArg τ h).symm) : τ b ≠ 0)
  obtain ⟨k₂, hk₂⟩ := Fin.exists_succ_eq.mpr
    (fun h ↦ hac (by simpa [τ] using (congrArg τ h).symm) : τ c ≠ 0)
  let w : Fin (m + 1) → ExtendedMultiphaseCoord (m + 1) N := Fin.tail (v ∘ τ)
  have hvcons : v ∘ τ = Matrix.vecCons ((v ∘ τ) 0) w := funext fun i ↦ by
    cases i using Fin.cases <;> rfl
  have hw1 : (w k₁).1 = 0 := by
    have h : w k₁ = v b := by dsimp [w, Fin.tail]; rw [hk₁]; simp [τ]
    rw [h]; exact hvert b (by simp)
  have hw2 : (w k₂).1 = 0 := by
    have h : w k₂ = v c := by dsimp [w, Fin.tail]; rw [hk₂]; simp [τ]
    rw [h]; exact hvert c (by simp)
  let c₁ := (finCongr (Nat.add_comm 1 m)).symm k₁
  let c₂ := (finCongr (Nat.add_comm 1 m)).symm k₂
  have hc12 : c₁ ≠ c₂ := (finCongr (Nat.add_comm 1 m)).symm.injective.ne
    (fun h ↦ τ.injective.ne hbc (by rw [← hk₁, ← hk₂, h]))
  have h0 : multisymplecticForm m N (v ∘ τ) = 0 := by
    rw [hvcons, ← curryLeft_apply_apply, multisymplecticForm_curryLeft_of_fst_eq_zero hva]
    simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, reindexFin_apply]
    have hw : ∀ (α : ExtendedMultiphaseCoord (m + 1) N [⋀^Fin 1]→L[ℝ] ℝ) (μ : Fin (m + 1)),
        wedge α (dnxSubForm μ) (w ∘ finCongr (Nat.add_comm 1 m)) = 0 := fun α μ ↦
      wedge_one_dnxSubForm_eq_zero_of_two_fst α μ _ hc12 (by simpa [c₁] using hw1)
        (by simpa [c₂] using hw2)
    simp [hw, dnxForm_eq_zero_of_exists_fst_eq_zero w ⟨k₁, hw1⟩]
  calc multisymplecticForm m N v
      = Equiv.Perm.sign τ • (Equiv.Perm.sign τ • multisymplecticForm m N v) := by
        rw [smul_smul, Int.units_mul_self, one_smul]
    _ = Equiv.Perm.sign τ • multisymplecticForm m N (v ∘ τ) := by
        rw [← ContinuousAlternatingMap.coe_toAlternatingMap, ← hperm]
    _ = 0 := by rw [h0, smul_zero]

/-! ### Vertical and Multilagrangian Subspaces and Distributions -/

/-- The vertical subspace `ker(dπ)` of `ExtendedMultiphaseCoord (m + 1) N` (`v.1 = 0`). -/
def verticalSubspace (m N : ℕ) : Submodule ℝ (ExtendedMultiphaseCoord (m + 1) N) where
  carrier := {v | v.1 = 0}
  add_mem' {u v} hu hv := by simp only [Set.mem_ofPred_eq] at hu hv ⊢; simp [hu, hv]
  zero_mem' := rfl
  smul_mem' c v hv := by simp only [Set.mem_ofPred_eq] at hv ⊢; simp [hv]

@[simp] theorem mem_verticalSubspace (m N : ℕ) (v : ExtendedMultiphaseCoord (m + 1) N) :
    v ∈ verticalSubspace m N ↔ v.1 = 0 := Iff.rfl

/-- The canonical multilagrangian subspace `L` (`v.1 = 0 ∧ v.2.1 = 0`). -/
def multilagrangianSubspace (m N : ℕ) : Submodule ℝ (ExtendedMultiphaseCoord (m + 1) N) where
  carrier := {v | v.1 = 0 ∧ v.2.1 = 0}
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq] at hu hv ⊢; exact ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c v hv := by
    simp only [Set.mem_ofPred_eq] at hv ⊢; exact ⟨by simp [hv.1], by simp [hv.2]⟩

@[simp] theorem mem_multilagrangianSubspace (m N : ℕ) (v : ExtendedMultiphaseCoord (m + 1) N) :
    v ∈ multilagrangianSubspace m N ↔ v.1 = 0 ∧ v.2.1 = 0 := Iff.rfl

theorem multilagrangianSubspace_le_verticalSubspace (m N : ℕ) :
    multilagrangianSubspace m N ≤ verticalSubspace m N := fun _ hv ↦ hv.1

/-- The dimension of `ExtendedMultiphaseCoord (m + 1) N` equals `(N + 1) * (m + 2)`. -/
theorem finrank_extendedMultiphaseCoord (m N : ℕ) :
    Module.finrank ℝ (ExtendedMultiphaseCoord (m + 1) N) = (N + 1) * (m + 2) := by
  change Module.finrank ℝ
    ((Fin (m + 1) → ℝ) × (Fin N → ℝ) × (Fin N × Fin (m + 1) → ℝ) × ℝ) = (N + 1) * (m + 2)
  simp only [Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
    Fintype.card_fin, Fintype.card_prod]; ring

/-- The vertical subspace `ker(dπ)` has dimension `N * (m + 2) + 1`. -/
theorem finrank_verticalSubspace (m N : ℕ) :
    Module.finrank ℝ (verticalSubspace m N) = N * (m + 2) + 1 := by
  let e : verticalSubspace m N ≃ₗ[ℝ] (Fin N → ℝ) × (Fin N × Fin (m + 1) → ℝ) × ℝ :=
    { toFun := fun v ↦ v.1.2, invFun := fun w ↦ ⟨(0, w), rfl⟩,
      left_inv := fun v ↦ Subtype.ext (Prod.ext v.2.symm rfl), right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq]
  simp only [Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
    Fintype.card_fin, Fintype.card_prod]; ring

/-- The multilagrangian subspace `L` has dimension `N * (m + 1) + 1`. -/
theorem finrank_multilagrangianSubspace (m N : ℕ) :
    Module.finrank ℝ (multilagrangianSubspace m N) = N * (m + 1) + 1 := by
  let e : multilagrangianSubspace m N ≃ₗ[ℝ] (Fin N × Fin (m + 1) → ℝ) × ℝ :=
    { toFun := fun v ↦ v.1.2.2, invFun := fun w ↦ ⟨(0, 0, w), rfl, rfl⟩,
      left_inv := fun v ↦ Subtype.ext (Prod.ext v.2.1.symm (Prod.ext v.2.2.symm rfl)),
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq]; simp [Fintype.card_prod]

/-- The multilagrangian subspace `L` is isotropic for `ω`. -/
theorem multilagrangian_isotropic (m N : ℕ) :
    ∀ u ∈ multilagrangianSubspace m N, ∀ v ∈ multilagrangianSubspace m N,
      ∀ w : Fin m → ExtendedMultiphaseCoord (m + 1) N,
        multisymplecticForm m N (Matrix.vecCons u (Matrix.vecCons v w)) = 0 := by
  intro u hu v hv w; rw [mem_multilagrangianSubspace] at hu hv
  rw [← curryLeft_apply_apply, multisymplecticForm_curryLeft_of_fst_eq_zero hu.1]
  have hdq : ∀ (i : Fin N) (μ : Fin (m + 1)),
      reindexFin (Nat.add_comm 1 m) (wedge (dqForm i) (dnxSubForm μ)) (Matrix.vecCons v w) = 0 := by
    intro i μ
    cases m with
    | zero =>
      rw [Fin.eq_zero μ, reindexFin_apply, wedge_def, pairedWedge_apply_zero_right,
        dnxSubForm_zero_eq_const]; simp [hv.2]
    | succ k => rw [← curryLeft_apply_apply, curryLeft_wedge_one_dnxSub]; simp [hv.1, hv.2]
  simp [extQ_apply, hu.2, hdq,
    dnxForm_eq_zero_of_exists_fst_eq_zero (Matrix.vecCons v w) ⟨0, hv.1⟩]

/-- The constant multilagrangian subspace `L` defines a smooth distribution of rank
`N * (m + 1) + 1`. -/
theorem isContMDiffDistribution_multilagrangianSubspace (m N : ℕ) :
    TauCeti.IsContMDiffDistribution 𝓘(ℝ, ExtendedMultiphaseCoord (m + 1) N) (⊤ : ℕ∞)
      (N * (m + 1) + 1)
      (fun _ : ExtendedMultiphaseCoord (m + 1) N ↦ multilagrangianSubspace m N) := by
  rw [← finrank_multilagrangianSubspace m N]
  exact TauCeti.isContMDiffDistribution_const
    (E := ExtendedMultiphaseCoord (m + 1) N) (multilagrangianSubspace m N)

/-- The constant multilagrangian distribution `L` is involutive. -/
theorem isInvolutiveDistribution_multilagrangianSubspace (m N : ℕ) :
    TauCeti.IsInvolutiveDistribution 𝓘(ℝ, ExtendedMultiphaseCoord (m + 1) N)
      (fun _ : ExtendedMultiphaseCoord (m + 1) N ↦ multilagrangianSubspace m N) :=
  TauCeti.isInvolutiveDistribution_const (E := ExtendedMultiphaseCoord (m + 1) N)
    (multilagrangianSubspace m N).isClosed_of_finiteDimensional

/-! ### Smooth Bundle Forms & `IsMultisymplecticBundleForm` Instantiation -/

/-- The canonical multisymplectic form `ω` as a smooth `(m + 2)`-form on
`ExtendedMultiphaseCoord (m + 1) N`. -/
noncomputable def multisymplecticSmoothForm (m N : ℕ) :
    SmoothForm 𝓘(ℝ, ExtendedMultiphaseCoord (m + 1) N) (ExtendedMultiphaseCoord (m + 1) N) ℝ
      (m + 2) :=
  SmoothForm.const (multisymplecticForm m N)

theorem multisymplecticSmoothForm_def (m N : ℕ) :
    multisymplecticSmoothForm m N = SmoothForm.const (multisymplecticForm m N) :=
  multisymplecticSmoothForm.eq_def m N

@[simp] theorem multisymplecticSmoothForm_apply (m N : ℕ) (z : ExtendedMultiphaseCoord (m + 1) N)
    (v : Fin (m + 2) → TangentSpace 𝓘(ℝ, ExtendedMultiphaseCoord (m + 1) N) z) :
    (multisymplecticSmoothForm m N).1 z v = multisymplecticForm m N v := by
  rw [multisymplecticSmoothForm_def, SmoothForm.const_apply]; rfl

/-- The canonical multicanonical form `θ` as a smooth `(m + 1)`-form on
`ExtendedMultiphaseCoord (m + 1) N`. -/
noncomputable def multicanonicalSmoothForm (m N : ℕ) :
    SmoothForm 𝓘(ℝ, ExtendedMultiphaseCoord (m + 1) N) (ExtendedMultiphaseCoord (m + 1) N) ℝ
      (m + 1) :=
  ⟨multicanonicalForm, (TauCeti.isSmoothForm_modelSpace_iff.mpr (by
    have hθ : (multicanonicalForm (m := m) (N := N) :
        ExtendedMultiphaseCoord (m + 1) N →
          ExtendedMultiphaseCoord (m + 1) N [⋀^Fin (m + 1)]→L[ℝ] ℝ) =
        fun z ↦ (∑ i : Fin N, ∑ μ : Fin (m + 1), dpCLM i μ z •
          reindexFin (Nat.add_comm 1 m) (wedge (dqForm i) (dnxSubForm μ))) +
        deCLM (m + 1) N z • dnxForm (m + 1) N := by
      ext z w; rw [multicanonicalForm_def]; simp [dpCLM_apply, deCLM_apply]
    rw [hθ]
    exact (ContDiff.sum fun i _ ↦ ContDiff.sum fun μ _ ↦
      (dpCLM i μ).contDiff.smul contDiff_const).add
      ((deCLM (m + 1) N).contDiff.smul contDiff_const))).mem_smoothBundleForms⟩

theorem multicanonicalSmoothForm_toRoughForm (m N : ℕ) :
    (multicanonicalSmoothForm m N).1 = multicanonicalForm := by
  unfold multicanonicalSmoothForm; rfl

@[simp] theorem multicanonicalSmoothForm_apply (m N : ℕ) (z : ExtendedMultiphaseCoord (m + 1) N)
    (v : Fin (m + 1) → TangentSpace 𝓘(ℝ, ExtendedMultiphaseCoord (m + 1) N) z) :
    (multicanonicalSmoothForm m N).1 z v = multicanonicalForm z v := by
  rw [multicanonicalSmoothForm_toRoughForm]; rfl

/-- The manifold exterior derivative of `multicanonicalSmoothForm` is
`-multisymplecticSmoothForm` (Equation (4)). -/
theorem mextDeriv_multicanonicalSmoothForm (m N : ℕ) :
    mextDeriv (multicanonicalSmoothForm m N).1 = -(multisymplecticSmoothForm m N).1 := by
  ext z v
  rw [Pi.neg_apply, ContinuousAlternatingMap.neg_apply, multisymplecticSmoothForm_apply,
    TauCeti.mextDeriv_eq_extDeriv]
  have hθ : ((multicanonicalSmoothForm m N).1 :
      ExtendedMultiphaseCoord (m + 1) N →
        ExtendedMultiphaseCoord (m + 1) N [⋀^Fin (m + 1)]→L[ℝ] ℝ) = multicanonicalForm :=
    multicanonicalSmoothForm_toRoughForm m N
  have hex : extDeriv ((multicanonicalSmoothForm m N).1 :
      ExtendedMultiphaseCoord (m + 1) N →
        ExtendedMultiphaseCoord (m + 1) N [⋀^Fin (m + 1)]→L[ℝ] ℝ) z v =
      (-multisymplecticForm m N) v := by
    rw [hθ, extDeriv_multicanonicalForm]
  exact hex

/-- The canonical Darboux space `ExtendedMultiphaseCoord (m + 1) N` with projection `z ↦ z.1`
and `multisymplecticSmoothForm m N` satisfies `IsMultisymplecticBundleForm`. -/
theorem isMultisymplecticBundleForm_multisymplecticForm (m N : ℕ) :
    IsMultisymplecticBundleForm 𝓘(ℝ, Fin (m + 1) → ℝ)
      (fun z : ExtendedMultiphaseCoord (m + 1) N ↦ z.1) m N (multisymplecticSmoothForm m N) := by
  have hpi : (fun z : ExtendedMultiphaseCoord (m + 1) N ↦ z.1) = projXCLM (m + 1) N :=
    funext fun z ↦ (projXCLM_apply (m + 1) N z).symm
  refine
    { base_dim := by simp
      proj_smooth := by rw [hpi]; exact (projXCLM (m + 1) N).contMDiff
      proj_submersion := fun x ↦ by
        rw [hpi, (projXCLM (m + 1) N).mfderiv_eq]
        exact fun y ↦ ⟨(y, 0, 0, 0), projXCLM_apply (m + 1) N (y, 0, 0, 0)⟩
      closed := by
        rw [multisymplecticSmoothForm_def]
        exact TauCeti.SmoothForm.isClosed_const (multisymplecticForm m N)
      nondegenerate := fun x v hv ↦ by
        let v' : ExtendedMultiphaseCoord (m + 1) N := v
        change v' = 0; refine multisymplecticForm_nondegenerate v' ?_; ext w
        let w' : Fin (m + 1) → TangentSpace 𝓘(ℝ, ExtendedMultiphaseCoord (m + 1) N) x := w
        have hw := DFunLike.congr_fun hv w'
        simp only [AlternatingMap.curryLeft_apply_apply, zero_apply,
          ContinuousAlternatingMap.coe_toAlternatingMap, multisymplecticSmoothForm_apply] at hw
        exact hw
      horizontal := fun x v s hs hvert ↦ by
        rw [multisymplecticSmoothForm_apply]
        refine multisymplecticForm_horizontal v s hs fun i hi ↦ ?_
        have hi' := hvert i hi
        rw [hpi, (projXCLM (m + 1) N).mfderiv_eq] at hi'
        let vi' : ExtendedMultiphaseCoord (m + 1) N := v i
        change projXCLM (m + 1) N vi' = 0 at hi'
        exact (projXCLM_apply (m + 1) N vi').symm.trans hi'
      hasMultilagrangian := ?_ }
  refine ⟨fun _ ↦ multilagrangianSubspace m N,
    isContMDiffDistribution_multilagrangianSubspace m N, fun x ↦ ?_⟩
  have hker : LinearMap.ker (mfderiv 𝓘(ℝ, ExtendedMultiphaseCoord (m + 1) N)
      𝓘(ℝ, Fin (m + 1) → ℝ) (fun z : ExtendedMultiphaseCoord (m + 1) N ↦ z.1) x :
      TangentSpace 𝓘(ℝ, ExtendedMultiphaseCoord (m + 1) N) x →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, Fin (m + 1) → ℝ) x.1) = verticalSubspace m N := by
    ext v; let v' : ExtendedMultiphaseCoord (m + 1) N := v
    have hv1 : mfderiv 𝓘(ℝ, ExtendedMultiphaseCoord (m + 1) N) 𝓘(ℝ, Fin (m + 1) → ℝ)
        (fun z : ExtendedMultiphaseCoord (m + 1) N ↦ z.1) x v = projXCLM (m + 1) N v' := by
      rw [hpi, (projXCLM (m + 1) N).mfderiv_eq]; rfl
    change _ ↔ v' ∈ verticalSubspace m N
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hv1, projXCLM_apply, mem_verticalSubspace]
    exact Iff.rfl
  refine ⟨?_, finrank_multilagrangianSubspace m N, ?_, ?_⟩
  · rw [hker]; exact multilagrangianSubspace_le_verticalSubspace m N
  · rw [hker]; exact finrank_verticalSubspace m N
  · intro u hu v hv w; rw [multisymplecticSmoothForm_apply]
    exact multilagrangian_isotropic m N u hu v hv w

/-! ### Coordinate Contraction Formulas (Equations (11) and (12)) -/

/-- Contraction of the canonical multisymplectic form `ω` (`n = k + 2`) with `X`
(Equation (11)). -/
theorem interiorProduct_multisymplecticForm {k N : ℕ}
    (X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N)
    (z : ExtendedMultiphaseCoord (k + 2) N) :
    interiorProduct X (fun _ ↦ multisymplecticForm (k + 1) N) z =
      (∑ i : Fin N, ∑ μ : Fin (k + 2), ∑ ν : Fin (k + 2),
        extX (X z) ν • reindexFin (show 1 + (1 + k) = k + 2 by omega)
          (wedge (dqForm i) (wedge (dpForm i μ) (dnxSubSubForm (m := k) μ ν)))) -
      (∑ i : Fin N, ∑ μ : Fin (k + 2),
        extP (X z) (i, μ) • reindexFin (Nat.add_comm 1 (k + 1))
          (wedge (dqForm i) (dnxSubForm μ))) +
      (∑ i : Fin N, ∑ μ : Fin (k + 2),
        extQ (X z) i • reindexFin (Nat.add_comm 1 (k + 1))
          (wedge (dpForm i μ) (dnxSubForm μ))) +
      (∑ μ : Fin (k + 2),
        extX (X z) μ • reindexFin (Nat.add_comm 1 (k + 1))
          (wedge (deForm (k + 2) N) (dnxSubForm μ))) -
      extE (X z) • dnxForm (k + 2) N := by
  rw [interiorProduct_def, multisymplecticForm_def, curryLeft_sub, curryLeft_sum]
  have hterm1 : ∀ i : Fin N, (∑ μ : Fin (k + 2),
      reindexFin (show 1 + (1 + (k + 1)) = (k + 1) + 2 by omega)
        (wedge (dqForm i) (wedge (dpForm i μ) (dnxSubForm μ)))).curryLeft (X z) =
      ∑ μ : Fin (k + 2), (extQ (X z) i • reindexFin (Nat.add_comm 1 (k + 1))
          (wedge (dpForm i μ) (dnxSubForm μ)) -
        extP (X z) (i, μ) • reindexFin (Nat.add_comm 1 (k + 1))
          (wedge (dqForm i) (dnxSubForm μ)) +
        ∑ ν : Fin (k + 2), extX (X z) ν • reindexFin (show 1 + (1 + k) = k + 2 by omega)
          (wedge (dqForm i) (wedge (dpForm i μ) (dnxSubSubForm (m := k) μ ν)))) := by
    intro i; rw [curryLeft_sum]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [curryLeft_reindexFin_wedge_one (Nat.add_comm 1 (k + 1))
        (show 1 + (1 + (k + 1)) = (k + 1) + 2 by omega),
      curryLeft_wedge_one_dnxSub, wedge_sub_right, wedge_sum_right, wedge_smul_right,
      reindexFin_sub, reindexFin_smul, reindexFin_sum]
    have hq : dqForm i ![X z] = extQ (X z) i := by simp
    have hp : dpForm i μ ![X z] = extP (X z) (i, μ) := by simp
    have hsum : ∑ ν : Fin (k + 2), reindexFin (show 1 + (k + 1) = k + 2 by omega)
        (wedge (dqForm i) (extX (X z) ν • reindexFin (Nat.add_comm 1 k)
          (wedge (dpForm i μ) (dnxSubSubForm (m := k) μ ν)))) =
        ∑ ν : Fin (k + 2), extX (X z) ν • reindexFin (show 1 + (1 + k) = k + 2 by omega)
          (wedge (dqForm i) (wedge (dpForm i μ) (dnxSubSubForm (m := k) μ ν))) :=
      Finset.sum_congr rfl fun ν _ ↦ by
        rw [wedge_smul_right, reindexFin_smul, reindex_wedge_reindex_right (Nat.add_comm 1 k)]
    rw [hq, hp, hsum]; abel
  have hterm2 : (reindexFin (Nat.add_comm 1 (k + 2))
      (wedge (deForm (k + 2) N) (dnxForm (k + 2) N))).curryLeft (X z) =
      extE (X z) • dnxForm (k + 2) N - ∑ μ : Fin (k + 2), extX (X z) μ •
        reindexFin (Nat.add_comm 1 (k + 1)) (wedge (deForm (k + 2) N) (dnxSubForm μ)) := by
    rw [curryLeft_wedge_one_dnx]; simp
  simp_rw [hterm1, hterm2, Finset.sum_add_distrib, Finset.sum_sub_distrib]; abel

/-- Contraction of the `m = 0` (`n = 1`) canonical multisymplectic `2`-form with `X`. -/
theorem interiorProduct_multisymplecticForm_zero {N : ℕ}
    (X : ExtendedMultiphaseCoord 1 N → ExtendedMultiphaseCoord 1 N)
    (z : ExtendedMultiphaseCoord 1 N) :
    interiorProduct X (fun _ ↦ multisymplecticForm 0 N) z =
      (∑ i : Fin N, (extQ (X z) i • dpForm i 0 - extP (X z) (i, 0) • dqForm i)) +
      extX (X z) 0 • deForm 1 N - extE (X z) • dxForm 0 := by
  rw [interiorProduct_def, multisymplecticForm_def, curryLeft_sub, curryLeft_sum]
  have hfirst : ∀ i : Fin N, (∑ μ : Fin 1, reindexFin (show 1 + (1 + 0) = 0 + 2 by omega)
      (wedge (dqForm i) (wedge (dpForm i μ) (dnxSubForm μ)))).curryLeft (X z) =
      extQ (X z) i • dpForm i 0 - extP (X z) (i, 0) • dqForm i := by
    intro i; rw [Fin.sum_univ_one, curryLeft_reindexFin_wedge_one (Nat.add_comm 1 0) (by omega)]
    have hdp0 : reindexFin (Nat.add_comm 1 0)
        (wedge (dpForm (n := 1) i 0) (dnxSubForm (m := 0) (N := N) 0)) = dpForm i 0 := by
      ext w
      rw [reindexFin_apply, wedge_def, pairedWedge_apply_zero_right, dnxSubForm_zero_eq_const]
      simp
    have hr2 : reindexFin (show 1 + 0 = 1 by omega)
        (wedge (dqForm (n := 1) i) ((dpForm (n := 1) i 0).curryLeft (X z))) =
        extP (X z) (i, 0) • dqForm i := by
      have hcur : (dpForm (n := 1) i 0).curryLeft (X z) =
          constOfIsEmpty ℝ (ExtendedMultiphaseCoord 1 N) (Fin 0) (extP (X z) (i, 0)) := by
        ext w; simp
      rw [hcur]; ext w
      rw [reindexFin_apply, wedge_def, pairedWedge_apply_zero_right]; simp [mul_comm]
    have hq : dqForm i ![X z] = extQ (X z) i := by simp
    rw [hq, hdp0, reindexFin_rfl]
    simpa [reindexFin_rfl] using congrArg (extQ (X z) i • dpForm i 0 - ·) hr2
  have hsecond :
      (reindexFin (Nat.add_comm 1 1) (wedge (deForm 1 N) (dnxForm 1 N))).curryLeft (X z) =
        extE (X z) • dxForm 0 - extX (X z) 0 • deForm 1 N := by
    rw [curryLeft_reindexFin_wedge_one rfl (Nat.add_comm 1 1)]
    have hx1 : dnxForm 1 N = dxForm (N := N) 0 := by
      ext w; rw [dnxForm_apply]
      let A : Matrix (Fin 1) (Fin 1) ℝ := fun i j ↦ (w i).1 j
      change Matrix.det A = _
      rw [Matrix.det_fin_one]; simp [A]
    have hcur : (dxForm (N := N) 0).curryLeft (X z) =
        constOfIsEmpty ℝ (ExtendedMultiphaseCoord 1 N) (Fin 0) (extX (X z) 0) := by
      ext w; simp
    have hr2 : wedge (deForm 1 N) ((dxForm (N := N) 0).curryLeft (X z)) =
        extX (X z) 0 • deForm 1 N := by
      rw [hcur]; ext w; rw [wedge_def, pairedWedge_apply_zero_right]; simp [mul_comm]
    have he : deForm 1 N ![X z] = extE (X z) := by simp
    rw [he, reindexFin_rfl, hx1, reindexFin_rfl, hr2]
  simp_rw [hfirst, hsecond]; abel

/-- Contraction of the canonical multicanonical form `θ` (`n = k + 2`) with `X`
(Equation (12)). -/
theorem interiorProduct_multicanonicalForm {k N : ℕ}
    (X : ExtendedMultiphaseCoord (k + 2) N → ExtendedMultiphaseCoord (k + 2) N)
    (z : ExtendedMultiphaseCoord (k + 2) N) :
    interiorProduct X (multicanonicalForm (m := k + 1) (N := N)) z =
      (∑ μ : Fin (k + 2),
        ((∑ i : Fin N, extP z (i, μ) * extQ (X z) i) + extE z * extX (X z) μ) •
          dnxSubForm (m := k + 1) (N := N) μ) -
      (∑ i : Fin N, ∑ μ : Fin (k + 2), ∑ ν : Fin (k + 2),
        (extP z (i, μ) * extX (X z) ν) •
          reindexFin (Nat.add_comm 1 k) (wedge (dqForm i) (dnxSubSubForm (m := k) μ ν))) := by
  rw [interiorProduct_def, multicanonicalForm_def, curryLeft_add, _root_.add_apply,
    curryLeft_sum, curryLeft_smul, _root_.smul_apply, dnxForm_curryLeft]
  have hterm : ∀ i : Fin N, (∑ μ : Fin (k + 2), extP z (i, μ) •
      reindexFin (Nat.add_comm 1 (k + 1)) (wedge (dqForm i) (dnxSubForm μ))).curryLeft (X z) =
      ∑ μ : Fin (k + 2), ((extP z (i, μ) * extQ (X z) i) • dnxSubForm μ -
        ∑ ν : Fin (k + 2), (extP z (i, μ) * extX (X z) ν) •
          reindexFin (Nat.add_comm 1 k) (wedge (dqForm i) (dnxSubSubForm (m := k) μ ν))) := by
    intro i; rw [curryLeft_sum]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [curryLeft_smul, _root_.smul_apply, curryLeft_wedge_one_dnxSub]
    simp [smul_sub, smul_smul, Finset.smul_sum]
  simp_rw [hterm, Finset.smul_sum, smul_smul, Finset.sum_sub_distrib, add_smul,
    Finset.sum_add_distrib, Finset.sum_smul]
  rw [Finset.sum_comm]; abel

/-! ### Manifold-to-Coordinate Bridges on `Set.univ` -/

private lemma interior_multisymplecticSmoothForm_eq {m N : ℕ}
    (X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N) :
    ((RoughForm.interior (X : (x : ExtendedMultiphaseCoord (m + 1) N) →
        TangentSpace 𝓘(ℝ, ExtendedMultiphaseCoord (m + 1) N) x)
        (multisymplecticSmoothForm m N).1 :
        RoughForm 𝓘(ℝ, ExtendedMultiphaseCoord (m + 1) N) (ExtendedMultiphaseCoord (m + 1) N)
          ℝ (m + 1)) :
        ExtendedMultiphaseCoord (m + 1) N →
          ExtendedMultiphaseCoord (m + 1) N [⋀^Fin (m + 1)]→L[ℝ] ℝ) =
      interiorProduct X (fun _ ↦ multisymplecticForm m N) := by
  let X' : (x : ExtendedMultiphaseCoord (m + 1) N) →
      TangentSpace 𝓘(ℝ, ExtendedMultiphaseCoord (m + 1) N) x := X
  funext y; ext (v : Fin (m + 1) → ExtendedMultiphaseCoord (m + 1) N)
  let v' : Fin (m + 1) → TangentSpace 𝓘(ℝ, ExtendedMultiphaseCoord (m + 1) N) y := v
  have hi : (RoughForm.interior X' (multisymplecticSmoothForm m N).1 y) v' =
      multisymplecticForm m N (Matrix.vecCons (X y) v) := by
    rw [RoughForm.interior_apply, multisymplecticSmoothForm_apply]; rfl
  exact hi.trans (interiorProduct_apply X (fun _ ↦ multisymplecticForm m N) y v).symm

private lemma mextDeriv_interior_multisymplecticSmoothForm {m N : ℕ}
    (X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N)
    (z : ExtendedMultiphaseCoord (m + 1) N) :
    (mextDeriv (RoughForm.interior (X : (x : ExtendedMultiphaseCoord (m + 1) N) →
        TangentSpace 𝓘(ℝ, ExtendedMultiphaseCoord (m + 1) N) x)
        (multisymplecticSmoothForm m N).1) z :
        ExtendedMultiphaseCoord (m + 1) N [⋀^Fin (m + 2)]→L[ℝ] ℝ) =
      extDeriv (interiorProduct X (fun _ ↦ multisymplecticForm m N)) z :=
  (TauCeti.mextDeriv_eq_extDeriv _ z).trans
    (congrArg (fun f ↦ extDeriv f z) (interior_multisymplecticSmoothForm_eq X))

/-- On `ExtendedMultiphaseCoord (m + 1) N`, manifold-level `IsLocallyMultihamiltonian` agrees
with coordinate-level `IsLocallyMultihamiltonianOn` on `Set.univ`. -/
theorem isLocallyMultihamiltonian_multisymplecticSmoothForm_iff {m N : ℕ}
    (X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N) :
    IsLocallyMultihamiltonian (multisymplecticSmoothForm m N) X ↔
      IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm m N) Set.univ X := by
  let X' : (x : ExtendedMultiphaseCoord (m + 1) N) →
      TangentSpace 𝓘(ℝ, ExtendedMultiphaseCoord (m + 1) N) x := X
  change IsLocallyMultihamiltonian (multisymplecticSmoothForm m N) X' ↔
    IsLocallyMultihamiltonianOn (fun _ ↦ multisymplecticForm m N) Set.univ X
  rw [isLocallyMultihamiltonian_iff, isLocallyMultihamiltonianOn_iff, funext_iff]
  exact ⟨fun h z _ ↦ (mextDeriv_interior_multisymplecticSmoothForm X z).symm.trans (h z),
    fun h z ↦ (mextDeriv_interior_multisymplecticSmoothForm X z).trans (h z (Set.mem_univ z))⟩

/-- On `ExtendedMultiphaseCoord (m + 1) N`, manifold-level `IsGloballyMultihamiltonian` agrees
with coordinate-level `IsGloballyMultihamiltonianOn` on `Set.univ`. -/
theorem isGloballyMultihamiltonian_multisymplecticSmoothForm_iff {m N : ℕ}
    (X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N) :
    IsGloballyMultihamiltonian (multisymplecticSmoothForm m N) X ↔
      IsGloballyMultihamiltonianOn (fun _ ↦ multisymplecticForm m N) Set.univ X := by
  let X' : (x : ExtendedMultiphaseCoord (m + 1) N) →
      TangentSpace 𝓘(ℝ, ExtendedMultiphaseCoord (m + 1) N) x := X
  change IsGloballyMultihamiltonian (multisymplecticSmoothForm m N) X' ↔
    IsGloballyMultihamiltonianOn (fun _ ↦ multisymplecticForm m N) Set.univ X
  rw [isGloballyMultihamiltonian_iff, isGloballyMultihamiltonianOn_iff]
  have hψ := interior_multisymplecticSmoothForm_eq (m := m) (N := N) X
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.1, (TauCeti.isSmoothForm_modelSpace_iff.mp f.isSmoothForm).contDiffOn,
      fun z _ ↦ ?_⟩
    exact (congrFun hψ z).symm.trans ((congrFun hf z).trans (TauCeti.mextDeriv_eq_extDeriv f.1 z))
  · rintro ⟨f, hf, hfeq⟩
    have hf' : IsSmoothForm 𝓘(ℝ, ExtendedMultiphaseCoord (m + 1) N) (⊤ : ℕ∞)
        (f : RoughForm 𝓘(ℝ, ExtendedMultiphaseCoord (m + 1) N)
          (ExtendedMultiphaseCoord (m + 1) N) ℝ m) :=
      TauCeti.isSmoothForm_modelSpace_iff.mpr (contDiffOn_univ.mp hf)
    refine ⟨⟨f, hf'.mem_smoothBundleForms⟩, funext fun z ↦ ?_⟩
    exact (congrFun hψ z).trans ((hfeq z (Set.mem_univ z)).trans
      (TauCeti.mextDeriv_eq_extDeriv (f : RoughForm 𝓘(ℝ, ExtendedMultiphaseCoord (m + 1) N)
        (ExtendedMultiphaseCoord (m + 1) N) ℝ m) z).symm)

/-- On `ExtendedMultiphaseCoord (m + 1) N`, manifold-level `IsExactMultihamiltonian` agrees with
coordinate-level `IsExactMultihamiltonianOn` on `Set.univ`. -/
theorem isExactMultihamiltonian_multicanonicalSmoothForm_iff {m N : ℕ}
    (X : ExtendedMultiphaseCoord (m + 1) N → ExtendedMultiphaseCoord (m + 1) N) :
    IsExactMultihamiltonian (multicanonicalSmoothForm m N) X ↔
      IsExactMultihamiltonianOn (multicanonicalForm (m := m) (N := N)) Set.univ X := by
  let X' : (x : ExtendedMultiphaseCoord (m + 1) N) →
      TangentSpace 𝓘(ℝ, ExtendedMultiphaseCoord (m + 1) N) x := X
  change IsExactMultihamiltonian (multicanonicalSmoothForm m N) X' ↔
    IsExactMultihamiltonianOn (multicanonicalForm (m := m) (N := N)) Set.univ X
  rw [isExactMultihamiltonian_iff, isExactMultihamiltonianOn_iff, funext_iff]
  have hbridge : ∀ z, (mlieDerivForm X' (multicanonicalSmoothForm m N).1 z :
      ExtendedMultiphaseCoord (m + 1) N [⋀^Fin (m + 1)]→L[ℝ] ℝ) =
      lieDerivForm X multicanonicalForm z := fun z ↦
    (TauCeti.mlieDerivForm_eq_lieDerivForm X' (multicanonicalSmoothForm m N).1 z).trans
      (congrArg (fun φ ↦ lieDerivForm (𝕜 := ℝ) X φ z)
        (multicanonicalSmoothForm_toRoughForm m N))
  refine ⟨fun h z _ ↦ (hbridge z).symm.trans (h z),
    fun h z ↦ (hbridge z).trans (h z (Set.mem_univ z))⟩

end

end Papers.arxiv_1010_0337
