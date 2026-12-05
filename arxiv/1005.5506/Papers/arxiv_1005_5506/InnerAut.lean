module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Wang, Junbo Li, Ying Xu, "Derivations
   and automorphisms of twisted deformative Schrödinger-Virasoro Lie algebras",
   arXiv:1005.5506 (v2), https://arxiv.org/abs/1005.5506v2. Original paper copyright (c) 2010 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import «Papers».arxiv_1005_5506.Witt
public import TauCeti.Algebra.Lie.InnerAutomorphism
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Inner Automorphisms of Twisted Deformative Schrödinger–Virasoro Algebras

This module formalizes the exponential inner automorphism generators of `TwistedDeformSV lam mu`
from Section 3 of `arXiv:1005.5506v2` (`main.tex`) under standard Lean axioms:

* Two-parameter rescaling automorphisms `phiAut`.
* Nilpotency of `ad z` for `z ∈ idealI`, exponential automorphisms `expAdI`, and exact step-2
  Baker–Campbell–Hausdorff multiplication (`expAdI_mul`) and conjugation (`conj_expAdI`).
* Finite-dimensional invariant boxes `SupportBox`/`Coord`, the operator exponential `expAddL0Ad`
  via `NormedSpace.exp`, and its Magnus factorization `phiAut * expAdI` (`expAddL0Ad_eq_exp`).

## Main declarations

* `Papers.arxiv_1005_5506.TwistedDeformSV.phiAut`, `expAdI`, `expAddL0Ad`
* `Papers.arxiv_1005_5506.TwistedDeformSV.SupportBox`, `Coord`, `embed`, `restrict`,
  `toCoordCLM`, `hullFromBox`, `supportHull`, `magnusOmega`
* `Papers.arxiv_1005_5506.TwistedDeformSV.expAddL0Ad_eq_exp`, `expAddL0Ad_apply_eq_normedExp`

## Source correspondence

* Section 3 (`arXiv:1005.5506v2`, `main.tex`, lines 883–888, 910–913, 1003–1006): rescaling
  automorphisms $\varphi_{\alpha,\beta}$ and exponential inner automorphism generators.

## Formalization notes

* None in this module (see `InnerAutGroup.lean` and `Automorphisms.lean` for Section 3
  formalization notes).
-/

public section

open scoped Papers.arxiv_1005_5506

namespace Papers.arxiv_1005_5506

namespace TwistedDeformSV

open scoped BigOperators
open Finsupp

@[simp]
lemma lieEquiv_one_mul {lam mu : ℂ}
    (f : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu) :
    (1 : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu) * f = f :=
  LieEquiv.ext fun _ ↦ rfl

@[simp]
lemma lieEquiv_mul_one {lam mu : ℂ}
    (f : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu) :
    f * (1 : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu) = f :=
  LieEquiv.ext fun _ ↦ rfl

/-! ### 1. Two-parameter rescaling automorphisms `phiAut` -/

section PhiAut

private noncomputable def phiMap (lam mu : ℂ) (alpha beta : ℂˣ)
    (x : TwistedDeformSV lam mu) : TwistedDeformSV lam mu where
  l := Finsupp.mk x.l.support (fun n ↦ (alpha : ℂ) ^ n * x.l n) fun n ↦ by
    simp only [Finsupp.mem_support_iff, ne_eq, mul_eq_zero, zpow_ne_zero n alpha.ne_zero, false_or]
  y := Finsupp.mk x.y.support (fun n ↦ (alpha : ℂ) ^ n * (beta : ℂ) * x.y n) fun n ↦ by
    simp only [Finsupp.mem_support_iff, ne_eq, mul_eq_zero, zpow_ne_zero n alpha.ne_zero,
      beta.ne_zero, or_self, false_or]
  m := Finsupp.mk x.m.support (fun n ↦ (alpha : ℂ) ^ n * (beta : ℂ) ^ 2 * x.m n) fun n ↦ by
    simp only [Finsupp.mem_support_iff, ne_eq, mul_eq_zero, zpow_ne_zero n alpha.ne_zero,
      pow_ne_zero 2 beta.ne_zero, or_self, false_or]

private lemma phiMap_zero (lam mu : ℂ) (alpha beta : ℂˣ) :
    phiMap lam mu alpha beta 0 = 0 := by
  ext n <;> simp [phiMap]

private lemma phiMap_add (lam mu : ℂ) (alpha beta : ℂˣ) (x z : TwistedDeformSV lam mu) :
    phiMap lam mu alpha beta (x + z) =
      phiMap lam mu alpha beta x + phiMap lam mu alpha beta z := by
  ext n <;> simp [phiMap, mul_add]

private lemma phiMap_smul (lam mu : ℂ) (alpha beta : ℂˣ) (c : ℂ)
    (x : TwistedDeformSV lam mu) :
    phiMap lam mu alpha beta (c • x) = c • phiMap lam mu alpha beta x := by
  ext n <;> simp only [phiMap, smul_l, smul_y, smul_m, Finsupp.coe_mk, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul] <;> ring

private lemma phiMap_basisL (lam mu : ℂ) (alpha beta : ℂˣ) (n : ℤ) :
    phiMap lam mu alpha beta (basisL lam mu n) = ((alpha : ℂ) ^ n) • basisL lam mu n := by
  ext k <;> simp [phiMap]
  simp [Finsupp.single_apply, mul_ite]; split_ifs with h <;> simp [h]

private lemma phiMap_basisY (lam mu : ℂ) (alpha beta : ℂˣ) (n : ℤ) :
    phiMap lam mu alpha beta (basisY lam mu n) =
      ((alpha : ℂ) ^ n * (beta : ℂ)) • basisY lam mu n := by
  ext k <;> simp [phiMap]
  simp [Finsupp.single_apply, mul_ite]; split_ifs with h <;> simp [h]

private lemma phiMap_basisM (lam mu : ℂ) (alpha beta : ℂˣ) (n : ℤ) :
    phiMap lam mu alpha beta (basisM lam mu n) =
      ((alpha : ℂ) ^ n * (beta : ℂ) ^ 2) • basisM lam mu n := by
  ext k <;> simp [phiMap]
  simp [Finsupp.single_apply, mul_ite]; split_ifs with h <;> simp [h]

private lemma phiMap_basis_lie (lam mu : ℂ) (alpha beta : ℂˣ) (a b : TwistedDeformSV lam mu)
    (ha : (∃ n, a = basisL lam mu n) ∨ (∃ n, a = basisY lam mu n) ∨ (∃ n, a = basisM lam mu n))
    (hb : (∃ m, b = basisL lam mu m) ∨ (∃ m, b = basisY lam mu m) ∨ (∃ m, b = basisM lam mu m)) :
    phiMap lam mu alpha beta ⁅a, b⁆ =
      ⁅phiMap lam mu alpha beta a, phiMap lam mu alpha beta b⁆ := by
  rcases ha with ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;>
    rcases hb with ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩
  all_goals
    simp only [phiMap_basisL, phiMap_basisY, phiMap_basisM, phiMap_smul, phiMap_zero,
      lie_basisL_basisL, lie_basisL_basisY, lie_basisY_basisL, lie_basisY_basisY,
      lie_basisL_basisM, lie_basisM_basisL, lie_basisY_basisM, lie_basisM_basisY,
      lie_basisM_basisM, smul_lie, lie_smul, smul_zero]
  all_goals
    simp only [smul_smul, zpow_add₀ alpha.ne_zero]
    congr 1
    ring

private lemma phiMap_lie (lam mu : ℂ) (alpha beta : ℂˣ) (x z : TwistedDeformSV lam mu) :
    phiMap lam mu alpha beta ⁅x, z⁆ =
      ⁅phiMap lam mu alpha beta x, phiMap lam mu alpha beta z⁆ := by
  have step_right : ∀ a,
      ((∃ n, a = basisL lam mu n) ∨ (∃ n, a = basisY lam mu n) ∨ (∃ n, a = basisM lam mu n)) →
      ∀ v, phiMap lam mu alpha beta ⁅a, v⁆ =
        ⁅phiMap lam mu alpha beta a, phiMap lam mu alpha beta v⁆ := by
    intro a ha v
    induction v using TwistedDeformSV.induction_on with
    | hzero => simp [phiMap_zero]
    | hadd v₁ v₂ ih₁ ih₂ => simp [lie_add, phiMap_add, ih₁, ih₂]
    | hsmul c v₁ ih => simp [lie_smul, phiMap_smul, ih]
    | hL m => exact phiMap_basis_lie lam mu alpha beta _ _ ha (Or.inl ⟨m, rfl⟩)
    | hY m => exact phiMap_basis_lie lam mu alpha beta _ _ ha (Or.inr (Or.inl ⟨m, rfl⟩))
    | hM m => exact phiMap_basis_lie lam mu alpha beta _ _ ha (Or.inr (Or.inr ⟨m, rfl⟩))
  induction x using TwistedDeformSV.induction_on generalizing z with
  | hzero => simp [phiMap_zero]
  | hadd x₁ x₂ ih₁ ih₂ => simp [add_lie, phiMap_add, ih₁ z, ih₂ z]
  | hsmul c x₁ ih => simp [smul_lie, phiMap_smul, ih z]
  | hL n => exact step_right _ (Or.inl ⟨n, rfl⟩) z
  | hY n => exact step_right _ (Or.inr (Or.inl ⟨n, rfl⟩)) z
  | hM n => exact step_right _ (Or.inr (Or.inr ⟨n, rfl⟩)) z

private lemma phiMap_left_inv (lam mu : ℂ) (alpha beta : ℂˣ) (x : TwistedDeformSV lam mu) :
    phiMap lam mu alpha⁻¹ beta⁻¹ (phiMap lam mu alpha beta x) = x := by
  have ha : ∀ n : ℤ, (alpha : ℂ) ^ n ≠ 0 := fun n ↦ zpow_ne_zero n alpha.ne_zero
  have hb : (beta : ℂ) ≠ 0 := beta.ne_zero
  ext n <;> simp only [phiMap, Finsupp.coe_mk, Units.val_inv_eq_inv_val, inv_zpow]
  · field_simp [ha n]
  · field_simp [ha n, hb]
  · field_simp [ha n, hb]

/-- The two-parameter rescaling Lie automorphism `φ_{α,β}` on `TwistedDeformSV lam mu`, acting by
`L_n ↦ α^n L_n`, `Y_n ↦ α^n β Y_n`, and `M_n ↦ α^n β^2 M_n`. -/
noncomputable def phiAut (lam mu : ℂ) (alpha beta : ℂˣ) :
    TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu where
  toFun := phiMap lam mu alpha beta
  invFun := phiMap lam mu alpha⁻¹ beta⁻¹
  left_inv := phiMap_left_inv lam mu alpha beta
  right_inv x := by simpa using phiMap_left_inv lam mu alpha⁻¹ beta⁻¹ x
  map_add' := phiMap_add lam mu alpha beta
  map_smul' := phiMap_smul lam mu alpha beta
  map_lie' := fun {x z} ↦ phiMap_lie lam mu alpha beta x z

@[simp, grind =]
lemma phiAut_l (lam mu : ℂ) (alpha beta : ℂˣ) (x : TwistedDeformSV lam mu) (n : ℤ) :
    (phiAut lam mu alpha beta x).l n = (alpha : ℂ) ^ n * x.l n := by
  rfl

@[simp, grind =]
lemma phiAut_y (lam mu : ℂ) (alpha beta : ℂˣ) (x : TwistedDeformSV lam mu) (n : ℤ) :
    (phiAut lam mu alpha beta x).y n = (alpha : ℂ) ^ n * (beta : ℂ) * x.y n := by
  rfl

@[simp, grind =]
lemma phiAut_m (lam mu : ℂ) (alpha beta : ℂˣ) (x : TwistedDeformSV lam mu) (n : ℤ) :
    (phiAut lam mu alpha beta x).m n = (alpha : ℂ) ^ n * (beta : ℂ) ^ 2 * x.m n := by
  rfl

@[simp]
lemma phiAut_basisL (lam mu : ℂ) (alpha beta : ℂˣ) (n : ℤ) :
    phiAut lam mu alpha beta (basisL lam mu n) = ((alpha : ℂ) ^ n) • basisL lam mu n :=
  phiMap_basisL lam mu alpha beta n

@[simp]
lemma phiAut_basisY (lam mu : ℂ) (alpha beta : ℂˣ) (n : ℤ) :
    phiAut lam mu alpha beta (basisY lam mu n) =
      ((alpha : ℂ) ^ n * (beta : ℂ)) • basisY lam mu n :=
  phiMap_basisY lam mu alpha beta n

@[simp]
lemma phiAut_basisM (lam mu : ℂ) (alpha beta : ℂˣ) (n : ℤ) :
    phiAut lam mu alpha beta (basisM lam mu n) =
      ((alpha : ℂ) ^ n * (beta : ℂ) ^ 2) • basisM lam mu n :=
  phiMap_basisM lam mu alpha beta n

@[simp]
lemma phiAut_one (lam mu : ℂ) : phiAut lam mu 1 1 = 1 := by
  refine LieEquiv.ext fun x ↦ ?_
  ext n <;> simp

lemma phiAut_mul (lam mu : ℂ) (alpha₁ beta₁ alpha₂ beta₂ : ℂˣ) :
    phiAut lam mu alpha₁ beta₁ * phiAut lam mu alpha₂ beta₂ =
      phiAut lam mu (alpha₁ * alpha₂) (beta₁ * beta₂) := by
  refine LieEquiv.ext fun x ↦ ?_
  ext n
  · simp [mul_zpow]; ring
  · simp [mul_zpow]; ring
  · simp [mul_zpow]; ring

@[simp]
lemma phiAut_symm (lam mu : ℂ) (alpha beta : ℂˣ) :
    (phiAut lam mu alpha beta).symm = phiAut lam mu alpha⁻¹ beta⁻¹ :=
  LieEquiv.ext fun _ ↦ rfl

@[simp]
lemma phiAut_inv (lam mu : ℂ) (alpha beta : ℂˣ) :
    (phiAut lam mu alpha beta)⁻¹ = phiAut lam mu alpha⁻¹ beta⁻¹ :=
  LieEquiv.ext fun _ ↦ rfl

lemma phiAut_mem_idealI_iff (lam mu : ℂ) (alpha beta : ℂˣ) {x : TwistedDeformSV lam mu} :
    phiAut lam mu alpha beta x ∈ idealI lam mu ↔ x ∈ idealI lam mu :=
  lieEquiv_preserves_idealI (phiAut lam mu alpha beta)

end PhiAut

/-! ### 2. Nilpotency on `idealI`, `expAdI`, and Baker–Campbell–Hausdorff multiplication -/

section ExpAdI

/-- Elements of `idealM` commute with elements of `idealI`. -/
lemma lie_idealM_idealI {lam mu : ℂ} {u v : TwistedDeformSV lam mu}
    (hu : u ∈ idealM lam mu) (hv : v ∈ idealI lam mu) : ⁅u, v⁆ = 0 := by
  rw [mem_idealM_iff] at hu
  rw [mem_idealI_iff] at hv
  ext k <;> simp [lie_l_apply, lie_y_apply, lie_m_apply, hu.1, hu.2, hv]

private lemma lie_idealI_idealM {lam mu : ℂ} {u v : TwistedDeformSV lam mu}
    (hu : u ∈ idealI lam mu) (hv : v ∈ idealM lam mu) : ⁅u, v⁆ = 0 := by
  rw [← lie_skew u v, lie_idealM_idealI hv hu, neg_zero]

/-- Any Lie bracket of two elements in `idealI` lies in `idealM`. -/
lemma lie_idealI_idealI_mem_idealM {lam mu : ℂ} {u v : TwistedDeformSV lam mu}
    (hu : u ∈ idealI lam mu) (hv : v ∈ idealI lam mu) : ⁅u, v⁆ ∈ idealM lam mu :=
  idealI_bracket_self_le_idealM (LieSubmodule.lie_mem_lie hu hv)

/-- Triple iterated Lie brackets from `idealI` vanish identically. -/
lemma lie_idealI_triple {lam mu : ℂ} {u v w : TwistedDeformSV lam mu}
    (hu : u ∈ idealI lam mu) (hv : v ∈ idealI lam mu) (hw : w ∈ idealI lam mu)
    (x : TwistedDeformSV lam mu) : ⁅u, ⁅v, ⁅w, x⁆⁆⁆ = 0 := by
  have hwx : ⁅w, x⁆ ∈ idealI lam mu := by
    rw [← lie_skew w x]
    exact (idealI lam mu).neg_mem ((idealI lam mu).lie_mem hw)
  have hvwx : ⁅v, ⁅w, x⁆⁆ ∈ idealM lam mu := lie_idealI_idealI_mem_idealM hv hwx
  exact lie_idealI_idealM hu hvwx

/-- For any `z ∈ idealI lam mu`, `ad z` is 3-step nilpotent (`(ad z) ^ 3 = 0`). -/
lemma isNilpotent_ad_of_mem_idealI {lam mu : ℂ} {z : TwistedDeformSV lam mu}
    (hz : z ∈ idealI lam mu) :
    IsNilpotent (LieAlgebra.ad ℂ (TwistedDeformSV lam mu) z) := by
  refine ⟨3, LinearMap.ext fun x ↦ ?_⟩
  simp only [pow_apply_eq_iterate, Function.iterate_succ, Function.iterate_zero,
    Function.comp_apply, id_eq, LieAlgebra.ad_apply, LinearMap.zero_apply]
  exact lie_idealI_triple hz hz hz x

/-- Exponential inner automorphism `exp (ad z)` for `z ∈ idealI lam mu`. -/
noncomputable def expAdI {lam mu : ℂ} (z : TwistedDeformSV lam mu) (hz : z ∈ idealI lam mu) :
    TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu :=
  let := TauCeti.ratLieAlgebra ℂ (TwistedDeformSV lam mu)
  TauCeti.expAd z (isNilpotent_ad_of_mem_idealI hz).exists_pow_apply_eq_zero

/-- Explicit three-term polynomial formula for `expAdI z hz x`. -/
theorem expAdI_apply {lam mu : ℂ} (z : TwistedDeformSV lam mu) (hz : z ∈ idealI lam mu)
    (x : TwistedDeformSV lam mu) :
    expAdI z hz x = x + ⁅z, x⁆ + (1 / 2 : ℂ) • ⁅z, ⁅z, x⁆⁆ := by
  let := TauCeti.ratLieAlgebra ℂ (TwistedDeformSV lam mu)
  have h3 : ⁅z, ⁅z, ⁅z, x⁆⁆⁆ = 0 := lie_idealI_triple hz hz hz x
  have h := TauCeti.expAd_apply_of_lie_lie_lie_eq_zero (K := ℂ)
    (isNilpotent_ad_of_mem_idealI hz).exists_pow_apply_eq_zero h3
  change expAdI z hz x = x + ⁅z, x⁆ + (2⁻¹ : ℚ) • ⁅z, ⁅z, x⁆⁆ at h
  have h2 : (2 : ℕ) • ((2⁻¹ : ℚ) • ⁅z, ⁅z, x⁆⁆) = ⁅z, ⁅z, x⁆⁆ := by
    rw [← Nat.cast_smul_eq_nsmul ℚ 2, smul_smul]; norm_num
  have h2' : (2 : ℂ) • ((2⁻¹ : ℚ) • ⁅z, ⁅z, x⁆⁆) = ⁅z, ⁅z, x⁆⁆ := by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Nat.cast_smul_eq_nsmul ℂ 2, h2]
  rw [h, show (2⁻¹ : ℚ) • ⁅z, ⁅z, x⁆⁆ = (1 / 2 : ℂ) • ⁅z, ⁅z, x⁆⁆ from by
    calc (2⁻¹ : ℚ) • ⁅z, ⁅z, x⁆⁆ = ((1 / 2 : ℂ) * 2) • ((2⁻¹ : ℚ) • ⁅z, ⁅z, x⁆⁆) := by norm_num
      _ = (1 / 2 : ℂ) • ((2 : ℂ) • ((2⁻¹ : ℚ) • ⁅z, ⁅z, x⁆⁆)) := by rw [smul_smul]
      _ = (1 / 2 : ℂ) • ⁅z, ⁅z, x⁆⁆ := by rw [h2']]

/-- Exponential of `0 ∈ idealI` is the identity automorphism. -/
@[simp]
theorem expAdI_zero (lam mu : ℂ) :
    expAdI (0 : TwistedDeformSV lam mu) (idealI lam mu).zero_mem = 1 := by
  refine LieEquiv.ext fun x ↦ ?_
  change expAdI (0 : TwistedDeformSV lam mu) (idealI lam mu).zero_mem x = x
  rw [expAdI_apply]
  simp

/-- Closure of `idealI` under the step-2 Baker–Campbell–Hausdorff bracket `u + v + (1/2) [u, v]`. -/
lemma idealI_bch_mem {lam mu : ℂ} {u v : TwistedDeformSV lam mu}
    (hu : u ∈ idealI lam mu) (hv : v ∈ idealI lam mu) :
    u + v + (1 / 2 : ℂ) • ⁅u, v⁆ ∈ idealI lam mu :=
  (idealI lam mu).add_mem ((idealI lam mu).add_mem hu hv)
    ((idealI lam mu).smul_mem _ (idealM_le_idealI (lie_idealI_idealI_mem_idealM hu hv)))

/-- Exact Baker–Campbell–Hausdorff multiplication law on `expAdI`. -/
theorem expAdI_mul {lam mu : ℂ} {u v : TwistedDeformSV lam mu}
    (hu : u ∈ idealI lam mu) (hv : v ∈ idealI lam mu) :
    expAdI u hu * expAdI v hv =
      expAdI (u + v + (1 / 2 : ℂ) • ⁅u, v⁆) (idealI_bch_mem hu hv) := by
  refine LieEquiv.ext fun x ↦ ?_
  change expAdI u hu (expAdI v hv x) =
    expAdI (u + v + (1 / 2 : ℂ) • ⁅u, v⁆) (idealI_bch_mem hu hv) x
  rw [expAdI_apply, expAdI_apply, expAdI_apply]
  have huv_M : ⁅u, v⁆ ∈ idealM lam mu := lie_idealI_idealI_mem_idealM hu hv
  have hvvx_M : ⁅v, ⁅v, x⁆⁆ ∈ idealM lam mu := by
    refine lie_idealI_idealI_mem_idealM hv ?_
    rw [← lie_skew v x]
    exact (idealI lam mu).neg_mem ((idealI lam mu).lie_mem hv)
  have huvx_M : ⁅⁅u, v⁆, x⁆ ∈ idealM lam mu := by
    rw [← lie_skew ⁅u, v⁆ x]
    exact (idealM lam mu).neg_mem ((idealM lam mu).lie_mem huv_M)
  have huvx_I : ⁅⁅u, v⁆, x⁆ ∈ idealI lam mu := idealM_le_idealI huvx_M
  have hux_I : ⁅u, x⁆ ∈ idealI lam mu := by
    rw [← lie_skew u x]; exact (idealI lam mu).neg_mem ((idealI lam mu).lie_mem hu)
  have hvx_I : ⁅v, x⁆ ∈ idealI lam mu := by
    rw [← lie_skew v x]; exact (idealI lam mu).neg_mem ((idealI lam mu).lie_mem hv)
  have hu_vvx : ⁅u, ⁅v, ⁅v, x⁆⁆⁆ = 0 := lie_idealI_idealM hu hvvx_M
  have huu_vx : ⁅u, ⁅u, ⁅v, x⁆⁆⁆ = 0 := lie_idealI_triple hu hu hv x
  have huv_ux : ⁅⁅u, v⁆, ⁅u, x⁆⁆ = 0 := lie_idealM_idealI huv_M hux_I
  have huv_vx : ⁅⁅u, v⁆, ⁅v, x⁆⁆ = 0 := lie_idealM_idealI huv_M hvx_I
  have huv_uvx : ⁅⁅u, v⁆, ⁅⁅u, v⁆, x⁆⁆ = 0 := lie_idealM_idealI huv_M huvx_I
  have hu_uvx : ⁅u, ⁅⁅u, v⁆, x⁆⁆ = 0 := lie_idealI_idealM hu huvx_M
  have hv_uvx : ⁅v, ⁅⁅u, v⁆, x⁆⁆ = 0 := lie_idealI_idealM hv huvx_M
  have hjac : ⁅⁅u, v⁆, x⁆ = ⁅u, ⁅v, x⁆⁆ - ⁅v, ⁅u, x⁆⁆ := by
    rw [leibniz_lie u v x]; abel
  simp only [lie_add, add_lie, lie_smul, smul_lie, hu_vvx, huu_vx,
    huv_ux, huv_vx, huv_uvx, hu_uvx, hv_uvx, smul_zero, add_zero]
  rw [hjac, smul_sub, smul_add, smul_add, smul_add]
  module

/-- Equivalence-inverse formula for `expAdI z hz`. -/
@[simp]
theorem expAdI_symm {lam mu : ℂ} (z : TwistedDeformSV lam mu) (hz : z ∈ idealI lam mu) :
    (expAdI z hz).symm = expAdI (-z) ((idealI lam mu).neg_mem hz) := by
  let := TauCeti.ratLieAlgebra ℂ (TwistedDeformSV lam mu)
  refine LieEquiv.ext fun x ↦ ?_
  exact DFunLike.congr_fun (TauCeti.expAd_symm (K := ℂ) z
    (isNilpotent_ad_of_mem_idealI hz).exists_pow_apply_eq_zero) x

/-- Group-inverse formula for `expAdI z hz`. -/
@[simp]
theorem expAdI_inv {lam mu : ℂ} (z : TwistedDeformSV lam mu) (hz : z ∈ idealI lam mu) :
    (expAdI z hz)⁻¹ = expAdI (-z) ((idealI lam mu).neg_mem hz) :=
  expAdI_symm z hz

/-- Conjugation of `expAdI z` by an arbitrary Lie automorphism `τ` equals `expAdI (τ z)`. -/
theorem conj_expAdI {lam mu : ℂ}
    (τ : TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu)
    {z : TwistedDeformSV lam mu} (hz : z ∈ idealI lam mu) :
    τ * expAdI z hz * τ⁻¹ = expAdI (τ z) ((lieEquiv_preserves_idealI τ).mpr hz) := by
  let := TauCeti.ratLieAlgebra ℂ (TwistedDeformSV lam mu)
  refine LieEquiv.ext fun x ↦ ?_
  change τ (expAdI z hz (τ.symm x)) = expAdI (τ z) ((lieEquiv_preserves_idealI τ).mpr hz) x
  have hmap := LieHom.map_expAd (K := ℂ) (τ : TwistedDeformSV lam mu →ₗ⁅ℂ⁆ TwistedDeformSV lam mu)
    (isNilpotent_ad_of_mem_idealI hz).exists_pow_apply_eq_zero
    (isNilpotent_ad_of_mem_idealI ((lieEquiv_preserves_idealI τ).mpr hz)).exists_pow_apply_eq_zero
    (τ.symm x)
  change τ (expAdI z hz (τ.symm x)) =
    expAdI (τ z) ((lieEquiv_preserves_idealI τ).mpr hz) (τ (τ.symm x)) at hmap
  simpa using hmap

end ExpAdI

/-! ### 3. Operator exponential `expAddL0Ad` and explicit Magnus factorization -/

section MagnusAndExpAddL0Ad

/-! #### Finite-dimensional support boxes and coordinate Banach spaces -/

/-- A finite support box `(l, y, m)` of degree indices in `ℤ` for elements of `TwistedDeformSV`. -/
@[ext]
structure SupportBox where
  /-- Supported `L`-mode indices. -/
  l : Finset ℤ
  /-- Supported `Y`-mode indices. -/
  y : Finset ℤ
  /-- Supported `M`-mode indices. -/
  m : Finset ℤ

/-- Membership of `x : TwistedDeformSV lam mu` in the coordinate subspace supported on `S`. -/
@[expose] def SupportBox.Contains {lam mu : ℂ} (S : SupportBox)
    (x : TwistedDeformSV lam mu) : Prop :=
  x.l.support ⊆ S.l ∧ x.y.support ⊆ S.y ∧ x.m.support ⊆ S.m

/-- Componentwise inclusion `S₁ ≤ S₂` between support boxes. -/
@[expose] def SupportBox.Sub (S₁ S₂ : SupportBox) : Prop :=
  S₁.l ⊆ S₂.l ∧ S₁.y ⊆ S₂.y ∧ S₁.m ⊆ S₂.m

lemma SupportBox.Contains.mono {lam mu : ℂ} {S₁ S₂ : SupportBox}
    (hsub : S₁.Sub S₂) {x : TwistedDeformSV lam mu} (hx : S₁.Contains x) : S₂.Contains x :=
  ⟨hx.1.trans hsub.1, hx.2.1.trans hsub.2.1, hx.2.2.trans hsub.2.2⟩

lemma SupportBox.Contains.zero {lam mu : ℂ} (S : SupportBox) :
    S.Contains (0 : TwistedDeformSV lam mu) := by
  simp [SupportBox.Contains]

lemma SupportBox.Contains.add {lam mu : ℂ} {S : SupportBox}
    {x z : TwistedDeformSV lam mu} (hx : S.Contains x) (hz : S.Contains z) :
    S.Contains (x + z) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (Finsupp.support_add).trans (Finset.union_subset hx.1 hz.1)
  · exact (Finsupp.support_add).trans (Finset.union_subset hx.2.1 hz.2.1)
  · exact (Finsupp.support_add).trans (Finset.union_subset hx.2.2 hz.2.2)

lemma SupportBox.Contains.smul {lam mu : ℂ} {S : SupportBox} (c : ℂ)
    {x : TwistedDeformSV lam mu} (hx : S.Contains x) : S.Contains (c • x) :=
  ⟨(Finsupp.support_smul).trans hx.1,
   (Finsupp.support_smul).trans hx.2.1,
   (Finsupp.support_smul).trans hx.2.2⟩

/-- Finite-dimensional normed coordinate space `(S.l → ℂ) × (S.y → ℂ) × (S.m → ℂ)`
associated with a support box `S`. -/
abbrev Coord (S : SupportBox) : Type := (S.l → ℂ) × (S.y → ℂ) × (S.m → ℂ)

private noncomputable def finsuppOfFun (s : Finset ℤ) (u : s → ℂ) : ℤ →₀ ℂ :=
  Finsupp.onFinset s (fun k ↦ if hk : k ∈ s then u ⟨k, hk⟩ else 0) fun k hk ↦ by
    by_contra h
    exact hk (dite_eq_right fun hc ↦ False.elim (h hc))

private lemma finsuppOfFun_apply (s : Finset ℤ) (u : s → ℂ) (k : ℤ) :
    finsuppOfFun s u k = if hk : k ∈ s then u ⟨k, hk⟩ else 0 :=
  rfl

private lemma finsuppOfFun_support (s : Finset ℤ) (u : s → ℂ) :
    (finsuppOfFun s u).support ⊆ s :=
  Finsupp.support_onFinset_subset

private lemma finsuppOfFun_add (s : Finset ℤ) (u v : s → ℂ) :
    finsuppOfFun s (u + v) = finsuppOfFun s u + finsuppOfFun s v := by
  ext k
  simp only [finsuppOfFun_apply, Finsupp.coe_add, Pi.add_apply]
  split_ifs <;> simp

private lemma finsuppOfFun_smul (s : Finset ℤ) (c : ℂ) (u : s → ℂ) :
    finsuppOfFun s (c • u) = c • finsuppOfFun s u := by
  ext k
  simp only [finsuppOfFun_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Linear embedding of the finite-dimensional coordinate space `Coord S` into
`TwistedDeformSV lam mu`. -/
noncomputable def embed {lam mu : ℂ} (S : SupportBox) :
    Coord S →ₗ[ℂ] TwistedDeformSV lam mu where
  toFun v := ⟨finsuppOfFun S.l v.1, finsuppOfFun S.y v.2.1, finsuppOfFun S.m v.2.2⟩
  map_add' _ _ := by ext k <;> simp [finsuppOfFun_add]
  map_smul' _ _ := by ext k <;> simp [finsuppOfFun_smul]

/-- Coordinate restriction linear map from `TwistedDeformSV lam mu` to `Coord S`. -/
noncomputable def restrict {lam mu : ℂ} (S : SupportBox) :
    TwistedDeformSV lam mu →ₗ[ℂ] Coord S where
  toFun x := (fun k ↦ x.l k.1, fun k ↦ x.y k.1, fun k ↦ x.m k.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma embed_contains {lam mu : ℂ} (S : SupportBox) (v : Coord S) :
    S.Contains (embed (lam := lam) (mu := mu) S v) :=
  ⟨finsuppOfFun_support _ _, finsuppOfFun_support _ _, finsuppOfFun_support _ _⟩

@[simp]
lemma restrict_embed {lam mu : ℂ} (S : SupportBox) (v : Coord S) :
    restrict (lam := lam) (mu := mu) S (embed S v) = v := by
  refine Prod.ext (funext fun k ↦ ?_) (Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_))
  · change finsuppOfFun S.l v.1 k.1 = v.1 k; simp [finsuppOfFun_apply, k.2]
  · change finsuppOfFun S.y v.2.1 k.1 = v.2.1 k; simp [finsuppOfFun_apply, k.2]
  · change finsuppOfFun S.m v.2.2 k.1 = v.2.2 k; simp [finsuppOfFun_apply, k.2]

lemma embed_restrict {lam mu : ℂ} (S : SupportBox) {x : TwistedDeformSV lam mu}
    (hx : S.Contains x) : embed S (restrict S x) = x := by
  ext k <;> simp only [embed, restrict, LinearMap.coe_mk, AddHom.coe_mk, finsuppOfFun_apply]
  · split_ifs with hk
    · rfl
    · exact (Finsupp.notMem_support_iff.mp fun h ↦ hk (hx.1 h)).symm
  · split_ifs with hk
    · rfl
    · exact (Finsupp.notMem_support_iff.mp fun h ↦ hk (hx.2.1 h)).symm
  · split_ifs with hk
    · rfl
    · exact (Finsupp.notMem_support_iff.mp fun h ↦ hk (hx.2.2 h)).symm

lemma embed_injective {lam mu : ℂ} (S : SupportBox) :
    Function.Injective (embed (lam := lam) (mu := mu) S) := fun _ _ h ↦ by
  have := congrArg (restrict S) h
  rwa [restrict_embed, restrict_embed] at this

/-- Compression of a linear endomorphism of `TwistedDeformSV lam mu` to a continuous linear
endomorphism on the finite-dimensional coordinate Banach space `Coord S`. -/
noncomputable def toCoordCLM {lam mu : ℂ} (S : SupportBox) :
    (TwistedDeformSV lam mu →ₗ[ℂ] TwistedDeformSV lam mu) →ₗ[ℂ] (Coord S →L[ℂ] Coord S) where
  toFun f := ((restrict S).comp (f.comp (embed S))).toContinuousLinearMap
  map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := ContinuousLinearMap.ext fun _ ↦ by simp

lemma toCoordCLM_apply {lam mu : ℂ} (S : SupportBox)
    (f : TwistedDeformSV lam mu →ₗ[ℂ] TwistedDeformSV lam mu) (v : Coord S) :
    toCoordCLM S f v = restrict S (f (embed S v)) := by
  simp [toCoordCLM]

/-- Invariance of the coordinate subspace supported on `S` under a linear endomorphism `f`. -/
@[expose] def IsBoxInvariant {lam mu : ℂ} (S : SupportBox)
    (f : TwistedDeformSV lam mu →ₗ[ℂ] TwistedDeformSV lam mu) : Prop :=
  ∀ ⦃u : TwistedDeformSV lam mu⦄, S.Contains u → S.Contains (f u)

lemma embed_toCoordCLM {lam mu : ℂ} {S : SupportBox}
    {f : TwistedDeformSV lam mu →ₗ[ℂ] TwistedDeformSV lam mu} (hf : IsBoxInvariant S f)
    (v : Coord S) :
    embed S (toCoordCLM S f v) = f (embed S v) := by
  rw [toCoordCLM_apply]
  exact embed_restrict S (hf (embed_contains S v))

private lemma toCoordCLM_mul {lam mu : ℂ} {S : SupportBox}
    (f : TwistedDeformSV lam mu →ₗ[ℂ] TwistedDeformSV lam mu)
    {g : TwistedDeformSV lam mu →ₗ[ℂ] TwistedDeformSV lam mu} (hg : IsBoxInvariant S g) :
    toCoordCLM S f * toCoordCLM S g = toCoordCLM S (f.comp g) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [mul_apply_eq_comp, toCoordCLM_apply, toCoordCLM_apply, toCoordCLM_apply,
    embed_restrict S (hg (embed_contains S v)), LinearMap.comp_apply]

lemma isBoxInvariant_add {lam mu : ℂ} {S : SupportBox}
    {f g : TwistedDeformSV lam mu →ₗ[ℂ] TwistedDeformSV lam mu}
    (hf : IsBoxInvariant S f) (hg : IsBoxInvariant S g) : IsBoxInvariant S (f + g) :=
  fun _ hu ↦ (hf hu).add (hg hu)

lemma isBoxInvariant_smul {lam mu : ℂ} {S : SupportBox} (c : ℂ)
    {f : TwistedDeformSV lam mu →ₗ[ℂ] TwistedDeformSV lam mu} (hf : IsBoxInvariant S f) :
    IsBoxInvariant S (c • f) :=
  fun _ hu ↦ (hf hu).smul c

private noncomputable def finsetAdd (s t : Finset ℤ) : Finset ℤ := Finset.image₂ (· + ·) s t

/-- Enlargement of an initial support box `S₀` that is invariant under `a • ad L_0 + ad z`
as well as `ad (magnusOmega a z t)`. -/
noncomputable def hullFromBox {lam mu : ℂ} (S₀ : SupportBox)
    (z : TwistedDeformSV lam mu) : SupportBox :=
  let yS := S₀.y ∪ finsetAdd S₀.l z.y.support
  { l := S₀.l
    y := yS
    m := S₀.m ∪ finsetAdd S₀.l z.m.support ∪ finsetAdd yS z.y.support }

@[simp]
lemma hullFromBox_zero {lam mu : ℂ} (S₀ : SupportBox) :
    hullFromBox S₀ (0 : TwistedDeformSV lam mu) = S₀ := by
  ext <;> simp [hullFromBox, finsetAdd]

/-- Minimal support box containing an element `x : TwistedDeformSV lam mu`. -/
noncomputable def supportBoxOf {lam mu : ℂ} (x : TwistedDeformSV lam mu) : SupportBox :=
  ⟨x.l.support, x.y.support, x.m.support⟩

lemma supportBoxOf_contains {lam mu : ℂ} (x : TwistedDeformSV lam mu) :
    (supportBoxOf x).Contains x :=
  ⟨Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl⟩

lemma sub_hullFromBox {lam mu : ℂ} (S₀ : SupportBox) (z : TwistedDeformSV lam mu) :
    S₀.Sub (hullFromBox S₀ z) :=
  ⟨Finset.Subset.rfl, Finset.subset_union_left,
   Finset.subset_union_left.trans Finset.subset_union_left⟩

/-- Invariant support box generated by `x` under `a • ad L_0 + ad z`. -/
noncomputable def supportHull {lam mu : ℂ} (x z : TwistedDeformSV lam mu) : SupportBox :=
  hullFromBox (supportBoxOf x) z

lemma supportHull_contains_left {lam mu : ℂ} (x z : TwistedDeformSV lam mu) :
    (supportHull x z).Contains x :=
  (supportBoxOf_contains x).mono (sub_hullFromBox _ z)

lemma isBoxInvariant_ad_basisL_zero (lam mu : ℂ) (S : SupportBox) :
    IsBoxInvariant S (LieAlgebra.ad ℂ (TwistedDeformSV lam mu) (basisL lam mu 0)) := by
  intro u hu
  refine ⟨fun k hk ↦ hu.1 ?_, fun k hk ↦ hu.2.1 ?_, fun k hk ↦ hu.2.2 ?_⟩ <;>
    rw [Finsupp.mem_support_iff] at hk ⊢ <;> intro h0 <;> apply hk
  · change ⁅basisL lam mu 0, u⁆.l k = 0; simp [h0]
  · change ⁅basisL lam mu 0, u⁆.y k = 0; simp [h0]
  · change ⁅basisL lam mu 0, u⁆.m k = 0; simp [h0]

private lemma isBoxInvariant_phiAut (lam mu : ℂ) (alpha beta : ℂˣ) (S : SupportBox) :
    IsBoxInvariant S (phiAut lam mu alpha beta).toLinearEquiv.toLinearMap := by
  intro u hu
  refine ⟨fun k hk ↦ hu.1 ?_, fun k hk ↦ hu.2.1 ?_, fun k hk ↦ hu.2.2 ?_⟩ <;>
    rw [Finsupp.mem_support_iff] at hk ⊢ <;> intro h0 <;> apply hk
  · change (phiAut lam mu alpha beta u).l k = 0; simp [h0]
  · change (phiAut lam mu alpha beta u).y k = 0; simp [h0]
  · change (phiAut lam mu alpha beta u).m k = 0; simp [h0]

private def BoxBracketCond {lam mu : ℂ} (z w : TwistedDeformSV lam mu) : Prop :=
  w.l = 0 ∧ w.y.support ⊆ z.y.support ∧
    w.m.support ⊆ z.m.support ∪ finsetAdd z.y.support z.y.support

private lemma boxBracketCond_self {lam mu : ℂ} {z : TwistedDeformSV lam mu}
    (hz : z ∈ idealI lam mu) : BoxBracketCond z z :=
  ⟨mem_idealI_iff.mp hz, Finset.Subset.rfl, Finset.subset_union_left⟩

private lemma boxBracketCond_zero {lam mu : ℂ} (z : TwistedDeformSV lam mu) :
    BoxBracketCond z 0 := by
  simp [BoxBracketCond]

private lemma boxBracketCond_add {lam mu : ℂ} {z w₁ w₂ : TwistedDeformSV lam mu}
    (h₁ : BoxBracketCond z w₁) (h₂ : BoxBracketCond z w₂) : BoxBracketCond z (w₁ + w₂) := by
  refine ⟨by simp [h₁.1, h₂.1], ?_, ?_⟩
  · exact (Finsupp.support_add).trans (Finset.union_subset h₁.2.1 h₂.2.1)
  · exact (Finsupp.support_add).trans (Finset.union_subset h₁.2.2 h₂.2.2)

private lemma boxBracketCond_smul {lam mu : ℂ} {z w : TwistedDeformSV lam mu} (c : ℂ)
    (h : BoxBracketCond z w) : BoxBracketCond z (c • w) :=
  ⟨by simp [h.1], (Finsupp.support_smul).trans h.2.1, (Finsupp.support_smul).trans h.2.2⟩

private lemma boxBracketCond_sum {lam mu : ℂ} (z : TwistedDeformSV lam mu) {ι : Type*}
    (s : Finset ι) (f : ι → TwistedDeformSV lam mu) (hf : ∀ i ∈ s, BoxBracketCond z (f i)) :
    BoxBracketCond z (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [boxBracketCond_zero]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact boxBracketCond_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma boxBracketCond_basisY {lam mu : ℂ} {z : TwistedDeformSV lam mu} {i : ℤ}
    (hi : i ∈ z.y.support) : BoxBracketCond z (basisY lam mu i) := by
  refine ⟨rfl, ?_, by simp⟩
  exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr hi)

private lemma boxBracketCond_basisM {lam mu : ℂ} {z : TwistedDeformSV lam mu} {j : ℤ}
    (hj : j ∈ z.m.support) : BoxBracketCond z (basisM lam mu j) := by
  refine ⟨rfl, by simp, ?_⟩
  exact Finsupp.support_single_subset.trans
    (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hj))

private lemma boxBracketCond_basisM_add {lam mu : ℂ} {z : TwistedDeformSV lam mu} {i j : ℤ}
    (hi : i ∈ z.y.support) (hj : j ∈ z.y.support) :
    BoxBracketCond z (basisM lam mu (i + j)) := by
  refine ⟨rfl, by simp, ?_⟩
  refine Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr ?_)
  exact Finset.mem_union_right _ (Finset.mem_image₂.mpr ⟨i, hi, j, hj, rfl⟩)

private lemma isBoxInvariant_ad_of_boxBracketCond {lam mu : ℂ} (S₀ : SupportBox)
    {z w : TwistedDeformSV lam mu} (hw : BoxBracketCond z w) :
    IsBoxInvariant (hullFromBox S₀ z) (LieAlgebra.ad ℂ (TwistedDeformSV lam mu) w) := by
  set S := hullFromBox S₀ z
  have hySub : finsetAdd S.l z.y.support ⊆ S.y := Finset.subset_union_right
  have hmSub1 : finsetAdd S.l z.m.support ⊆ S.m :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have hmSub2 : finsetAdd S.y z.y.support ⊆ S.m := Finset.subset_union_right
  intro u hu
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [Finsupp.mem_support_iff] at hk
    exfalso; apply hk
    change ⁅w, u⁆.l k = 0
    rw [lie_l_apply, hw.1]
    simp
  · intro k hk
    rw [Finsupp.mem_support_iff] at hk
    change ⁅w, u⁆.y k ≠ 0 at hk
    rw [lie_y_apply, hw.1, Finsupp.sum_zero_index, zero_add] at hk
    rw [Finsupp.sum] at hk
    obtain ⟨i, hi, hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    rw [Finsupp.sum] at hi'
    obtain ⟨j, hj, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi'
    split_ifs at hj' with hij
    · apply hySub
      rw [finsetAdd, Finset.mem_image₂]
      exact ⟨j, hu.1 hj, i, hw.2.1 hi, by omega⟩
    · exact absurd rfl hj'
  · intro k hk
    rw [Finsupp.mem_support_iff] at hk
    change ⁅w, u⁆.m k ≠ 0 at hk
    rw [lie_m_apply, hw.1, Finsupp.sum_zero_index, zero_add] at hk
    by_cases hwm : (w.m.sum fun i a ↦ u.l.sum fun j b ↦
        if i + j = k then a * b * -((i : ℂ) - lam * j + 2 * mu) else 0) = 0
    · rw [hwm, zero_add, Finsupp.sum] at hk
      obtain ⟨i, hi, hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
      rw [Finsupp.sum] at hi'
      obtain ⟨j, hj, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi'
      split_ifs at hj' with hij
      · exact hmSub2 (Finset.mem_image₂.mpr ⟨j, hu.2.1 hj, i, hw.2.1 hi, by omega⟩)
      · exact absurd rfl hj'
    · rw [Finsupp.sum] at hwm
      obtain ⟨i, hi, hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hwm
      rw [Finsupp.sum] at hi'
      obtain ⟨j, hj, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi'
      split_ifs at hj' with hij
      · rcases Finset.mem_union.mp (hw.2.2 hi) with him | hiy
        · exact hmSub1 (Finset.mem_image₂.mpr ⟨j, hu.1 hj, i, him, by omega⟩)
        · rw [finsetAdd, Finset.mem_image₂] at hiy
          obtain ⟨i₁, hi₁, i₂, hi₂, rfl⟩ := hiy
          have hji₁ : j + i₁ ∈ S.y :=
            hySub (Finset.mem_image₂.mpr ⟨j, hu.1 hj, i₁, hi₁, rfl⟩)
          exact hmSub2 (Finset.mem_image₂.mpr ⟨j + i₁, hji₁, i₂, hi₂, by omega⟩)
      · exact absurd rfl hj'

lemma isBoxInvariant_adOp {lam mu : ℂ} (S₀ : SupportBox) (a : ℂ)
    {z : TwistedDeformSV lam mu} (hz : z ∈ idealI lam mu) :
    IsBoxInvariant (hullFromBox S₀ z)
      (a • LieAlgebra.ad ℂ (TwistedDeformSV lam mu) (basisL lam mu 0) +
        LieAlgebra.ad ℂ (TwistedDeformSV lam mu) z) :=
  isBoxInvariant_add (isBoxInvariant_smul a (isBoxInvariant_ad_basisL_zero lam mu _))
    (isBoxInvariant_ad_of_boxBracketCond S₀ (boxBracketCond_self hz))

private lemma isBoxInvariant_expAdI_of_boxBracketCond {lam mu : ℂ} (S₀ : SupportBox)
    {z w : TwistedDeformSV lam mu} (hw : BoxBracketCond z w) (hwI : w ∈ idealI lam mu) :
    IsBoxInvariant (hullFromBox S₀ z) (expAdI w hwI).toLinearEquiv.toLinearMap := by
  intro u hu
  change (hullFromBox S₀ z).Contains (expAdI w hwI u)
  rw [expAdI_apply]
  have hw_inv := isBoxInvariant_ad_of_boxBracketCond S₀ hw
  exact (hu.add (hw_inv hu)).add ((hw_inv (hw_inv hu)).smul _)

/-! #### Explicit Magnus generator `magnusOmega` and derivative tools -/

private noncomputable def expInt (c t : ℂ) : ℂ :=
  if c = 0 then t else (Complex.exp (c * t) - 1) / c

private lemma expInt_zero_right (c : ℂ) : expInt c 0 = 0 := by
  simp [expInt]

private lemma expInt_zero_left (t : ℂ) : expInt 0 t = t := by
  simp [expInt]

private lemma hasDerivAt_expInt (c t : ℂ) :
    HasDerivAt (fun s ↦ expInt c s) (Complex.exp (c * t)) t := by
  by_cases hc : c = 0
  · subst hc
    simpa [expInt] using hasDerivAt_id' t
  · have h1 : HasDerivAt (fun s : ℂ ↦ c * s) c t := by
      simpa using (hasDerivAt_id' t).const_mul c
    have h2 : HasDerivAt (fun s ↦ (Complex.exp (c * s) - 1) / c)
        ((Complex.exp (c * t) * c) / c) t := by
      simpa using (h1.cexp.sub_const 1).div_const c
    have hEq : (fun s ↦ expInt c s) = fun s ↦ (Complex.exp (c * s) - 1) / c :=
      funext fun s ↦ ite_eq_right fun h ↦ absurd h hc
    rw [hEq, mul_div_cancel_right₀ _ hc] at *
    exact h2

private noncomputable def expMulInt (c₁ c₂ t : ℂ) : ℂ :=
  if c₂ = 0 then
    if c₁ = 0 then t ^ 2 / 2
    else ((c₁ * t - 1) * Complex.exp (c₁ * t) + 1) / c₁ ^ 2
  else
    (expInt (c₁ + c₂) t - expInt c₁ t) / c₂

private lemma expMulInt_zero_right (c₁ c₂ : ℂ) : expMulInt c₁ c₂ 0 = 0 := by
  by_cases hc₂ : c₂ = 0 <;> by_cases hc₁ : c₁ = 0 <;>
    simp [expMulInt, hc₁, hc₂, expInt_zero_right]

private lemma hasDerivAt_expMulInt (c₁ c₂ t : ℂ) :
    HasDerivAt (fun s ↦ expMulInt c₁ c₂ s) (Complex.exp (c₁ * t) * expInt c₂ t) t := by
  by_cases hc₂ : c₂ = 0
  · subst hc₂
    rw [expInt_zero_left]
    by_cases hc₁ : c₁ = 0
    · subst hc₁
      have hEq : (fun s ↦ expMulInt 0 0 s) = fun s ↦ s ^ 2 / 2 :=
        funext fun s ↦ by simp [expMulInt]
      rw [hEq, zero_mul, Complex.exp_zero, one_mul]
      convert (hasDerivAt_pow 2 t).div_const 2 using 1
      ring
    · have hEq : (fun s ↦ expMulInt c₁ 0 s) =
          fun s ↦ ((c₁ * s - 1) * Complex.exp (c₁ * s) + 1) / c₁ ^ 2 :=
        funext fun s ↦ by simp [expMulInt, hc₁]
      rw [hEq]
      have hf₁ : HasDerivAt (fun s : ℂ ↦ c₁ * s - 1) c₁ t := by
        simpa using ((hasDerivAt_id' t).const_mul c₁).sub_const 1
      have hf₂ : HasDerivAt (fun s : ℂ ↦ Complex.exp (c₁ * s)) (Complex.exp (c₁ * t) * c₁) t :=
        (by simpa using (hasDerivAt_id' t).const_mul c₁ :
          HasDerivAt (fun s : ℂ ↦ c₁ * s) c₁ t).cexp
      convert ((hf₁.mul hf₂).add_const 1).div_const (c₁ ^ 2) using 1
      field_simp [hc₁]
      ring
  · have hEq : (fun s ↦ expMulInt c₁ c₂ s) =
        fun s ↦ (expInt (c₁ + c₂) s - expInt c₁ s) / c₂ :=
      funext fun s ↦ by simp [expMulInt, hc₂]
    rw [hEq]
    convert ((hasDerivAt_expInt (c₁ + c₂) t).sub (hasDerivAt_expInt c₁ t)).div_const c₂ using 1
    rw [expInt, ite_eq_right fun h ↦ absurd h hc₂]
    have hexp : Complex.exp ((c₁ + c₂) * t) = Complex.exp (c₁ * t) * Complex.exp (c₂ * t) := by
      rw [add_mul, Complex.exp_add]
    rw [hexp]
    field_simp [hc₂]

private noncomputable def magnusA {lam mu : ℂ} (a : ℂ) (z : TwistedDeformSV lam mu) (t : ℂ) :
    TwistedDeformSV lam mu :=
  (∑ i ∈ z.y.support, (z.y i * expInt (-((i : ℂ) + mu) * a) t) • basisY lam mu i) +
    (∑ j ∈ z.m.support, (z.m j * expInt (-((j : ℂ) + 2 * mu) * a) t) • basisM lam mu j)

private noncomputable def magnusB {lam mu : ℂ} (a : ℂ) (z : TwistedDeformSV lam mu) (t : ℂ) :
    TwistedDeformSV lam mu :=
  ∑ i ∈ z.y.support, ∑ j ∈ z.y.support,
    ((1 / 2 : ℂ) * z.y i * z.y j * ((j - i : ℤ) : ℂ) *
      expMulInt (-((i : ℂ) + mu) * a) (-((j : ℂ) + mu) * a) t) • basisM lam mu (i + j)

/-- Explicit Magnus Lie-algebra element $\Omega(t) \in \mathcal{I}$ such that
$\exp(t (a\,\mathrm{ad}\,L_0 + \mathrm{ad}\,z)) = P(t) \circ \exp(\mathrm{ad}\,\Omega(t))$. -/
noncomputable def magnusOmega {lam mu : ℂ} (a : ℂ) (z : TwistedDeformSV lam mu) (t : ℂ) :
    TwistedDeformSV lam mu :=
  magnusA a z t + magnusB a z t

private lemma magnusA_zero {lam mu : ℂ} (a : ℂ) (z : TwistedDeformSV lam mu) :
    magnusA a z 0 = 0 := by
  simp [magnusA, expInt_zero_right]

private lemma magnusB_zero {lam mu : ℂ} (a : ℂ) (z : TwistedDeformSV lam mu) :
    magnusB a z 0 = 0 := by
  simp [magnusB, expMulInt_zero_right]

/-- `magnusOmega a z 0 = 0`. -/
lemma magnusOmega_zero {lam mu : ℂ} (a : ℂ) (z : TwistedDeformSV lam mu) :
    magnusOmega a z 0 = 0 := by
  simp [magnusOmega, magnusA_zero, magnusB_zero]

private lemma magnusA_boxBracketCond {lam mu : ℂ} (a : ℂ) (z : TwistedDeformSV lam mu) (t : ℂ) :
    BoxBracketCond z (magnusA a z t) := by
  refine boxBracketCond_add ?_ ?_
  · refine boxBracketCond_sum z _ _ fun _ hi ↦ boxBracketCond_smul _ (boxBracketCond_basisY hi)
  · refine boxBracketCond_sum z _ _ fun _ hj ↦ boxBracketCond_smul _ (boxBracketCond_basisM hj)

private lemma magnusB_mem_idealM {lam mu : ℂ} (a : ℂ) (z : TwistedDeformSV lam mu) (t : ℂ) :
    magnusB a z t ∈ idealM lam mu :=
  Submodule.sum_mem _ fun _ _ ↦ Submodule.sum_mem _ fun _ _ ↦
    (idealM lam mu).smul_mem _ (basisM_mem_idealM _)

private lemma magnusB_boxBracketCond {lam mu : ℂ} (a : ℂ) (z : TwistedDeformSV lam mu) (t : ℂ) :
    BoxBracketCond z (magnusB a z t) :=
  boxBracketCond_sum z _ _ fun i hi ↦
    boxBracketCond_sum z _ _ fun j hj ↦
      boxBracketCond_smul _ (boxBracketCond_basisM_add (i := i) (j := j) hi hj)

private lemma magnusOmega_boxBracketCond {lam mu : ℂ} (a : ℂ)
    (z : TwistedDeformSV lam mu) (t : ℂ) :
    BoxBracketCond z (magnusOmega a z t) :=
  boxBracketCond_add (magnusA_boxBracketCond a z t) (magnusB_boxBracketCond a z t)

/-- `magnusOmega a z t` always lies in the solvable ideal `idealI lam mu`. -/
lemma magnusOmega_mem_idealI {lam mu : ℂ} (a : ℂ) {z : TwistedDeformSV lam mu}
    (_hz : z ∈ idealI lam mu) (t : ℂ) :
    magnusOmega a z t ∈ idealI lam mu :=
  mem_idealI_iff.mpr (magnusOmega_boxBracketCond a z t).1

/-- At `a = 0` and `t = 1`, `magnusOmega 0 z 1 = z` for all `z ∈ idealI lam mu`. -/
lemma magnusOmega_zero_left {lam mu : ℂ} {z : TwistedDeformSV lam mu}
    (hz : z ∈ idealI lam mu) :
    magnusOmega (0 : ℂ) z 1 = z := by
  rw [mem_idealI_iff] at hz
  have hA : magnusA (0 : ℂ) z 1 = z := by
    simp only [magnusA, mul_zero, expInt_zero_left, mul_one]
    conv_rhs => rw [eq_sum_basis z]
    have hzl : z.l.support = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦
      Finsupp.mem_support_iff.mp hk (congrArg (fun f : ℤ →₀ ℂ ↦ f k) hz)
    rw [hzl, Finset.sum_empty, zero_add]
  have hB : magnusB (0 : ℂ) z 1 = 0 := by
    let yPart : TwistedDeformSV lam mu := ∑ i ∈ z.y.support, z.y i • basisY lam mu i
    have hexpand : ⁅yPart, yPart⁆ =
        ∑ i ∈ z.y.support, ∑ j ∈ z.y.support,
          (z.y i * z.y j * ((j - i : ℤ) : ℂ)) • basisM lam mu (i + j) := by
      rw [sum_lie]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [lie_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [smul_lie, lie_smul, lie_basisY_basisY, smul_smul]; congr 1; ring
    have hB_eq : magnusB (0 : ℂ) z 1 = (1 / 4 : ℂ) • ⁅yPart, yPart⁆ := by
      rw [hexpand, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [mul_zero, expMulInt, ↓reduceIte, one_pow, smul_smul]
      congr 1; ring
    rw [hB_eq, lie_self, smul_zero]
  rw [magnusOmega, hA, hB, add_zero]

/-- At `z = 0`, `magnusOmega a 0 t = 0`. -/
lemma magnusOmega_zero_right {lam mu : ℂ} (a t : ℂ) :
    magnusOmega a (0 : TwistedDeformSV lam mu) t = 0 := by
  simp [magnusOmega, magnusA, magnusB]

/-- Complex exponential unit `exp(w) ∈ ℂˣ`. -/
noncomputable def expUnit (w : ℂ) : ℂˣ :=
  Units.mk0 (Complex.exp w) (Complex.exp_ne_zero w)

@[simp]
lemma expUnit_coe (w : ℂ) : ((expUnit w : ℂˣ) : ℂ) = Complex.exp w := by
  rfl

private noncomputable def magnusP (lam mu a t : ℂ) :
    TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu :=
  phiAut lam mu (expUnit (t * a)) (expUnit (t * a * mu))

private lemma magnusP_mul (lam mu a s t : ℂ) :
    magnusP lam mu a s * magnusP lam mu a t = magnusP lam mu a (s + t) := by
  simp only [magnusP, phiAut_mul]
  congr 1 <;> ext <;> simp [← Complex.exp_add, add_mul]

private lemma magnusP_zero (lam mu a : ℂ) : magnusP lam mu a 0 = 1 := by
  simp [magnusP, expUnit]

private lemma magnusP_basisL (lam mu a t : ℂ) (n : ℤ) :
    magnusP lam mu a t (basisL lam mu n) =
      Complex.exp ((n : ℂ) * a * t) • basisL lam mu n := by
  simp only [magnusP, phiAut_basisL, expUnit_coe, ← Complex.exp_int_mul]
  congr 2; ring

private lemma magnusP_basisY (lam mu a t : ℂ) (i : ℤ) :
    magnusP lam mu a t (basisY lam mu i) =
      Complex.exp (((i : ℂ) + mu) * a * t) • basisY lam mu i := by
  simp only [magnusP, phiAut_basisY, expUnit_coe, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 2; ring

private lemma magnusP_basisM (lam mu a t : ℂ) (j : ℤ) :
    magnusP lam mu a t (basisM lam mu j) =
      Complex.exp (((j : ℂ) + 2 * mu) * a * t) • basisM lam mu j := by
  simp only [magnusP, phiAut_basisM, expUnit_coe, ← Complex.exp_int_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma magnusP_neg_apply {lam mu : ℂ} (a t : ℂ) {z : TwistedDeformSV lam mu}
    (hz : z ∈ idealI lam mu) :
    magnusP lam mu a (-t) z =
      (∑ i ∈ z.y.support,
        (z.y i * Complex.exp (-((i : ℂ) + mu) * a * t)) • basisY lam mu i) +
      (∑ j ∈ z.m.support,
        (z.m j * Complex.exp (-((j : ℂ) + 2 * mu) * a * t)) • basisM lam mu j) := by
  rw [mem_idealI_iff] at hz
  have hz' : z = (∑ i ∈ z.y.support, z.y i • basisY lam mu i) +
      (∑ j ∈ z.m.support, z.m j • basisM lam mu j) := by
    conv_lhs => rw [eq_sum_basis z]
    have hzl : z.l.support = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦
      Finsupp.mem_support_iff.mp hk (congrArg (fun f : ℤ →₀ ℂ ↦ f k) hz)
    rw [hzl, Finset.sum_empty, zero_add]
  conv_lhs => rw [hz']
  rw [map_add, map_sum, map_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
  · rw [map_smul, magnusP_basisY, smul_smul]
    congr 1; rw [show ((k : ℂ) + mu) * a * (-t) = -((k : ℂ) + mu) * a * t by ring]
  · rw [map_smul, magnusP_basisM, smul_smul]
    congr 1; rw [show ((k : ℂ) + 2 * mu) * a * (-t) = -((k : ℂ) + 2 * mu) * a * t by ring]

private lemma magnusP_neg_boxBracketCond {lam mu : ℂ} (a t : ℂ) {z : TwistedDeformSV lam mu}
    (hz : z ∈ idealI lam mu) :
    BoxBracketCond z (magnusP lam mu a (-t) z) := by
  rw [magnusP_neg_apply a t hz]
  refine boxBracketCond_add ?_ ?_
  · exact boxBracketCond_sum z _ _ fun _ hi ↦ boxBracketCond_smul _ (boxBracketCond_basisY hi)
  · exact boxBracketCond_sum z _ _ fun _ hj ↦ boxBracketCond_smul _ (boxBracketCond_basisM hj)

private noncomputable def magnusBDeriv {lam mu : ℂ} (a : ℂ) (z : TwistedDeformSV lam mu)
    (t : ℂ) : TwistedDeformSV lam mu :=
  ∑ i ∈ z.y.support, ∑ j ∈ z.y.support,
    ((1 / 2 : ℂ) * z.y i * z.y j * ((j - i : ℤ) : ℂ) *
      (Complex.exp (-((i : ℂ) + mu) * a * t) * expInt (-((j : ℂ) + mu) * a) t)) •
      basisM lam mu (i + j)

private lemma lie_sum_eq_zero {lam mu : ℂ} {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : ι → TwistedDeformSV lam mu) (g : κ → TwistedDeformSV lam mu)
    (h : ∀ i ∈ s, ∀ j ∈ t, ⁅f i, g j⁆ = 0) :
    ⁅∑ i ∈ s, f i, ∑ j ∈ t, g j⁆ = 0 := by
  rw [sum_lie]; exact Finset.sum_eq_zero fun i hi ↦ by
    rw [lie_sum]; exact Finset.sum_eq_zero fun j hj ↦ h i hi j hj

private lemma magnusBDeriv_eq {lam mu : ℂ} (a : ℂ) {z : TwistedDeformSV lam mu}
    (hz : z ∈ idealI lam mu) (t : ℂ) :
    magnusBDeriv a z t = (1 / 2 : ℂ) • ⁅magnusP lam mu a (-t) z, magnusA a z t⁆ := by
  rw [magnusP_neg_apply a t hz, add_lie]
  simp only [magnusA, lie_add]
  have h1 : ⁅∑ i ∈ z.y.support, (z.y i * Complex.exp (-((i : ℂ) + mu) * a * t)) • basisY lam mu i,
      ∑ j ∈ z.y.support, (z.y j * expInt (-((j : ℂ) + mu) * a) t) • basisY lam mu j⁆ =
      ∑ i ∈ z.y.support, ∑ j ∈ z.y.support,
        (z.y i * z.y j * ((j - i : ℤ) : ℂ) *
          (Complex.exp (-((i : ℂ) + mu) * a * t) * expInt (-((j : ℂ) + mu) * a) t)) •
          basisM lam mu (i + j) := by
    rw [sum_lie]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lie_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [smul_lie, lie_smul, lie_basisY_basisY, smul_smul]; congr 1; ring
  have h2 := lie_sum_eq_zero z.y.support z.m.support
    (fun i ↦ (z.y i * Complex.exp (-((i : ℂ) + mu) * a * t)) • basisY lam mu i)
    (fun j ↦ (z.m j * expInt (-((j : ℂ) + 2 * mu) * a) t) • basisM lam mu j)
    fun _ _ _ _ ↦ by simp [smul_lie, lie_smul]
  have h3 := lie_sum_eq_zero z.m.support z.y.support
    (fun j ↦ (z.m j * Complex.exp (-((j : ℂ) + 2 * mu) * a * t)) • basisM lam mu j)
    (fun j ↦ (z.y j * expInt (-((j : ℂ) + mu) * a) t) • basisY lam mu j)
    fun _ _ _ _ ↦ by simp [smul_lie, lie_smul]
  have h4 := lie_sum_eq_zero z.m.support z.m.support
    (fun j ↦ (z.m j * Complex.exp (-((j : ℂ) + 2 * mu) * a * t)) • basisM lam mu j)
    (fun j ↦ (z.m j * expInt (-((j : ℂ) + 2 * mu) * a) t) • basisM lam mu j)
    fun _ _ _ _ ↦ by simp [smul_lie, lie_smul]
  rw [h1, h2, h3, h4, add_zero, add_zero, add_zero, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul]; congr 1; ring

private lemma magnusBDeriv_mem_idealM {lam mu : ℂ} (a : ℂ) (z : TwistedDeformSV lam mu) (t : ℂ) :
    magnusBDeriv a z t ∈ idealM lam mu :=
  Submodule.sum_mem _ fun _ _ ↦ Submodule.sum_mem _ fun _ _ ↦
    (idealM lam mu).smul_mem _ (basisM_mem_idealM _)

private lemma magnusBDeriv_boxBracketCond {lam mu : ℂ} (a : ℂ) (z : TwistedDeformSV lam mu)
    (t : ℂ) : BoxBracketCond z (magnusBDeriv a z t) :=
  boxBracketCond_sum z _ _ fun i hi ↦
    boxBracketCond_sum z _ _ fun j hj ↦
      boxBracketCond_smul _ (boxBracketCond_basisM_add (i := i) (j := j) hi hj)

/-! #### Differentiability on `Coord S` and the Magnus identity -/

private noncomputable def projL {lam mu : ℂ} (n : ℤ) :
    TwistedDeformSV lam mu →ₗ[ℂ] TwistedDeformSV lam mu where
  toFun x := x.l n • basisL lam mu n
  map_add' _ _ := by simp [add_smul]
  map_smul' _ _ := by simp [smul_smul]

@[simp] private lemma projL_apply {lam mu : ℂ} (n : ℤ) (x : TwistedDeformSV lam mu) :
    projL (lam := lam) (mu := mu) n x = x.l n • basisL lam mu n := rfl

private noncomputable def projY {lam mu : ℂ} (i : ℤ) :
    TwistedDeformSV lam mu →ₗ[ℂ] TwistedDeformSV lam mu where
  toFun x := x.y i • basisY lam mu i
  map_add' _ _ := by simp [add_smul]
  map_smul' _ _ := by simp [smul_smul]

@[simp] private lemma projY_apply {lam mu : ℂ} (i : ℤ) (x : TwistedDeformSV lam mu) :
    projY (lam := lam) (mu := mu) i x = x.y i • basisY lam mu i := rfl

private noncomputable def projM {lam mu : ℂ} (j : ℤ) :
    TwistedDeformSV lam mu →ₗ[ℂ] TwistedDeformSV lam mu where
  toFun x := x.m j • basisM lam mu j
  map_add' _ _ := by simp [add_smul]
  map_smul' _ _ := by simp [smul_smul]

@[simp] private lemma projM_apply {lam mu : ℂ} (j : ℤ) (x : TwistedDeformSV lam mu) :
    projM (lam := lam) (mu := mu) j x = x.m j • basisM lam mu j := rfl

private lemma support_smul_single_subset (s : Finset ℤ) (c : ℂ) (n : ℤ) (h : c ≠ 0 → n ∈ s) :
    (c • Finsupp.single n (1 : ℂ)).support ⊆ s := by
  by_cases hc : c = 0
  · simp [hc]
  · exact Finsupp.support_smul.trans
      (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr (h hc)))

private lemma isBoxInvariant_projL {lam mu : ℂ} (S : SupportBox) (n : ℤ) :
    IsBoxInvariant S (projL (lam := lam) (mu := mu) n) := fun u hu ↦
  ⟨support_smul_single_subset S.l (u.l n) n fun h ↦ hu.1 (Finsupp.mem_support_iff.mpr h),
   by change (u.l n • basisL lam mu n).y.support ⊆ S.y; simp,
   by change (u.l n • basisL lam mu n).m.support ⊆ S.m; simp⟩

private lemma isBoxInvariant_projY {lam mu : ℂ} (S : SupportBox) (i : ℤ) :
    IsBoxInvariant S (projY (lam := lam) (mu := mu) i) := fun u hu ↦
  ⟨by change (u.y i • basisY lam mu i).l.support ⊆ S.l; simp,
   support_smul_single_subset S.y (u.y i) i fun h ↦ hu.2.1 (Finsupp.mem_support_iff.mpr h),
   by change (u.y i • basisY lam mu i).m.support ⊆ S.m; simp⟩

private lemma isBoxInvariant_projM {lam mu : ℂ} (S : SupportBox) (j : ℤ) :
    IsBoxInvariant S (projM (lam := lam) (mu := mu) j) := fun u hu ↦
  ⟨by change (u.m j • basisM lam mu j).l.support ⊆ S.l; simp,
   by change (u.m j • basisM lam mu j).y.support ⊆ S.y; simp,
   support_smul_single_subset S.m (u.m j) j fun h ↦ hu.2.2 (Finsupp.mem_support_iff.mpr h)⟩

private lemma isBoxInvariant_magnusP (lam mu a t : ℂ) (S : SupportBox) :
    IsBoxInvariant S (magnusP lam mu a t).toLinearEquiv.toLinearMap :=
  isBoxInvariant_phiAut lam mu _ _ S

private noncomputable def magnusPCLM {lam mu : ℂ} (S : SupportBox) (a t : ℂ) :
    Coord S →L[ℂ] Coord S :=
  toCoordCLM S (magnusP lam mu a t).toLinearEquiv.toLinearMap

private lemma magnusPCLM_eq_sum {lam mu : ℂ} (S : SupportBox) (a t : ℂ) :
    magnusPCLM (lam := lam) (mu := mu) S a t =
      (∑ n ∈ S.l, Complex.exp ((n : ℂ) * a * t) •
        toCoordCLM (lam := lam) (mu := mu) S (projL (lam := lam) (mu := mu) n)) +
      (∑ i ∈ S.y, Complex.exp (((i : ℂ) + mu) * a * t) •
        toCoordCLM (lam := lam) (mu := mu) S (projY (lam := lam) (mu := mu) i)) +
      (∑ j ∈ S.m, Complex.exp (((j : ℂ) + 2 * mu) * a * t) •
        toCoordCLM (lam := lam) (mu := mu) S (projM (lam := lam) (mu := mu) j)) := by
  refine ContinuousLinearMap.ext fun v ↦ embed_injective (lam := lam) (mu := mu) S ?_
  simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply, map_add, map_sum, map_smul,
    magnusPCLM]
  rw [embed_toCoordCLM (isBoxInvariant_magnusP lam mu a t S)]
  have hx : S.Contains (embed (lam := lam) (mu := mu) S v) := embed_contains S v
  have hemb : embed (lam := lam) (mu := mu) S v =
      (∑ n ∈ S.l, projL (lam := lam) (mu := mu) n (embed S v)) +
      (∑ i ∈ S.y, projY (lam := lam) (mu := mu) i (embed S v)) +
      (∑ j ∈ S.m, projM (lam := lam) (mu := mu) j (embed S v)) := by
    conv_lhs => rw [eq_sum_basis (embed (lam := lam) (mu := mu) S v)]
    simp only [projL_apply, projY_apply, projM_apply]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · exact Finset.sum_subset hx.1 fun n _ hn ↦ by simp [Finsupp.notMem_support_iff.mp hn]
    · exact Finset.sum_subset hx.2.1 fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]
    · exact Finset.sum_subset hx.2.2 fun j _ hj ↦ by simp [Finsupp.notMem_support_iff.mp hj]
  change (magnusP lam mu a t) (embed (lam := lam) (mu := mu) S v) = _
  conv_lhs => rw [hemb]
  rw [map_add, map_add, map_sum, map_sum, map_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
  · rw [embed_toCoordCLM (isBoxInvariant_projL S k)]
    change magnusP lam mu a t ((embed S v).l k • basisL lam mu k) =
      Complex.exp ((k : ℂ) * a * t) • ((embed S v).l k • basisL lam mu k)
    rw [map_smul, magnusP_basisL, smul_comm]
  · rw [embed_toCoordCLM (isBoxInvariant_projY S k)]
    change magnusP lam mu a t ((embed S v).y k • basisY lam mu k) =
      Complex.exp (((k : ℂ) + mu) * a * t) • ((embed S v).y k • basisY lam mu k)
    rw [map_smul, magnusP_basisY, smul_comm]
  · rw [embed_toCoordCLM (isBoxInvariant_projM S k)]
    change magnusP lam mu a t ((embed S v).m k • basisM lam mu k) =
      Complex.exp (((k : ℂ) + 2 * mu) * a * t) • ((embed S v).m k • basisM lam mu k)
    rw [map_smul, magnusP_basisM, smul_comm]

private lemma hasDerivAt_cexp_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c t : ℂ) (x : E) :
    HasDerivAt (fun s ↦ Complex.exp (c * s) • x) ((c * Complex.exp (c * t)) • x) t := by
  have h1 : HasDerivAt (fun s : ℂ ↦ c * s) c t := by simpa using (hasDerivAt_id' t).const_mul c
  simpa [mul_comm] using (h1.cexp).smul_const x

private lemma hasDerivAt_magnusPCLM {lam mu : ℂ} (S : SupportBox) (a t : ℂ) :
    HasDerivAt (fun s ↦ magnusPCLM (lam := lam) (mu := mu) S a s)
      (toCoordCLM S (a • LieAlgebra.ad ℂ (TwistedDeformSV lam mu) (basisL lam mu 0)) *
        magnusPCLM (lam := lam) (mu := mu) S a t) t := by
  have hL : HasDerivAt
      (fun s ↦ ∑ n ∈ S.l, Complex.exp ((n : ℂ) * a * s) •
        toCoordCLM (lam := lam) (mu := mu) S (projL (lam := lam) (mu := mu) n))
      (∑ n ∈ S.l, (((n : ℂ) * a) * Complex.exp ((n : ℂ) * a * t)) •
        toCoordCLM (lam := lam) (mu := mu) S (projL (lam := lam) (mu := mu) n)) t :=
    HasDerivAt.fun_sum fun n _ ↦ hasDerivAt_cexp_const_mul ((n : ℂ) * a) t _
  have hY : HasDerivAt
      (fun s ↦ ∑ i ∈ S.y, Complex.exp (((i : ℂ) + mu) * a * s) •
        toCoordCLM (lam := lam) (mu := mu) S (projY (lam := lam) (mu := mu) i))
      (∑ i ∈ S.y, ((((i : ℂ) + mu) * a) * Complex.exp (((i : ℂ) + mu) * a * t)) •
        toCoordCLM (lam := lam) (mu := mu) S (projY (lam := lam) (mu := mu) i)) t :=
    HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_cexp_const_mul (((i : ℂ) + mu) * a) t _
  have hM : HasDerivAt
      (fun s ↦ ∑ j ∈ S.m, Complex.exp (((j : ℂ) + 2 * mu) * a * s) •
        toCoordCLM (lam := lam) (mu := mu) S (projM (lam := lam) (mu := mu) j))
      (∑ j ∈ S.m, ((((j : ℂ) + 2 * mu) * a) * Complex.exp (((j : ℂ) + 2 * mu) * a * t)) •
        toCoordCLM (lam := lam) (mu := mu) S (projM (lam := lam) (mu := mu) j)) t :=
    HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_cexp_const_mul (((j : ℂ) + 2 * mu) * a) t _
  convert (hL.add hY).add hM using 1
  · funext s; exact magnusPCLM_eq_sum S a s
  · refine ContinuousLinearMap.ext fun v ↦ embed_injective (lam := lam) (mu := mu) S ?_
    have hm := congrArg (fun f : Coord S →L[ℂ] Coord S ↦ embed (lam := lam) (mu := mu) S (f v))
      (magnusPCLM_eq_sum (lam := lam) (mu := mu) S a t)
    simp only [mul_apply_eq_comp, _root_.add_apply, _root_.sum_apply, _root_.smul_apply,
      map_add, map_sum, map_smul, magnusPCLM] at hm ⊢
    rw [embed_toCoordCLM (isBoxInvariant_ad_basisL_zero lam mu S),
      embed_toCoordCLM (isBoxInvariant_magnusP lam mu a t S)]
    change a • ⁅basisL lam mu 0, (magnusP lam mu a t) (embed S v)⁆ = _
    have hm' : (magnusP lam mu a t) (embed (lam := lam) (mu := mu) S v) =
        (∑ n ∈ S.l, Complex.exp ((n : ℂ) * a * t) •
          embed S (toCoordCLM S (projL (lam := lam) (mu := mu) n) v)) +
        (∑ i ∈ S.y, Complex.exp (((i : ℂ) + mu) * a * t) •
          embed S (toCoordCLM S (projY (lam := lam) (mu := mu) i) v)) +
        (∑ j ∈ S.m, Complex.exp (((j : ℂ) + 2 * mu) * a * t) •
          embed S (toCoordCLM S (projM (lam := lam) (mu := mu) j) v)) := by
      simpa [magnusPCLM, embed_toCoordCLM (isBoxInvariant_magnusP lam mu a t S)] using hm
    rw [hm', lie_add, lie_add, lie_sum, lie_sum, lie_sum, smul_add, smul_add,
      Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
      refine Finset.sum_congr rfl fun k _ ↦ ?_
    · rw [embed_toCoordCLM (isBoxInvariant_projL S k), lie_smul, smul_smul]
      change (a * Complex.exp ((k : ℂ) * a * t)) •
          ⁅basisL lam mu 0, (embed S v).l k • basisL lam mu k⁆ =
        (((k : ℂ) * a) * Complex.exp ((k : ℂ) * a * t)) • ((embed S v).l k • basisL lam mu k)
      rw [lie_smul, lie_basisL_basisL, sub_zero, zero_add]
      simp only [smul_smul]; congr 1; ring
    · rw [embed_toCoordCLM (isBoxInvariant_projY S k), lie_smul, smul_smul]
      change (a * Complex.exp (((k : ℂ) + mu) * a * t)) •
          ⁅basisL lam mu 0, (embed S v).y k • basisY lam mu k⁆ =
        ((((k : ℂ) + mu) * a) * Complex.exp (((k : ℂ) + mu) * a * t)) •
          ((embed S v).y k • basisY lam mu k)
      rw [lie_smul, lie_basisL_basisY, Int.cast_zero, mul_zero, sub_zero, zero_add]
      simp only [smul_smul]; congr 1; ring
    · rw [embed_toCoordCLM (isBoxInvariant_projM S k), lie_smul, smul_smul]
      change (a * Complex.exp (((k : ℂ) + 2 * mu) * a * t)) •
          ⁅basisL lam mu 0, (embed S v).m k • basisM lam mu k⁆ =
        ((((k : ℂ) + 2 * mu) * a) * Complex.exp (((k : ℂ) + 2 * mu) * a * t)) •
          ((embed S v).m k • basisM lam mu k)
      rw [lie_smul, lie_basisL_basisM, Int.cast_zero, mul_zero, sub_zero, zero_add]
      simp only [smul_smul]; congr 1; ring

private lemma adCLM_magnusA_eq {lam mu : ℂ} (S : SupportBox) (a : ℂ)
    (z : TwistedDeformSV lam mu) (t : ℂ) :
    toCoordCLM S (LieAlgebra.ad ℂ (TwistedDeformSV lam mu) (magnusA a z t)) =
      (∑ i ∈ z.y.support, (z.y i * expInt (-((i : ℂ) + mu) * a) t) •
        toCoordCLM S (LieAlgebra.ad ℂ (TwistedDeformSV lam mu) (basisY lam mu i))) +
      (∑ j ∈ z.m.support, (z.m j * expInt (-((j : ℂ) + 2 * mu) * a) t) •
        toCoordCLM S (LieAlgebra.ad ℂ (TwistedDeformSV lam mu) (basisM lam mu j))) := by
  simp only [magnusA, map_add, map_sum, map_smul]

private lemma adCLM_magnusB_eq {lam mu : ℂ} (S : SupportBox) (a : ℂ)
    (z : TwistedDeformSV lam mu) (t : ℂ) :
    toCoordCLM S (LieAlgebra.ad ℂ (TwistedDeformSV lam mu) (magnusB a z t)) =
      ∑ i ∈ z.y.support, ∑ j ∈ z.y.support,
        ((1 / 2 : ℂ) * z.y i * z.y j * ((j - i : ℤ) : ℂ) *
          expMulInt (-((i : ℂ) + mu) * a) (-((j : ℂ) + mu) * a) t) •
          toCoordCLM S (LieAlgebra.ad ℂ (TwistedDeformSV lam mu) (basisM lam mu (i + j))) := by
  simp only [magnusB, map_sum, map_smul]

private lemma hasDerivAt_adCLM_magnusOmega {lam mu : ℂ} (S : SupportBox) (a : ℂ)
    {z : TwistedDeformSV lam mu} (hz : z ∈ idealI lam mu) (t : ℂ) :
    HasDerivAt
      (fun s ↦ toCoordCLM S (LieAlgebra.ad ℂ (TwistedDeformSV lam mu) (magnusOmega a z s)))
      (toCoordCLM S (LieAlgebra.ad ℂ (TwistedDeformSV lam mu)
        (magnusP lam mu a (-t) z + magnusBDeriv a z t))) t := by
  have hA : HasDerivAt
      (fun s ↦ toCoordCLM S (LieAlgebra.ad ℂ (TwistedDeformSV lam mu) (magnusA a z s)))
      (toCoordCLM S (LieAlgebra.ad ℂ (TwistedDeformSV lam mu) (magnusP lam mu a (-t) z))) t := by
    have hY : HasDerivAt
        (fun s ↦ ∑ i ∈ z.y.support, (z.y i * expInt (-((i : ℂ) + mu) * a) s) •
          toCoordCLM S (LieAlgebra.ad ℂ (TwistedDeformSV lam mu) (basisY lam mu i)))
        (∑ i ∈ z.y.support, (z.y i * Complex.exp (-((i : ℂ) + mu) * a * t)) •
          toCoordCLM S (LieAlgebra.ad ℂ (TwistedDeformSV lam mu) (basisY lam mu i))) t :=
      HasDerivAt.fun_sum fun i _ ↦
        ((hasDerivAt_expInt (-((i : ℂ) + mu) * a) t).const_mul (z.y i)).smul_const _
    have hM : HasDerivAt
        (fun s ↦ ∑ j ∈ z.m.support, (z.m j * expInt (-((j : ℂ) + 2 * mu) * a) s) •
          toCoordCLM S (LieAlgebra.ad ℂ (TwistedDeformSV lam mu) (basisM lam mu j)))
        (∑ j ∈ z.m.support, (z.m j * Complex.exp (-((j : ℂ) + 2 * mu) * a * t)) •
          toCoordCLM S (LieAlgebra.ad ℂ (TwistedDeformSV lam mu) (basisM lam mu j))) t :=
      HasDerivAt.fun_sum fun j _ ↦
        ((hasDerivAt_expInt (-((j : ℂ) + 2 * mu) * a) t).const_mul (z.m j)).smul_const _
    convert hY.add hM using 1
    · funext s; exact adCLM_magnusA_eq S a z s
    · rw [magnusP_neg_apply a t hz, map_add, map_add, map_sum, map_sum, map_sum, map_sum]
      simp only [map_smul]
  have hB : HasDerivAt
      (fun s ↦ toCoordCLM S (LieAlgebra.ad ℂ (TwistedDeformSV lam mu) (magnusB a z s)))
      (toCoordCLM S (LieAlgebra.ad ℂ (TwistedDeformSV lam mu) (magnusBDeriv a z t))) t := by
    have hsum : HasDerivAt
        (fun s ↦ ∑ i ∈ z.y.support, ∑ j ∈ z.y.support,
          ((1 / 2 : ℂ) * z.y i * z.y j * ((j - i : ℤ) : ℂ) *
            expMulInt (-((i : ℂ) + mu) * a) (-((j : ℂ) + mu) * a) s) •
            toCoordCLM S (LieAlgebra.ad ℂ (TwistedDeformSV lam mu) (basisM lam mu (i + j))))
        (∑ i ∈ z.y.support, ∑ j ∈ z.y.support,
          ((1 / 2 : ℂ) * z.y i * z.y j * ((j - i : ℤ) : ℂ) *
            (Complex.exp (-((i : ℂ) + mu) * a * t) * expInt (-((j : ℂ) + mu) * a) t)) •
            toCoordCLM S (LieAlgebra.ad ℂ (TwistedDeformSV lam mu) (basisM lam mu (i + j)))) t := by
      refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
      have hd := (hasDerivAt_expMulInt (-((i : ℂ) + mu) * a) (-((j : ℂ) + mu) * a) t).const_mul
        ((1 / 2 : ℂ) * z.y i * z.y j * ((j - i : ℤ) : ℂ))
      simpa only [mul_assoc] using hd.smul_const
        (toCoordCLM S (LieAlgebra.ad ℂ (TwistedDeformSV lam mu) (basisM lam mu (i + j))))
    convert hsum using 1
    · funext s; exact adCLM_magnusB_eq S a z s
    · simp only [magnusBDeriv, map_sum, map_smul]
  convert hA.add hB using 1
  · funext s; simp only [Pi.add_apply, magnusOmega, map_add]
  · simp only [map_add]

private lemma toCoordCLM_expAddL0Ad_aux {lam mu : ℂ} (S₀ : SupportBox) (a : ℂ)
    {z : TwistedDeformSV lam mu} (hz : z ∈ idealI lam mu) :
    magnusPCLM (lam := lam) (mu := mu) (hullFromBox S₀ z) a 1 *
        toCoordCLM (hullFromBox S₀ z)
          (expAdI (magnusOmega a z 1) (magnusOmega_mem_idealI a hz 1)).toLinearEquiv.toLinearMap =
      NormedSpace.exp
        (toCoordCLM (hullFromBox S₀ z)
          (a • LieAlgebra.ad ℂ (TwistedDeformSV lam mu) (basisL lam mu 0) +
            LieAlgebra.ad ℂ (TwistedDeformSV lam mu) z)) := by
  set S := hullFromBox S₀ z
  let opLM := a • LieAlgebra.ad ℂ (TwistedDeformSV lam mu) (basisL lam mu 0) +
    LieAlgebra.ad ℂ (TwistedDeformSV lam mu) z
  let opCLM : Coord S →L[ℂ] Coord S := toCoordCLM S opLM
  let W : ℂ → Coord S →L[ℂ] Coord S := fun t ↦ magnusPCLM (lam := lam) (mu := mu) S a t
  let A : ℂ → Coord S →L[ℂ] Coord S := fun t ↦
    toCoordCLM S (LieAlgebra.ad ℂ (TwistedDeformSV lam mu) (magnusOmega a z t))
  let A' : ℂ → Coord S →L[ℂ] Coord S := fun t ↦
    toCoordCLM S (LieAlgebra.ad ℂ (TwistedDeformSV lam mu)
      (magnusP lam mu a (-t) z + magnusBDeriv a z t))
  let E : ℂ → Coord S →L[ℂ] Coord S := fun t ↦ 1 + A t + (1 / 2 : ℂ) • (A t * A t)
  have hE_eq : ∀ t : ℂ, E t = toCoordCLM S
      (expAdI (magnusOmega a z t) (magnusOmega_mem_idealI a hz t)).toLinearEquiv.toLinearMap := by
    intro t
    refine ContinuousLinearMap.ext fun v ↦ embed_injective (lam := lam) (mu := mu) S ?_
    simp only [E, A, _root_.add_apply, one_apply_eq_self, _root_.smul_apply, mul_apply_eq_comp,
      map_add, map_smul]
    have hInv := isBoxInvariant_ad_of_boxBracketCond S₀ (magnusOmega_boxBracketCond a z t)
    rw [embed_toCoordCLM hInv, embed_toCoordCLM hInv, embed_toCoordCLM hInv,
      embed_toCoordCLM (isBoxInvariant_expAdI_of_boxBracketCond S₀
        (magnusOmega_boxBracketCond a z t) (magnusOmega_mem_idealI a hz t))]
    change embed S v + ⁅magnusOmega a z t, embed S v⁆ +
        (1 / 2 : ℂ) • ⁅magnusOmega a z t, ⁅magnusOmega a z t, embed S v⁆⁆ =
      expAdI (magnusOmega a z t) (magnusOmega_mem_idealI a hz t) (embed S v)
    rw [expAdI_apply]
  have hE_deriv : ∀ t : ℂ,
      HasDerivAt E (toCoordCLM S (LieAlgebra.ad ℂ (TwistedDeformSV lam mu)
        (magnusP lam mu a (-t) z)) * E t) t := by
    intro t
    have hA : HasDerivAt A (A' t) t := hasDerivAt_adCLM_magnusOmega S a hz t
    have hd := ((hasDerivAt_const t (1 : Coord S →L[ℂ] Coord S)).add hA).add
      ((hA.fun_mul hA).const_smul (1 / 2 : ℂ))
    convert hd using 1
    refine ContinuousLinearMap.ext fun v ↦ embed_injective (lam := lam) (mu := mu) S ?_
    simp only [E, A, A', _root_.add_apply, one_apply_eq_self, _root_.smul_apply, mul_apply_eq_comp,
      map_add, map_smul]
    have hInvOm := isBoxInvariant_ad_of_boxBracketCond S₀ (magnusOmega_boxBracketCond a z t)
    have hInvP := isBoxInvariant_ad_of_boxBracketCond S₀ (magnusP_neg_boxBracketCond a t hz)
    have hInvBd := isBoxInvariant_ad_of_boxBracketCond S₀ (magnusBDeriv_boxBracketCond a z t)
    repeat
      first
      | rw [embed_toCoordCLM hInvP]
      | rw [embed_toCoordCLM hInvBd]
      | rw [embed_toCoordCLM hInvOm]
    set u := embed (lam := lam) (mu := mu) S v
    set p := magnusP lam mu a (-t) z
    set d := magnusBDeriv a z t
    set om := magnusOmega a z t
    have hpI : p ∈ idealI lam mu := (lieEquiv_preserves_idealI (magnusP lam mu a (-t))).mpr hz
    have homI : om ∈ idealI lam mu := magnusOmega_mem_idealI a hz t
    have hdM : d ∈ idealM lam mu := magnusBDeriv_mem_idealM a z t
    have homu_I : ⁅om, u⁆ ∈ idealI lam mu := by
      rw [← lie_skew om u]; exact (idealI lam mu).neg_mem ((idealI lam mu).lie_mem homI)
    have hdu_M : ⁅d, u⁆ ∈ idealM lam mu := by
      rw [← lie_skew d u]; exact (idealM lam mu).neg_mem ((idealM lam mu).lie_mem hdM)
    have h1 : ⁅d, ⁅om, u⁆⁆ = 0 := lie_idealM_idealI hdM homu_I
    have h2 : ⁅om, ⁅d, u⁆⁆ = 0 := lie_idealI_idealM homI hdu_M
    have h3 : ⁅p, ⁅om, ⁅om, u⁆⁆⁆ = 0 := lie_idealI_triple hpI homI homI u
    have hd_eq : d = (1 / 2 : ℂ) • ⁅p, om⁆ := by
      have hpb : ⁅p, magnusB a z t⁆ = 0 := lie_idealI_idealM hpI (magnusB_mem_idealM a z t)
      change magnusBDeriv a z t = (1 / 2 : ℂ) • ⁅p, magnusA a z t + magnusB a z t⁆
      rw [lie_add, hpb, add_zero, magnusBDeriv_eq a hz t]
    have hjac : ⁅d, u⁆ = (1 / 2 : ℂ) • (⁅p, ⁅om, u⁆⁆ - ⁅om, ⁅p, u⁆⁆) := by
      rw [hd_eq, smul_lie, leibniz_lie p om u]; congr 1; abel
    simp only [LieAlgebra.ad_apply, _root_.zero_apply, map_zero,
      h1, h2, h3, smul_zero, add_zero, zero_add]
    rw [hjac, smul_sub, smul_add]; module
  have hWE_deriv : ∀ t : ℂ, HasDerivAt (fun s ↦ W s * E s) (opCLM * (W t * E t)) t := by
    intro t
    have hmul := (hasDerivAt_magnusPCLM (lam := lam) (mu := mu) S a t).fun_mul (hE_deriv t)
    convert hmul using 1
    have hcomm : W t * toCoordCLM S (LieAlgebra.ad ℂ (TwistedDeformSV lam mu)
        (magnusP lam mu a (-t) z)) =
        toCoordCLM S (LieAlgebra.ad ℂ (TwistedDeformSV lam mu) z) * W t := by
      refine ContinuousLinearMap.ext fun v ↦ embed_injective (lam := lam) (mu := mu) S ?_
      simp only [W, magnusPCLM, mul_apply_eq_comp]
      rw [embed_toCoordCLM (isBoxInvariant_magnusP lam mu a t S),
        embed_toCoordCLM
          (isBoxInvariant_ad_of_boxBracketCond S₀ (magnusP_neg_boxBracketCond a t hz)),
        embed_toCoordCLM (isBoxInvariant_ad_of_boxBracketCond S₀ (boxBracketCond_self hz)),
        embed_toCoordCLM (isBoxInvariant_magnusP lam mu a t S)]
      change magnusP lam mu a t ⁅magnusP lam mu a (-t) z, embed S v⁆ =
        ⁅z, magnusP lam mu a t (embed S v)⁆
      rw [LieEquiv.map_lie]
      congr 1
      change (magnusP lam mu a t * magnusP lam mu a (-t)) z = z
      rw [magnusP_mul, add_neg_cancel, magnusP_zero, lieEquiv_one_apply]
    have hop : opCLM =
        toCoordCLM S (a • LieAlgebra.ad ℂ (TwistedDeformSV lam mu) (basisL lam mu 0)) +
          toCoordCLM S (LieAlgebra.ad ℂ (TwistedDeformSV lam mu) z) := by
      simp [opCLM, opLM, map_add]
    rw [hop, add_mul, ← mul_assoc _ (W t) (E t), ← mul_assoc _ (W t) (E t), ← hcomm,
      mul_assoc (W t)]
  let F : ℂ → Coord S →L[ℂ] Coord S := fun t ↦ NormedSpace.exp ((-t) • opCLM) * (W t * E t)
  have hF_deriv : ∀ t : ℂ, HasDerivAt F 0 t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℂ ↦ NormedSpace.exp ((-s) • opCLM))
        ((-1 : ℂ) • (NormedSpace.exp ((-t) • opCLM) * opCLM)) t :=
      (hasDerivAt_exp_smul_const opCLM (-t)).scomp t (hasDerivAt_neg t)
    convert hexp.fun_mul (hWE_deriv t) using 1
    rw [neg_one_smul, neg_mul, mul_assoc, neg_add_cancel]
  have hF_const : F 1 = F 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hF_deriv t).differentiableAt)
      (fun t ↦ (hF_deriv t).deriv) 1 0
  have hF0 : F 0 = 1 := by
    simp only [F, neg_zero, zero_smul, NormedSpace.exp_zero, one_mul]
    have hW0 : W 0 = 1 := ContinuousLinearMap.ext fun v ↦ by
      simp [W, magnusPCLM, magnusP_zero, toCoordCLM_apply, restrict_embed]
    have hE0 : E 0 = 1 := by simp [E, A, magnusOmega_zero, map_zero]
    rw [hW0, hE0, mul_one]
  rw [hF0] at hF_const
  have hinv : NormedSpace.exp ((1 : ℂ) • opCLM) * NormedSpace.exp ((-1 : ℂ) • opCLM) = 1 := by
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ)
        (((Commute.refl opCLM).smul_left _).smul_right _)
        (by simp [NormedSpace.expSeries_radius_eq_top])
        (by simp [NormedSpace.expSeries_radius_eq_top]),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have hres := congrArg (NormedSpace.exp ((1 : ℂ) • opCLM) * ·) hF_const
  dsimp only [F] at hres
  rw [← mul_assoc, hinv, one_mul, mul_one, one_smul] at hres
  rw [← hres, hE_eq 1]

/-- Operator exponential inner automorphism `exp (a ad L_0 + ad z)` for `z ∈ idealI lam mu`,
defined via its explicit Magnus factorization
`φ_{exp a, exp (a μ)} * exp (ad Ω(a, z, 1))`. -/
noncomputable def expAddL0Ad {lam mu : ℂ} (a : ℂ) {z : TwistedDeformSV lam mu}
    (hz : z ∈ idealI lam mu) :
    TwistedDeformSV lam mu ≃ₗ⁅ℂ⁆ TwistedDeformSV lam mu :=
  phiAut lam mu (expUnit a) (expUnit (a * mu)) *
    expAdI (magnusOmega a z 1) (magnusOmega_mem_idealI a hz 1)

/-- Defining Magnus factorization of `expAddL0Ad a hz`. -/
lemma expAddL0Ad_def {lam mu : ℂ} (a : ℂ) {z : TwistedDeformSV lam mu}
    (hz : z ∈ idealI lam mu) :
    expAddL0Ad a hz =
      phiAut lam mu (expUnit a) (expUnit (a * mu)) *
        expAdI (magnusOmega a z 1) (magnusOmega_mem_idealI a hz 1) := by
  rfl

@[simp]
lemma expAddL0Ad_zero_left {lam mu : ℂ} {z : TwistedDeformSV lam mu} (hz : z ∈ idealI lam mu) :
    expAddL0Ad (0 : ℂ) hz = expAdI z hz := by
  have h1 : expUnit (0 : ℂ) = 1 := by ext; simp
  have h2 : expUnit ((0 : ℂ) * mu) = 1 := by ext; simp
  rw [expAddL0Ad_def, h1, h2, phiAut_one, lieEquiv_one_mul]
  congr 1
  exact magnusOmega_zero_left hz

@[simp]
lemma expAddL0Ad_zero_right {lam mu : ℂ} (a : ℂ) :
    expAddL0Ad a (idealI lam mu).zero_mem = phiAut lam mu (expUnit a) (expUnit (a * mu)) := by
  simp only [expAddL0Ad_def, magnusOmega_zero_right, expAdI_zero, lieEquiv_mul_one]

/-- On every invariant box `hullFromBox S₀ z`, the action of `expAddL0Ad a hz` equals
`NormedSpace.exp` of `a • ad L_0 + ad z`. -/
theorem expAddL0Ad_eq_exp {lam mu : ℂ} (S₀ : SupportBox) (a : ℂ)
    {z : TwistedDeformSV lam mu} (hz : z ∈ idealI lam mu) :
    toCoordCLM (hullFromBox S₀ z) (expAddL0Ad a hz).toLinearEquiv.toLinearMap =
      NormedSpace.exp
        (toCoordCLM (hullFromBox S₀ z)
          (a • LieAlgebra.ad ℂ (TwistedDeformSV lam mu) (basisL lam mu 0) +
            LieAlgebra.ad ℂ (TwistedDeformSV lam mu) z)) := by
  have hmul : toCoordCLM (hullFromBox S₀ z) (expAddL0Ad a hz).toLinearEquiv.toLinearMap =
      magnusPCLM (lam := lam) (mu := mu) (hullFromBox S₀ z) a 1 *
        toCoordCLM (hullFromBox S₀ z)
          (expAdI (magnusOmega a z 1)
            (magnusOmega_mem_idealI a hz 1)).toLinearEquiv.toLinearMap := by
    have hcomp := toCoordCLM_mul (S := hullFromBox S₀ z)
      (magnusP lam mu a 1).toLinearEquiv.toLinearMap
      (isBoxInvariant_expAdI_of_boxBracketCond S₀ (magnusOmega_boxBracketCond a z 1)
        (magnusOmega_mem_idealI a hz 1))
    change magnusPCLM (lam := lam) (mu := mu) (hullFromBox S₀ z) a 1 * _ = _ at hcomp
    rw [hcomp]
    refine congrArg (toCoordCLM (hullFromBox S₀ z)) (LinearMap.ext fun x ↦ ?_)
    simp [expAddL0Ad, magnusP]
  rw [hmul]
  exact toCoordCLM_expAddL0Ad_aux S₀ a hz

/-- Every `hullFromBox S₀ z` is invariant under `expAddL0Ad a hz`. -/
lemma isBoxInvariant_expAddL0Ad {lam mu : ℂ} (S₀ : SupportBox) (a : ℂ)
    {z : TwistedDeformSV lam mu} (hz : z ∈ idealI lam mu) :
    IsBoxInvariant (hullFromBox S₀ z) (expAddL0Ad a hz).toLinearEquiv.toLinearMap := by
  intro u hu
  change (hullFromBox S₀ z).Contains (expAddL0Ad a hz u)
  rw [expAddL0Ad_def, lieEquiv_mul_apply]
  exact isBoxInvariant_phiAut lam mu _ _ (hullFromBox S₀ z)
    (isBoxInvariant_expAdI_of_boxBracketCond S₀
      (magnusOmega_boxBracketCond a z 1) (magnusOmega_mem_idealI a hz 1) hu)

/-- Direct pointwise evaluation of `expAddL0Ad a hz x` via `NormedSpace.exp` on the finite-
dimensional invariant support box `supportHull x z`. -/
theorem expAddL0Ad_apply_eq_normedExp {lam mu : ℂ} (a : ℂ)
    {z : TwistedDeformSV lam mu} (hz : z ∈ idealI lam mu) (x : TwistedDeformSV lam mu) :
    expAddL0Ad a hz x =
      embed (supportHull x z)
        (NormedSpace.exp
          (toCoordCLM (supportHull x z)
            (a • LieAlgebra.ad ℂ (TwistedDeformSV lam mu) (basisL lam mu 0) +
              LieAlgebra.ad ℂ (TwistedDeformSV lam mu) z))
          (restrict (supportHull x z) x)) := by
  have hexp : toCoordCLM (supportHull x z) (expAddL0Ad a hz).toLinearEquiv.toLinearMap =
      NormedSpace.exp (toCoordCLM (supportHull x z) _) := expAddL0Ad_eq_exp (supportBoxOf x) a hz
  rw [← hexp]
  have hv := embed_toCoordCLM (S := supportHull x z)
    (isBoxInvariant_expAddL0Ad (supportBoxOf x) a hz) (restrict (supportHull x z) x)
  rw [embed_restrict (supportHull x z) (supportHull_contains_left x z)] at hv
  exact hv.symm

end MagnusAndExpAddL0Ad

end TwistedDeformSV

end Papers.arxiv_1005_5506
