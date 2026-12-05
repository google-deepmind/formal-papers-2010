module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Lochmann,
   "Shared Rough and Quasi-Isometries of Groups", arXiv:1005.5569 (arXiv:1005.5569v1),
   https://arxiv.org/abs/1005.5569. Original paper copyright (c) 2010 Andreas Lochmann, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_1005_5569.UniformQuotients
public import TauCeti.Data.Nat.Totient

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.Data.ZMod.MonoidHomEquiv

/-!
# Optimal Generating Families, Torsion Obstructions, and Free Abelian Examples

This module formalizes Section 5A (parts 1–3) of Andreas Lochmann's *"Shared Rough and
Quasi-Isometries of Groups"* (`arXiv:1005.5569v1`, `main.tex`, lines 948–1074) under standard Lean
axioms (the free group Example 24 is formalized in
`Papers.«arxiv-1005.5569».OptimalFreeGroup`):

1. **Optimality Lemma (Lemma 22)**: Any generating family `𝔖` with optimal
   generator separation (`HasOptimalSeparation G 𝔖`) on a group where `y⁻¹ * x * y = x⁻¹` forces
   `x = x⁻¹` has every uniform quasi-isometry of the form `x ↦ c * x` or (when `G` is abelian)
   `x ↦ c * x⁻¹`. Consequently `𝔖` is quasi-optimal (and optimal) unless `G` is abelian and not
   of exponent `2`, in which case `UQIsom_𝔖(G) ≃* URIsom_𝔖(G) ≃* G ⋊ Multiplicative (ZMod 2)`
   and `Iden_𝔖(G) = {id}`.
2. **Torsion Obstructions (Example 23)**: No nontrivial finite group
   admits `HasOptimalSeparation`, and every torsion element in a group admitting
   `HasOptimalSeparation` has order in `{1, 2, 3, 4, 6}` (Euler totient `φ(n) ≤ 2`).
3. **Free Abelian Groups (Example 25)**: Explicit separating families on
   `Multiplicative ℤ` and `Fin d → Multiplicative ℤ` (`1 ≤ d`) via `{g, P², P³ + 1}` and
   componentwise extensions.

## Main declarations

- `Papers.«arxiv-1005.5569».mem_uQIsom_eq_mulLeft_or_inv`,
  `Papers.«arxiv-1005.5569».isQuasiOptimal_of_hasOptimalSeparation`,
  `Papers.«arxiv-1005.5569».invAut`,
  `Papers.«arxiv-1005.5569».uQIsomSubmonoidInvMulEquiv`,
  `Papers.«arxiv-1005.5569».uRIsomSubmonoidInvMulEquiv`,
  `Papers.«arxiv-1005.5569».optimality_classification_of_hasOptimalSeparation`.
- `Papers.«arxiv-1005.5569».not_hasOptimalSeparation_of_finite`,
  `Papers.«arxiv-1005.5569».orderOf_mem_of_hasOptimalSeparation`.
- `Papers.«arxiv-1005.5569».freeAbelianSepSet`,
  `Papers.«arxiv-1005.5569».freeAbelianOptimalFamily`,
  `Papers.«arxiv-1005.5569».hasOptimalSeparation_freeAbelian`,
  `Papers.«arxiv-1005.5569».freeAbelianPiSepSet`,
  `Papers.«arxiv-1005.5569».freeAbelianPiOptimalFamily`,
  `Papers.«arxiv-1005.5569».hasOptimalSeparation_freeAbelian_pi`.

## Source correspondence

- Lemma 22 (`main.tex`, lines 948–1014): `mem_uQIsom_eq_mulLeft_or_inv`,
  `isQuasiOptimal_of_hasOptimalSeparation`, `invAut`, `uQIsomSubmonoidInvMulEquiv`,
  `uRIsomSubmonoidInvMulEquiv`, `optimality_classification_of_hasOptimalSeparation`.
- Example 23 (`main.tex`, lines 1016–1026):
  `not_hasOptimalSeparation_of_finite`, `orderOf_mem_of_hasOptimalSeparation`.
- Example 25 (`main.tex`, lines 1049–1058):
  `freeAbelianSepSet`, `freeAbelianOptimalFamily`, `hasOptimalSeparation_freeAbelian`,
  `freeAbelianPiSepSet`, `freeAbelianPiOptimalFamily`, `hasOptimalSeparation_freeAbelian_pi`.
-/

public section

namespace Papers.arxiv_1005_5569

open Group Metric
open scoped Pointwise

/-! ### Optimality Lemma (Lemma 22) -/

section OptimalityLemma

/-- Key local rigidity step of the Optimality Lemma (Lemma 22): under
`HasOptimalSeparation G 𝔖`, any `(L, C)`-uniform quasi-isometry `φ` satisfies
`φ (y * x) = φ y * x` or `φ (y * x) = φ y * x⁻¹` for all `x, y : G`. -/
theorem mem_uniformQuasiIsomSet_mul_step {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    (hsep : HasOptimalSeparation G 𝔖) {L C : ℝ} {φ : G → G}
    (hφ : φ ∈ UniformQuasiIsomSet G 𝔖 L C) (x y : G) :
    φ (y * x) = φ y * x ∨ φ (y * x) = φ y * x⁻¹ := by
  by_contra! hne
  obtain ⟨hne1, hne2⟩ := hne
  have hpair := mem_uniformQuasiIsomSet_iff.mp hφ
  obtain ⟨S₀, hS₀_mem⟩ := (hasOptimalSeparation_iff.mp hsep).1
  obtain ⟨hS₀_cl, η₀', hp₀⟩ := hpair S₀ hS₀_mem
  have : Fact (Subgroup.closure S₀ = ⊤) := ⟨hS₀_cl⟩
  have hemb₀ := (isQuasiIsometricPair_iff.mp hp₀).1
  have hL1 : 1 ≤ L := hemb₀.one_le
  have hC0 : 0 ≤ C := hemb₀.nonneg
  have hLpos : 0 < L := zero_lt_one.trans_le hL1
  let z : G := x
  let z' : G := (φ y)⁻¹ * φ (y * x)
  have hzz'1 : z ≠ z' := fun h ↦ hne1 (eq_mul_of_inv_mul_eq h.symm)
  have hzz'2 : z ≠ z'⁻¹ := fun h ↦ by
    have hinv : z' = z⁻¹ := by rw [h, inv_inv]
    exact hne2 (eq_mul_of_inv_mul_eq hinv)
  let R : ℕ := Nat.ceil (L + L * C) + 1
  obtain ⟨S, hS_mem, hcase⟩ :=
    (hasOptimalSeparation_iff.mp hsep).2.2 z z' hzz'1 hzz'2 R (Nat.le_add_left 1 _)
  obtain ⟨hSc, η', hp⟩ := hpair S hS_mem
  have : Fact (Subgroup.closure S = ⊤) := ⟨hSc⟩
  have hemb := (isQuasiIsometricPair_iff.mp hp).1
  have hceil : L + L * C ≤ (Nat.ceil (L + L * C) : ℝ) := Nat.le_ceil _
  rcases hcase with ⟨hzS, hlen⟩ | ⟨hz'S, hlen⟩
  · have hd_yx : wordDist S y (y * x) ≤ 1 := by
      rw [wordDist_def, inv_mul_cancel_left]
      exact (Nat.cast_le.mpr (wordLength_le_one_of_mem hzS)).trans_eq Nat.cast_one
    have hup := hemb.dist_le (.ofGroup y) (.ofGroup (y * x))
    simp only [dist_withWordDist] at hup
    have hzd : wordDist S (φ y) (φ (y * x)) = (wordLength S z' : ℝ) :=
      wordDist_def S (φ y) (φ (y * x))
    have hR_cast : (R : ℝ) ≤ (wordLength S z' : ℝ) := Nat.cast_le.mpr hlen
    have hLmul : L * wordDist S y (y * x) ≤ L * 1 := mul_le_mul_of_nonneg_left hd_yx hLpos.le
    have hLC : L * 1 + C ≤ L + L * C := by nlinarith
    push_cast [R] at hR_cast
    linarith
  · have hd_φ : wordDist S (φ y) (φ (y * x)) ≤ 1 := by
      rw [wordDist_def]
      exact (Nat.cast_le.mpr (wordLength_le_one_of_mem hz'S)).trans_eq Nat.cast_one
    have hlo := hemb.le_dist (.ofGroup y) (.ofGroup (y * x))
    simp only [dist_withWordDist] at hlo
    have hd_yx : wordDist S y (y * x) = (wordLength S z : ℝ) := by
      rw [wordDist_def, inv_mul_cancel_left]
    rw [hd_yx] at hlo
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : L⁻¹ * (wordLength S z : ℝ) ≤ 1 + C) hLpos.le
    rw [mul_inv_cancel_left₀ hLpos.ne'] at hmul
    have hR_cast : (R : ℝ) ≤ (wordLength S z : ℝ) := Nat.cast_le.mpr hlen
    push_cast [R] at hR_cast
    linarith

/-- Global rigidity dichotomy of the Optimality Lemma (Lemma 22): if
`y⁻¹ * x * y = x⁻¹` implies `x = x⁻¹` in `G` and `𝔖` satisfies `HasOptimalSeparation G 𝔖`, then
every `φ ∈ UQIsom G 𝔖` is either a left translation `x ↦ c * x` or (with `G` commutative) an
inverted left translation `x ↦ c * x⁻¹`. -/
theorem mem_uQIsom_eq_mulLeft_or_inv {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    (hconj : ∀ x y : G, y⁻¹ * x * y = x⁻¹ → x = x⁻¹)
    (hsep : HasOptimalSeparation G 𝔖) {φ : G → G} (hφ : φ ∈ UQIsom G 𝔖) :
    (∃ c : G, φ = fun x ↦ c * x) ∨ (IsMulCommutative G ∧ ∃ c : G, φ = fun x ↦ c * x⁻¹) := by
  obtain ⟨L, _, C, _, hφ_LC⟩ := mem_uQIsom_iff.mp hφ
  have hstep : ∀ x y : G, φ (y * x) = φ y * x ∨ φ (y * x) = φ y * x⁻¹ :=
    mem_uniformQuasiIsomSet_mul_step hsep hφ_LC
  set c : G := φ 1
  have h1 : ∀ x : G, φ x = c * x ∨ φ x = c * x⁻¹ := fun x ↦ by
    simpa [c] using hstep x 1
  have hpos_all : ∀ x₀ : G, φ x₀ = c * x₀ → x₀ ≠ x₀⁻¹ → ∀ z : G, φ z = c * z := by
    intro x₀ hφx₀ hx₀ z
    let y : G := x₀⁻¹ * z
    have hxy : x₀ * y = z := mul_inv_cancel_left x₀ z
    by_contra hnz
    have hφz : φ z = c * z⁻¹ := (h1 z).resolve_left hnz
    rcases hstep y x₀ with ha | hb
    · rw [hxy, hφz, hφx₀, mul_assoc] at ha
      have heq : z⁻¹ = x₀ * y := mul_left_cancel ha
      rw [hxy] at heq
      exact hnz (by rw [hφz, heq])
    · rw [hxy, hφz, hφx₀, mul_assoc] at hb
      have heq : (x₀ * y)⁻¹ = x₀ * y⁻¹ := by
        rw [hxy]; exact mul_left_cancel hb
      rw [mul_inv_rev] at heq
      have hconj_eq : y⁻¹ * x₀ * y = x₀⁻¹ := by
        have h' : y⁻¹ * x₀⁻¹ * y = x₀ := by
          calc y⁻¹ * x₀⁻¹ * y = (x₀ * y⁻¹) * y := by rw [heq]
            _ = x₀ := inv_mul_cancel_right x₀ y
        have h'' := congrArg Inv.inv h'
        simpa [mul_assoc] using h''
      exact hx₀ (hconj x₀ y hconj_eq)
  by_cases hall : ∀ z : G, φ z = c * z
  · exact Or.inl ⟨c, funext hall⟩
  · have hinv_all : ∀ z : G, φ z = c * z⁻¹ := fun z ↦ by
      by_cases hz : z = z⁻¹
      · rcases h1 z with h | h
        · rw [h, ← hz]
        · exact h
      · exact (h1 z).resolve_left fun h ↦ hall (hpos_all z h hz)
    refine Or.inr ⟨⟨⟨fun x y ↦ ?_⟩⟩, c, funext hinv_all⟩
    have heval := hstep y⁻¹ x⁻¹
    rw [hinv_all (x⁻¹ * y⁻¹), hinv_all x⁻¹, inv_inv, mul_inv_rev, inv_inv] at heval
    rcases heval with ha | hb
    · have hyx : y * x = x * y⁻¹ := by
        have h' : c * (y * x) = c * (x * y⁻¹) := by simpa [mul_assoc] using ha
        exact mul_left_cancel h'
      have hconj_y : x⁻¹ * y * x = y⁻¹ := by
        calc x⁻¹ * y * x = x⁻¹ * (y * x) := by rw [mul_assoc]
          _ = x⁻¹ * (x * y⁻¹) := by rw [hyx]
          _ = y⁻¹ := inv_mul_cancel_left x y⁻¹
      have hy_eq : y = y⁻¹ := hconj y x hconj_y
      rw [← hy_eq] at hyx
      exact hyx.symm
    · have hyx : y * x = x * y := by
        have h' : c * (y * x) = c * (x * y) := by simpa [mul_assoc] using hb
        exact mul_left_cancel h'
      exact hyx.symm

/-- Optimality Lemma (Lemma 22): if `y⁻¹ * x * y = x⁻¹ → x = x⁻¹`, `G` is either
non-abelian or of exponent `2`, and `𝔖` satisfies `HasOptimalSeparation G 𝔖`, then `𝔖` is
quasi-optimal (and hence optimal). -/
theorem isQuasiOptimal_of_hasOptimalSeparation {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    (hconj : ∀ x y : G, y⁻¹ * x * y = x⁻¹ → x = x⁻¹)
    (hsep : HasOptimalSeparation G 𝔖)
    (hcase : (∃ a b : G, a * b ≠ b * a) ∨ (∀ x : G, x * x = 1)) :
    IsQuasiOptimal G 𝔖 := by
  refine isQuasiOptimal_iff_forall_eq_mulLeft.mpr
    ⟨(hasOptimalSeparation_iff.mp hsep).2.1, fun φ hφ ↦ ?_⟩
  rcases mem_uQIsom_eq_mulLeft_or_inv hconj hsep hφ with hc | ⟨hcomm, c, rfl⟩
  · exact hc
  · rcases hcase with ⟨a, b, hab⟩ | hexp2
    · exact absurd (mul_comm' a b) hab
    · refine ⟨c, funext fun x ↦ ?_⟩
      rw [inv_eq_of_mul_eq_one_right (hexp2 x)]

/-- Corollary of `isQuasiOptimal_of_hasOptimalSeparation`: `𝔖` is also optimal
(`URIsom_𝔖(G) ≃* G`). -/
theorem isOptimal_of_hasOptimalSeparation {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    (hconj : ∀ x y : G, y⁻¹ * x * y = x⁻¹ → x = x⁻¹)
    (hsep : HasOptimalSeparation G 𝔖)
    (hcase : (∃ a b : G, a * b ≠ b * a) ∨ (∀ x : G, x * x = 1)) :
    IsOptimal G 𝔖 :=
  (isQuasiOptimal_of_hasOptimalSeparation hconj hsep hcase).isOptimal

/-- Inversion automorphism `x ↦ x⁻¹` on a commutative group `G` as a `MulAut G`. -/
def commInvAut (G : Type*) [Group G] (hcomm : IsMulCommutative G) : MulAut G where
  toFun := Inv.inv
  invFun := Inv.inv
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' x y := by rw [mul_inv_rev, mul_comm']

@[simp] lemma commInvAut_apply {G : Type*} [Group G] (hcomm : IsMulCommutative G) (x : G) :
    commInvAut G hcomm x = x⁻¹ := by rfl

/-- Action `Multiplicative (ZMod 2) →* MulAut G` sending the generator `1` to group inversion
`commInvAut G hcomm` on a commutative group `G`. -/
noncomputable def invAut (G : Type*) [Group G] (hcomm : IsMulCommutative G) :
    Multiplicative (ZMod 2) →* MulAut G :=
  (TauCeti.zmodMonoidHomEquiv 2 (MulAut G)).symm
    ⟨commInvAut G hcomm, MulEquiv.ext fun x ↦ by simp [pow_two]⟩

lemma invAut_ofAdd_zero {G : Type*} [Group G] (hcomm : IsMulCommutative G) :
    invAut G hcomm (.ofAdd 0) = 1 := by
  have h0 : (Multiplicative.ofAdd (0 : ZMod 2)) = 1 := rfl
  rw [h0, map_one]

@[simp] lemma invAut_ofAdd_one {G : Type*} [Group G] (hcomm : IsMulCommutative G) :
    invAut G hcomm (.ofAdd 1) = commInvAut G hcomm :=
  TauCeti.zmodMonoidHomEquiv_symm_apply_ofAdd_one _

private lemma inv_mem_sharedIsomSet_of_isMulCommutative {G : Type*} [Group G]
    (hcomm : IsMulCommutative G) {𝔖 : GeneratingFamily G}
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) :
    (fun x : G ↦ x⁻¹) ∈ SharedIsomSet G 𝔖 := by
  refine mem_sharedIsomSet_iff.mpr (mem_uniformRoughIsomSet_iff.mpr
    (mem_uniformQuasiIsomSet_iff.mpr fun S hS ↦ ?_))
  have hSc : Subgroup.closure S = ⊤ := hgen S hS
  have : Fact (Subgroup.closure S = ⊤) := ⟨hSc⟩
  have hd : ∀ u v : G, wordDist S u⁻¹ v⁻¹ = wordDist S u v := fun u v ↦ by
    rw [wordDist_def, wordDist_def, inv_inv, mul_comm' u v⁻¹, ← wordLength_inv,
      mul_inv_rev, inv_inv]
  exact ⟨hSc, fun y ↦ y⁻¹, isQuasiIsometricPair_iff.mpr
    ⟨isQuasiIsometricEmbedding_iff.mpr
      ⟨le_rfl, le_rfl, fun x x' ↦ by simp [dist_withWordDist, hd x.toGroup x'.toGroup]⟩,
     isQuasiIsometricEmbedding_iff.mpr
      ⟨le_rfl, le_rfl, fun y y' ↦ by simp [dist_withWordDist, hd y.toGroup y'.toGroup]⟩,
     areNear_iff.mpr ⟨le_rfl, fun y ↦ by simp⟩,
     areNear_iff.mpr ⟨le_rfl, fun x ↦ by simp⟩⟩⟩

private lemma zmod_two_eq_zero_or_one (k : ZMod 2) : k = 0 ∨ k = 1 :=
  match k with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl
  | ⟨n + 2, hk⟩ => absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 2 n))

private noncomputable def invURIsomElem {G : Type*} [Group G]
    (hcomm : IsMulCommutative G) (𝔖 : GeneratingFamily G)
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) : URIsomSubmonoid G 𝔖 hgen :=
  ⟨(fun x ↦ x⁻¹ : Function.End G), mem_uRIsomSubmonoid_iff.mpr
    (sharedIsomSet_subset_uRIsom G 𝔖 (inv_mem_sharedIsomSet_of_isMulCommutative hcomm hgen))⟩

private lemma invURIsomElem_apply {G : Type*} [Group G]
    (hcomm : IsMulCommutative G) (𝔖 : GeneratingFamily G)
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) (x : G) :
    ((invURIsomElem hcomm 𝔖 hgen).1 : G → G) x = x⁻¹ := by
  rfl

private noncomputable def invMulZModHom {G : Type*} [Group G]
    (hcomm : IsMulCommutative G) (𝔖 : GeneratingFamily G)
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) :
    Multiplicative (ZMod 2) →* URIsomSubmonoid G 𝔖 hgen :=
  { toFun := fun k ↦ if k.toAdd = 0 then 1 else invURIsomElem hcomm 𝔖 hgen
    map_one' := by simp
    map_mul' := fun a b ↦ by
      obtain ⟨ka, hka⟩ : ∃ k : ZMod 2, a = .ofAdd k := ⟨a.toAdd, by simp⟩
      obtain ⟨kb, hkb⟩ : ∃ k : ZMod 2, b = .ofAdd k := ⟨b.toAdd, by simp⟩
      rw [hka, hkb]
      rcases zmod_two_eq_zero_or_one ka with rfl | rfl <;>
        rcases zmod_two_eq_zero_or_one kb with rfl | rfl
      · simp
      · simp
      · simp
      · have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
        have hmul : (Multiplicative.ofAdd (1 : ZMod 2)) * (Multiplicative.ofAdd (1 : ZMod 2)) =
            .ofAdd (0 : ZMod 2) := by rw [← ofAdd_add, h11]
        rw [hmul]
        simp only [toAdd_ofAdd, ↓reduceIte, one_ne_zero]
        apply Subtype.ext
        rw [coe_mul_uRIsomSubmonoid, coe_one_uRIsomSubmonoid]
        funext x
        change id x = (invURIsomElem hcomm 𝔖 hgen).1 ((invURIsomElem hcomm 𝔖 hgen).1 x)
        rw [invURIsomElem_apply, invURIsomElem_apply, inv_inv, id_eq] }

private lemma invMulZModHom_ofAdd_zero {G : Type*} [Group G]
    (hcomm : IsMulCommutative G) (𝔖 : GeneratingFamily G)
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) :
    invMulZModHom hcomm 𝔖 hgen (.ofAdd 0) = 1 := by
  simp [invMulZModHom]

@[simp] private lemma invMulZModHom_ofAdd_one {G : Type*} [Group G]
    (hcomm : IsMulCommutative G) (𝔖 : GeneratingFamily G)
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) :
    ((invMulZModHom hcomm 𝔖 hgen (.ofAdd 1)).1 : G → G) = fun x ↦ x⁻¹ := by
  have h : invMulZModHom hcomm 𝔖 hgen (.ofAdd 1) = invURIsomElem hcomm 𝔖 hgen := by
    simp [invMulZModHom]
  rw [h]
  funext x
  exact invURIsomElem_apply hcomm 𝔖 hgen x

private noncomputable def uRIsomSemidirectHom {G : Type*} [Group G]
    (hcomm : IsMulCommutative G) (𝔖 : GeneratingFamily G)
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) :
    SemidirectProduct G (Multiplicative (ZMod 2)) (invAut G hcomm) →*
      URIsomSubmonoid G 𝔖 hgen where
  toFun a := uRIsomMulLeftHom G 𝔖 hgen a.left * invMulZModHom hcomm 𝔖 hgen a.right
  map_one' := by simp
  map_mul' a b := by
    let invHom := invMulZModHom hcomm 𝔖 hgen
    have hcomm_act :
        invHom a.right * uRIsomMulLeftHom G 𝔖 hgen b.left =
          uRIsomMulLeftHom G 𝔖 hgen ((invAut G hcomm a.right) b.left) * invHom a.right := by
      obtain ⟨k, hk⟩ : ∃ k : ZMod 2, a.right = .ofAdd k := ⟨a.right.toAdd, by simp⟩
      rw [hk]
      rcases zmod_two_eq_zero_or_one k with rfl | rfl
      · dsimp only [invHom]
        rw [invMulZModHom_ofAdd_zero, invAut_ofAdd_zero, MulAut.one_apply, mul_one, one_mul]
      · apply Subtype.ext
        have hL : (((invHom (.ofAdd 1) * uRIsomMulLeftHom G 𝔖 hgen b.left).1 : G → G)) =
            (invHom (.ofAdd 1)).1 ∘ (uRIsomMulLeftHom G 𝔖 hgen b.left).1 :=
          coe_mul_uRIsomSubmonoid _ _
        have hR : (((uRIsomMulLeftHom G 𝔖 hgen ((invAut G hcomm (.ofAdd 1)) b.left) *
            invHom (.ofAdd 1)).1 : G → G)) =
            (uRIsomMulLeftHom G 𝔖 hgen ((invAut G hcomm (.ofAdd 1)) b.left)).1 ∘
              (invHom (.ofAdd 1)).1 :=
          coe_mul_uRIsomSubmonoid _ _
        change (((invHom (.ofAdd 1) * uRIsomMulLeftHom G 𝔖 hgen b.left).1 : G → G)) =
          (((uRIsomMulLeftHom G 𝔖 hgen ((invAut G hcomm (.ofAdd 1)) b.left) *
            invHom (.ofAdd 1)).1 : G → G))
        rw [hL, hR]
        funext x
        change (invHom (.ofAdd 1)).1 ((uRIsomMulLeftHom G 𝔖 hgen b.left).1 x) =
          (uRIsomMulLeftHom G 𝔖 hgen ((invAut G hcomm (.ofAdd 1)) b.left)).1
            ((invHom (.ofAdd 1)).1 x)
        dsimp only [invHom]
        rw [invMulZModHom_ofAdd_one, uRIsomMulLeftHom_apply, invAut_ofAdd_one,
          commInvAut_apply, uRIsomMulLeftHom_apply]
        dsimp only
        rw [mul_inv_rev, mul_comm']
    calc uRIsomMulLeftHom G 𝔖 hgen (a.left * (invAut G hcomm a.right) b.left) *
            invHom (a.right * b.right)
        = (uRIsomMulLeftHom G 𝔖 hgen a.left *
            uRIsomMulLeftHom G 𝔖 hgen ((invAut G hcomm a.right) b.left)) *
            (invHom a.right * invHom b.right) := by rw [map_mul, map_mul]
      _ = uRIsomMulLeftHom G 𝔖 hgen a.left *
            (uRIsomMulLeftHom G 𝔖 hgen ((invAut G hcomm a.right) b.left) * invHom a.right) *
            invHom b.right := by simp [mul_assoc]
      _ = (uRIsomMulLeftHom G 𝔖 hgen a.left * invHom a.right) *
            (uRIsomMulLeftHom G 𝔖 hgen b.left * invHom b.right) := by
          rw [← hcomm_act]; simp [mul_assoc]

private def uRIsomToUQIsomHom {G : Type*} [Group G] (𝔖 : GeneratingFamily G)
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) :
    URIsomSubmonoid G 𝔖 hgen →* UQIsomSubmonoid G 𝔖 hgen where
  toFun φ := ⟨φ.1, mem_uQIsomSubmonoid_iff.mpr
    (uRIsom_subset_uQIsom G 𝔖 (mem_uRIsomSubmonoid_iff.mp φ.2))⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma hconj_of_isMulCommutative {G : Type*} [Group G] (hcomm : IsMulCommutative G) :
    ∀ x y : G, y⁻¹ * x * y = x⁻¹ → x = x⁻¹ := fun x y h ↦ by
  have heq : y⁻¹ * x * y = x := by
    calc y⁻¹ * x * y = x * y⁻¹ * y := by rw [mul_comm' y⁻¹ x]
      _ = x := inv_mul_cancel_right x y
  exact heq.symm.trans h

private lemma semidirect_eval {G : Type*} [Group G] (hcomm : IsMulCommutative G)
    (𝔖 : GeneratingFamily G) (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤)
    (a : SemidirectProduct G (Multiplicative (ZMod 2)) (invAut G hcomm)) (x : G) :
    ((uRIsomSemidirectHom hcomm 𝔖 hgen a).1 : G → G) x =
      a.left * (invAut G hcomm a.right) x := by
  have hmul_fn : (((uRIsomMulLeftHom G 𝔖 hgen a.left *
      invMulZModHom hcomm 𝔖 hgen a.right).1 : G → G)) =
      (uRIsomMulLeftHom G 𝔖 hgen a.left).1 ∘ (invMulZModHom hcomm 𝔖 hgen a.right).1 :=
    coe_mul_uRIsomSubmonoid _ _
  change (((uRIsomMulLeftHom G 𝔖 hgen a.left *
    invMulZModHom hcomm 𝔖 hgen a.right).1 : G → G)) x = _
  rw [hmul_fn]
  change (uRIsomMulLeftHom G 𝔖 hgen a.left).1 ((invMulZModHom hcomm 𝔖 hgen a.right).1 x) = _
  rw [uRIsomMulLeftHom_apply]
  obtain ⟨k, hk⟩ : ∃ k : ZMod 2, a.right = .ofAdd k := ⟨a.right.toAdd, by simp⟩
  rw [hk]
  rcases zmod_two_eq_zero_or_one k with rfl | rfl
  · rw [invMulZModHom_ofAdd_zero, invAut_ofAdd_zero, MulAut.one_apply]
    exact congrArg (a.left * ·) (congrFun coe_one_uRIsomSubmonoid x)
  · rw [invMulZModHom_ofAdd_one, invAut_ofAdd_one, commInvAut_apply]

private lemma uRIsomSemidirectHom_injective {G : Type*} [Group G]
    (hcomm : IsMulCommutative G) (hexp : ∃ x : G, x * x ≠ 1)
    (𝔖 : GeneratingFamily G) (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) :
    Function.Injective (uRIsomSemidirectHom hcomm 𝔖 hgen) := by
  intro a b hab
  have hfn : ∀ x : G, a.left * (invAut G hcomm a.right) x =
      b.left * (invAut G hcomm b.right) x := fun x ↦ by
    have hx := congrFun (congrArg Subtype.val hab) x
    rwa [semidirect_eval, semidirect_eval] at hx
  have hleft : a.left = b.left := by simpa using hfn 1
  obtain ⟨x₀, hx₀⟩ := hexp
  obtain ⟨ka, hka⟩ : ∃ k : ZMod 2, a.right = .ofAdd k := ⟨a.right.toAdd, by simp⟩
  obtain ⟨kb, hkb⟩ : ∃ k : ZMod 2, b.right = .ofAdd k := ⟨b.right.toAdd, by simp⟩
  have hx₀_eq : (invAut G hcomm a.right) x₀ = (invAut G hcomm b.right) x₀ :=
    mul_left_cancel (hleft ▸ hfn x₀)
  have hright : a.right = b.right := by
    rw [hka, hkb] at hx₀_eq ⊢
    rcases zmod_two_eq_zero_or_one ka with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one kb with rfl | rfl
    · rfl
    · exfalso
      rw [invAut_ofAdd_zero, invAut_ofAdd_one, MulAut.one_apply, commInvAut_apply] at hx₀_eq
      exact hx₀ (by have h1 : x₀ * x₀⁻¹ = 1 := mul_inv_cancel x₀; rwa [← hx₀_eq] at h1)
    · exfalso
      rw [invAut_ofAdd_one, invAut_ofAdd_zero, commInvAut_apply, MulAut.one_apply] at hx₀_eq
      exact hx₀ (by have h1 : x₀⁻¹ * x₀ = 1 := inv_mul_cancel x₀; rwa [hx₀_eq] at h1)
    · rfl
  exact SemidirectProduct.ext hleft hright

/-- In the abelian non-exponent-2 case of Lemma 22, `UQIsomSubmonoid G 𝔖 hgen` is
multiplicatively isomorphic to `G ⋊ Multiplicative (ZMod 2)`. -/
noncomputable def uQIsomSubmonoidInvMulEquiv {G : Type*} [Group G]
    (hcomm : IsMulCommutative G) (hexp : ∃ x : G, x * x ≠ 1)
    {𝔖 : GeneratingFamily G} (hsep : HasOptimalSeparation G 𝔖)
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) :
    UQIsomSubmonoid G 𝔖 hgen ≃*
      SemidirectProduct G (Multiplicative (ZMod 2)) (invAut G hcomm) := by
  let f := (uRIsomToUQIsomHom 𝔖 hgen).comp (uRIsomSemidirectHom hcomm 𝔖 hgen)
  refine (MulEquiv.ofBijective f ⟨fun a b hab ↦
    uRIsomSemidirectHom_injective hcomm hexp 𝔖 hgen
      (Subtype.ext (congrArg (fun ψ : UQIsomSubmonoid G 𝔖 hgen ↦ ψ.1) hab)),
    fun φ ↦ ?_⟩).symm
  rcases mem_uQIsom_eq_mulLeft_or_inv (hconj_of_isMulCommutative hcomm) hsep
    (mem_uQIsomSubmonoid_iff.mp φ.2) with ⟨c, hc⟩ | ⟨_, c, hc⟩
  · refine ⟨⟨c, .ofAdd 0⟩, Subtype.ext (funext fun x ↦ ?_)⟩
    change ((uRIsomSemidirectHom hcomm 𝔖 hgen ⟨c, .ofAdd 0⟩).1 : G → G) x = φ.1 x
    rw [semidirect_eval, invAut_ofAdd_zero, MulAut.one_apply, hc]
  · refine ⟨⟨c, .ofAdd 1⟩, Subtype.ext (funext fun x ↦ ?_)⟩
    change ((uRIsomSemidirectHom hcomm 𝔖 hgen ⟨c, .ofAdd 1⟩).1 : G → G) x = φ.1 x
    rw [semidirect_eval, invAut_ofAdd_one, commInvAut_apply, hc]

/-- In the abelian non-exponent-2 case of Lemma 22, `URIsomSubmonoid G 𝔖 hgen` is
multiplicatively isomorphic to `G ⋊ Multiplicative (ZMod 2)`. -/
noncomputable def uRIsomSubmonoidInvMulEquiv {G : Type*} [Group G]
    (hcomm : IsMulCommutative G) (hexp : ∃ x : G, x * x ≠ 1)
    {𝔖 : GeneratingFamily G} (hsep : HasOptimalSeparation G 𝔖)
    (hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤) :
    URIsomSubmonoid G 𝔖 hgen ≃*
      SemidirectProduct G (Multiplicative (ZMod 2)) (invAut G hcomm) := by
  refine (MulEquiv.ofBijective (uRIsomSemidirectHom hcomm 𝔖 hgen)
    ⟨uRIsomSemidirectHom_injective hcomm hexp 𝔖 hgen, fun φ ↦ ?_⟩).symm
  rcases mem_uQIsom_eq_mulLeft_or_inv (hconj_of_isMulCommutative hcomm) hsep
    (uRIsom_subset_uQIsom G 𝔖 (mem_uRIsomSubmonoid_iff.mp φ.2)) with ⟨c, hc⟩ | ⟨_, c, hc⟩
  · refine ⟨⟨c, .ofAdd 0⟩, Subtype.ext (funext fun x ↦ ?_)⟩
    rw [semidirect_eval, invAut_ofAdd_zero, MulAut.one_apply, hc]
  · refine ⟨⟨c, .ofAdd 1⟩, Subtype.ext (funext fun x ↦ ?_)⟩
    rw [semidirect_eval, invAut_ofAdd_one, commInvAut_apply, hc]

/-- Under the hypotheses of Lemma 22, `Iden G 𝔖 = {id}` in all cases. -/
theorem iden_eq_singleton_of_hasOptimalSeparation {G : Type*} [Group G]
    {𝔖 : GeneratingFamily G} (hconj : ∀ x y : G, y⁻¹ * x * y = x⁻¹ → x = x⁻¹)
    (hsep : HasOptimalSeparation G 𝔖) :
    Iden G 𝔖 = {id} := by
  by_cases h : IsMulCommutative G ∧ ∃ x : G, x * x ≠ 1
  · exact iden_eq_singleton_of_uRIsomSubmonoid_mulEquiv
      (fun S hS ↦ ((hasOptimalSeparation_iff.mp hsep).2.1 S hS).1)
      (uRIsomSubmonoidInvMulEquiv h.1 h.2 hsep
        (fun S hS ↦ ((hasOptimalSeparation_iff.mp hsep).2.1 S hS).1))
  · have hcase : (∃ a b : G, a * b ≠ b * a) ∨ (∀ x : G, x * x = 1) := by
      by_cases hcomm : IsMulCommutative G
      · right; intro x; by_contra hx; exact h ⟨hcomm, x, hx⟩
      · left; by_contra hmul; push Not at hmul; exact hcomm ⟨⟨hmul⟩⟩
    exact (isOptimal_of_hasOptimalSeparation hconj hsep hcase).iden_eq_singleton

/-- Complete classification of Lemma 22 (`main.tex`, lines 1011–1013):
under `y⁻¹ * x * y = x⁻¹ → x = x⁻¹` and `HasOptimalSeparation G 𝔖`, `𝔖` is quasi-optimal (and
optimal) if and only if `G` is not simultaneously abelian and of exponent `≠ 2`; in the abelian
non-exponent-2 case both `UQIsomSubmonoid` and `URIsomSubmonoid` are isomorphic to
`G ⋊ Multiplicative (ZMod 2)`, and in all cases `Iden G 𝔖 = {id}`. -/
theorem optimality_classification_of_hasOptimalSeparation {G : Type*} [Group G]
    {𝔖 : GeneratingFamily G} (hconj : ∀ x y : G, y⁻¹ * x * y = x⁻¹ → x = x⁻¹)
    (hsep : HasOptimalSeparation G 𝔖) :
    let hgen : ∀ S ∈ 𝔖, Subgroup.closure S = ⊤ :=
      fun S hS ↦ ((hasOptimalSeparation_iff.mp hsep).2.1 S hS).1
    (IsQuasiOptimal G 𝔖 ↔ ¬ (IsMulCommutative G ∧ ∃ x : G, x * x ≠ 1)) ∧
    (IsOptimal G 𝔖 ↔ ¬ (IsMulCommutative G ∧ ∃ x : G, x * x ≠ 1)) ∧
    Iden G 𝔖 = {id} ∧
    (∀ h : IsMulCommutative G ∧ ∃ x : G, x * x ≠ 1,
      Nonempty (UQIsomSubmonoid G 𝔖 hgen ≃*
        SemidirectProduct G (Multiplicative (ZMod 2)) (invAut G h.1)) ∧
      Nonempty (URIsomSubmonoid G 𝔖 hgen ≃*
        SemidirectProduct G (Multiplicative (ZMod 2)) (invAut G h.1))) ∧
    (¬ (IsMulCommutative G ∧ ∃ x : G, x * x ≠ 1) →
      Nonempty (UQIsomSubmonoid G 𝔖 hgen ≃* G) ∧
      Nonempty (URIsomSubmonoid G 𝔖 hgen ≃* G)) := by
  intro hgen
  have hnot_opt : ∀ h : IsMulCommutative G ∧ ∃ x : G, x * x ≠ 1, ¬ IsOptimal G 𝔖 := by
    rintro ⟨hcomm, x₀, hx₀⟩ hopt
    obtain ⟨_, hsurj⟩ := isOptimal_iff_forall_eq_mulLeft.mp hopt
    obtain ⟨c, hc⟩ := hsurj (fun x ↦ x⁻¹)
      (sharedIsomSet_subset_uRIsom G 𝔖 (inv_mem_sharedIsomSet_of_isMulCommutative hcomm hgen))
    have hc1 : (1 : G) = c := by simpa using congrFun hc 1
    have hx₀_inv : x₀⁻¹ = x₀ := by simpa [← hc1] using congrFun hc x₀
    have hmul1 : x₀⁻¹ * x₀ = 1 := inv_mul_cancel x₀
    rw [hx₀_inv] at hmul1
    exact hx₀ hmul1
  have hcase_of_not : ¬ (IsMulCommutative G ∧ ∃ x : G, x * x ≠ 1) →
      (∃ a b : G, a * b ≠ b * a) ∨ (∀ x : G, x * x = 1) := by
    intro h
    by_cases hcomm : IsMulCommutative G
    · right; intro x; by_contra hx; exact h ⟨hcomm, x, hx⟩
    · left; by_contra hmul; push Not at hmul; exact hcomm ⟨⟨hmul⟩⟩
  refine ⟨⟨fun hq h ↦ hnot_opt h hq.isOptimal,
      fun h ↦ isQuasiOptimal_of_hasOptimalSeparation hconj hsep (hcase_of_not h)⟩,
    ⟨fun ho h ↦ hnot_opt h ho,
      fun h ↦ isOptimal_of_hasOptimalSeparation hconj hsep (hcase_of_not h)⟩,
    iden_eq_singleton_of_hasOptimalSeparation hconj hsep,
    fun h ↦ ⟨⟨uQIsomSubmonoidInvMulEquiv h.1 h.2 hsep hgen⟩,
      ⟨uRIsomSubmonoidInvMulEquiv h.1 h.2 hsep hgen⟩⟩,
    fun h ↦ ⟨⟨(isQuasiOptimal_of_hasOptimalSeparation hconj hsep (hcase_of_not h)).mulEquiv⟩,
      ⟨(isOptimal_of_hasOptimalSeparation hconj hsep (hcase_of_not h)).mulEquiv⟩⟩⟩

end OptimalityLemma

/-! ### Torsion Obstructions (Example 23) -/

section TorsionObstructions

private lemma wordLength_lt_natCard {G : Type*} [Group G] [Finite G] {S : Set G}
    (hS : Subgroup.closure S = ⊤) (h : G) : wordLength S h < Nat.card G := by
  by_contra! hle
  set n := wordLength S h
  have hcl : h ∈ Submonoid.closure (symmUnit S) := by
    rw [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure, hS]; trivial
  obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hcl
  have hlen' : w.length = n := hlen
  have : Fintype G := Fintype.ofFinite G
  let f : Fin (n + 1) → G := fun i ↦ (w.take i.1).prod
  have hlt : Fintype.card G < Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; omega
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hne_val : i.1 ≠ j.1 := fun hval ↦ hij (Fin.ext hval)
  suffices hstrict : ∀ {a b : ℕ}, a < b → b ≤ n → (w.take a).prod = (w.take b).prod → False by
    rcases lt_trichotomy i.1 j.1 with hlt_ij | heq_ij | hgt_ij
    · exact hstrict hlt_ij (Nat.lt_succ_iff.mp j.2) heq
    · exact hne_val heq_ij
    · exact hstrict hgt_ij (Nat.lt_succ_iff.mp i.2) heq.symm
  intro a b hab hbn hprod_ab
  let mid := (w.drop a).take (b - a)
  have htake_b : w.take b = w.take a ++ mid := by
    have hb_eq : b = a + (b - a) := (Nat.add_sub_of_le hab.le).symm
    rw [hb_eq, List.take_add]
  have hmid_one : mid.prod = 1 := by
    rw [htake_b, List.prod_append] at hprod_ab
    exact mul_left_cancel (hprod_ab.symm.trans (mul_one (w.take a).prod).symm)
  let w' := w.take a ++ w.drop b
  have hw_split : w = w.take a ++ mid ++ w.drop b := by
    rw [← htake_b, List.take_append_drop]
  have hw'_over : Monoid.IsWordOver (symmUnit S) w' h := by
    refine ⟨fun x hx ↦ hw.1 x ?_, ?_⟩
    · rcases List.mem_append.mp hx with hxa | hxb
      · exact List.mem_of_mem_take hxa
      · exact List.mem_of_mem_drop hxb
    · calc w'.prod = (w.take a).prod * (w.drop b).prod := List.prod_append
        _ = (w.take a).prod * mid.prod * (w.drop b).prod := by rw [hmid_one, mul_one]
        _ = (w.take a ++ mid ++ w.drop b).prod := by simp [List.prod_append, mul_assoc]
        _ = w.prod := by rw [← hw_split]
        _ = h := hw.2
  have hmid_len : mid.length = b - a := by rw [List.length_take, List.length_drop, hlen']; omega
  have hw'_len : w'.length < n := by
    have hsum : w.length = w'.length + mid.length := by
      rw [hw_split]; simp [w', List.length_append]; omega
    omega
  exact hw'_len.not_ge (Monoid.setWordLength_le_length hw'_over)

/-- Example 23 (finite-group obstruction): no nontrivial finite
group admits a generating family with `HasOptimalSeparation`. -/
theorem not_hasOptimalSeparation_of_finite {G : Type*} [Group G] [Nontrivial G] [Finite G]
    (𝔖 : GeneratingFamily G) : ¬ HasOptimalSeparation G 𝔖 := by
  intro hsep
  obtain ⟨h, hh⟩ := exists_ne (1 : G)
  have h1h : (1 : G) ≠ h := hh.symm
  have h1hinv : (1 : G) ≠ h⁻¹ := fun e ↦ hh (inv_eq_one.mp e.symm)
  obtain ⟨S, hSm, hcase⟩ :=
    (hasOptimalSeparation_iff.mp hsep).2.2 1 h h1h h1hinv (Nat.card G + 2) (by omega)
  rcases hcase with ⟨_, hlen⟩ | ⟨_, hlen⟩
  · have hlt := wordLength_lt_natCard ((hasOptimalSeparation_iff.mp hsep).2.1 S hSm).1 h
    omega
  · simp at hlen

private lemma mem_symmUnit_pow_self {G : Type*} [Group G] {S : Set G} {x : G} (hx : x ∈ S) :
    ∀ k : ℕ, x ^ k ∈ symmUnit S ^ k
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ x k, pow_succ (symmUnit S) k]
    exact Set.mul_mem_mul (mem_symmUnit_pow_self hx k) (subset_symmUnit S hx)

/-- Example 23 (torsion-order restriction): if `𝔖` satisfies
`HasOptimalSeparation G 𝔖`, then every element `x : G` of finite order has
`orderOf x ∈ {1, 2, 3, 4, 6}`. -/
theorem orderOf_mem_of_hasOptimalSeparation {G : Type*} [Group G] {𝔖 : GeneratingFamily G}
    (hsep : HasOptimalSeparation G 𝔖) {x : G} (hfin : 0 < orderOf x) :
    orderOf x ∈ ({1, 2, 3, 4, 6} : Set ℕ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  suffices htot : (orderOf x).totient ≤ 2 by
    rcases TauCeti.Nat.totient_le_two_iff.mp htot with h0 | h1 | h2 | h3 | h4 | h6
    · omega
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h6)))
  by_contra! hgt
  set n := orderOf x
  have hn3 : 3 ≤ n := by
    match hn_val : n with
    | 0 => omega
    | 1 => simp at hgt
    | 2 => simp at hgt
    | k + 3 => omega
  let A : Finset ℕ := (Finset.range n).filter (Nat.Coprime n)
  let B : Finset ℕ := {1, n - 1}
  have hBA : B ⊆ A := by
    intro a ha
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at ha
    simp only [A, Finset.mem_filter, Finset.mem_range]
    rcases ha with rfl | rfl
    · exact ⟨by omega, Nat.coprime_one_right n⟩
    · refine ⟨by omega, (Nat.coprime_self_sub_right (by omega : 1 ≤ n)).mpr ?_⟩
      exact Nat.coprime_one_right n
  have hcardB : B.card = 2 := Finset.card_pair (by omega)
  have hcardA : A.card = n.totient := (Nat.totient_eq_card_coprime n).symm
  have hsdiff : (A \ B).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hBA]
    omega
  obtain ⟨a, ha_sdiff⟩ := hsdiff
  obtain ⟨haA, haB⟩ := Finset.mem_sdiff.mp ha_sdiff
  obtain ⟨ha_lt_mem, ha_cop⟩ := Finset.mem_filter.mp haA
  have ha_lt : a < n := Finset.mem_range.mp ha_lt_mem
  simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or] at haB
  obtain ⟨ha1, han1⟩ := haB
  have hne1 : x ≠ x ^ a := by
    intro heq
    have hpow : x ^ 1 = x ^ a := by simpa using heq
    have hmod := pow_eq_pow_iff_modEq.mp hpow
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt ha_lt] at hmod
    exact ha1 hmod.symm
  have hne2 : x ≠ (x ^ a)⁻¹ := by
    intro heq
    have hpow : x ^ (a + 1) = 1 := by
      calc x ^ (a + 1) = x ^ a * x := pow_succ x a
        _ = (x ^ a)⁻¹⁻¹ * (x ^ a)⁻¹ := by rw [inv_inv (x ^ a), ← heq]
        _ = 1 := inv_mul_cancel (x ^ a)⁻¹
    have hdvd : n ∣ a + 1 := orderOf_dvd_iff_pow_eq_one.mpr hpow
    have hle : n ≤ a + 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  obtain ⟨S, _, hcase⟩ :=
    (hasOptimalSeparation_iff.mp hsep).2.2 x (x ^ a) hne1 hne2 (n + 1) (by omega)
  rcases hcase with ⟨hxS, hlen⟩ | ⟨hxaS, hlen⟩
  · have hle := wordLength_le_of_mem_symmUnit_pow (mem_symmUnit_pow_self hxS a)
    omega
  · have : NeZero n := ⟨by omega⟩
    let b : ℕ := (a⁻¹ : ZMod n).val
    have hb_lt : b < n := ZMod.val_lt _
    have hab_mod : a * b ≡ 1 [MOD n] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast [b]
      rw [ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one a ha_cop.symm]
    have hpow_x : (x ^ a) ^ b = x := by
      rw [← pow_mul]
      simpa using pow_eq_pow_iff_modEq.mpr hab_mod
    have hle := wordLength_le_of_mem_symmUnit_pow (hpow_x ▸ mem_symmUnit_pow_self hxaS b)
    omega

end TorsionObstructions

/-! ### Free Abelian Groups (Example 25) -/

section FreeAbelian

private lemma int_diophantine_uniqueness {a b P c₁ c₂ c₃ : ℤ} {R : ℕ}
    (hR : 1 ≤ R) (hP_R : (R : ℤ) < P) (hP_a : |a| < P) (hP_b : |b| < P)
    (hsum : |c₁| + |c₂| + |c₃| < R)
    (heq : b = c₁ * a + c₂ * P ^ 2 + c₃ * (P ^ 3 + 1)) :
    c₂ = 0 ∧ c₃ = 0 ∧ b = c₁ * a := by
  have hP2 : 2 ≤ P := by omega
  have hP1 : 1 ≤ P - 1 := by omega
  have ha_le : |a| ≤ P - 1 := by omega
  have hb_le : |b| ≤ P - 1 := by omega
  have hsum_le : |c₁| + |c₂| + |c₃| ≤ P - 2 := by omega
  have hc1_nonneg : 0 ≤ |c₁| := abs_nonneg c₁
  have hc2_nonneg : 0 ≤ |c₂| := abs_nonneg c₂
  have hc3_nonneg : 0 ≤ |c₃| := abs_nonneg c₃
  have hdiff : b - c₁ * a - c₃ = P ^ 2 * (c₂ + c₃ * P) := by rw [heq]; ring
  have hbound : |b - c₁ * a - c₃| < P ^ 2 := by
    have h1 : |b - c₁ * a - c₃| ≤ |b - c₁ * a| + |c₃| := by
      rw [sub_eq_add_neg, ← abs_neg c₃]
      exact abs_add_le (b - c₁ * a) (-c₃)
    have h2 : |b - c₁ * a| ≤ |b| + |c₁ * a| := by
      rw [sub_eq_add_neg, ← abs_neg (c₁ * a)]
      exact abs_add_le b (-(c₁ * a))
    rw [abs_mul] at h2
    have h3 : |c₁| * |a| ≤ |c₁| * (P - 1) := mul_le_mul_of_nonneg_left ha_le hc1_nonneg
    have h4 : |c₃| ≤ |c₃| * (P - 1) := by nlinarith
    have h5 : (1 + |c₁| + |c₃|) * (P - 1) ≤ (P - 1) * (P - 1) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    nlinarith
  rw [hdiff, abs_mul, abs_sq] at hbound
  have hPsq_pos : 0 < P ^ 2 := by nlinarith
  have hzero_comb : |c₂ + c₃ * P| = 0 := by
    by_contra hne
    have hge1 : 1 ≤ |c₂ + c₃ * P| := by
      have := abs_nonneg (c₂ + c₃ * P); omega
    nlinarith
  have hc2_eq : c₂ = -(c₃ * P) := by
    have := abs_eq_zero.mp hzero_comb; omega
  have hc3_zero : c₃ = 0 := by
    by_contra hc3
    have hc3_ge1 : 1 ≤ |c₃| := Int.one_le_abs hc3
    have hc2_abs : |c₂| = |c₃| * P := by
      rw [hc2_eq, abs_neg, abs_mul, abs_of_pos (by omega : 0 < P)]
    nlinarith
  have hc2_zero : c₂ = 0 := by simp [hc2_eq, hc3_zero]
  refine ⟨hc2_zero, hc3_zero, ?_⟩
  rw [hc2_zero, hc3_zero] at heq
  simpa using heq

private lemma abs_add_one_le (c : ℤ) : |c + 1| ≤ |c| + 1 :=
  (abs_add_le c 1).trans_eq (by norm_num)

private lemma abs_sub_one_le (c : ℤ) : |c - 1| ≤ |c| + 1 :=
  (abs_sub_le c 0 1).trans_eq (by norm_num)

private lemma toAdd_inj {x y : Multiplicative ℤ} (h : x.toAdd = y.toAdd) : x = y := by
  rw [← ofAdd_toAdd x, ← ofAdd_toAdd y, h]

private lemma word_eval_three_int (x₁ x₂ x₃ : ℤ) :
    ∀ w : List (Multiplicative ℤ),
      (∀ s ∈ w, s ∈ symmUnit ({Multiplicative.ofAdd x₁,
        Multiplicative.ofAdd x₂, Multiplicative.ofAdd x₃} : Set (Multiplicative ℤ))) →
      ∃ c₁ c₂ c₃ : ℤ, w.prod.toAdd = c₁ * x₁ + c₂ * x₂ + c₃ * x₃ ∧
        |c₁| + |c₂| + |c₃| ≤ w.length
  | [], _ => ⟨0, 0, 0, by simp, by simp⟩
  | s :: w, hw => by
    obtain ⟨c₁, c₂, c₃, heq, hlen⟩ :=
      word_eval_three_int x₁ x₂ x₃ w (fun y hy ↦ hw y (List.mem_cons_of_mem s hy))
    have hs := mem_symmUnit_iff.mp (hw s List.mem_cons_self)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with (hs_eq | hs_eq | hs_eq) | (hinv | hinv | hinv) | rfl
    · refine ⟨c₁ + 1, c₂, c₃, ?_, ?_⟩
      · rw [hs_eq]; simp only [List.prod_cons, toAdd_mul, toAdd_ofAdd, heq]; ring
      · have := abs_add_one_le c₁; simp only [List.length_cons, Nat.cast_add_one] at *; omega
    · refine ⟨c₁, c₂ + 1, c₃, ?_, ?_⟩
      · rw [hs_eq]; simp only [List.prod_cons, toAdd_mul, toAdd_ofAdd, heq]; ring
      · have := abs_add_one_le c₂; simp only [List.length_cons, Nat.cast_add_one] at *; omega
    · refine ⟨c₁, c₂, c₃ + 1, ?_, ?_⟩
      · rw [hs_eq]; simp only [List.prod_cons, toAdd_mul, toAdd_ofAdd, heq]; ring
      · have := abs_add_one_le c₃; simp only [List.length_cons, Nat.cast_add_one] at *; omega
    · have hs_eq : s = Multiplicative.ofAdd (-x₁) := by
        rw [← inv_inv s, hinv, ← ofAdd_neg]
      refine ⟨c₁ - 1, c₂, c₃, ?_, ?_⟩
      · rw [hs_eq]; simp only [List.prod_cons, toAdd_mul, toAdd_ofAdd, heq]; ring
      · have := abs_sub_one_le c₁; simp only [List.length_cons, Nat.cast_add_one] at *; omega
    · have hs_eq : s = Multiplicative.ofAdd (-x₂) := by
        rw [← inv_inv s, hinv, ← ofAdd_neg]
      refine ⟨c₁, c₂ - 1, c₃, ?_, ?_⟩
      · rw [hs_eq]; simp only [List.prod_cons, toAdd_mul, toAdd_ofAdd, heq]; ring
      · have := abs_sub_one_le c₂; simp only [List.length_cons, Nat.cast_add_one] at *; omega
    · have hs_eq : s = Multiplicative.ofAdd (-x₃) := by
        rw [← inv_inv s, hinv, ← ofAdd_neg]
      refine ⟨c₁, c₂, c₃ - 1, ?_, ?_⟩
      · rw [hs_eq]; simp only [List.prod_cons, toAdd_mul, toAdd_ofAdd, heq]; ring
      · have := abs_sub_one_le c₃; simp only [List.length_cons, Nat.cast_add_one] at *; omega
    · refine ⟨c₁, c₂, c₃, ?_, ?_⟩
      · simp only [List.prod_cons, one_mul, heq]
      · simp only [List.length_cons, Nat.cast_add_one]; omega

/-- Auxiliary 3-element generating set `{g, ofAdd (P ^ 2), ofAdd (P ^ 3 + 1)}` on
`Multiplicative ℤ` (Example 25). -/
def freeAbelianSepSetAux (g h : Multiplicative ℤ) (R : ℕ) : Set (Multiplicative ℤ) :=
  let P : ℤ := 1 + max (R : ℤ) (max |g.toAdd| |h.toAdd|)
  {g, Multiplicative.ofAdd (P ^ 2), Multiplicative.ofAdd (P ^ 3 + 1)}

/-- Separating generating set `S(g, h, R)` on `Multiplicative ℤ`
(Example 25). -/
noncomputable def freeAbelianSepSet (g h : Multiplicative ℤ) (R : ℕ) : Set (Multiplicative ℤ) :=
  @ite _ (∀ k : ℤ, h ≠ g ^ k) (Classical.propDecidable _)
    (freeAbelianSepSetAux g h R) (freeAbelianSepSetAux h g R)

/-- Optimal generating family on `Multiplicative ℤ` (Example 25). -/
def freeAbelianOptimalFamily : GeneratingFamily (Multiplicative ℤ) :=
  {intSymmetricGenSet} ∪
    {S : Set (Multiplicative ℤ) | ∃ (g h : Multiplicative ℤ) (R : ℕ),
      g ≠ h ∧ g ≠ h⁻¹ ∧ 1 ≤ R ∧ S = freeAbelianSepSet g h R}

private lemma freeAbelianSepSetAux_finite (g h : Multiplicative ℤ) (R : ℕ) :
    (freeAbelianSepSetAux g h R).Finite :=
  ((Set.finite_singleton _).insert _).insert _

private lemma freeAbelianSepSetAux_closure_eq_top (g h : Multiplicative ℤ) (R : ℕ) :
    Subgroup.closure (freeAbelianSepSetAux g h R) = ⊤ := by
  let P : ℤ := 1 + max (R : ℤ) (max |g.toAdd| |h.toAdd|)
  have hu : Multiplicative.ofAdd (P ^ 2) ∈ Subgroup.closure (freeAbelianSepSetAux g h R) :=
    Subgroup.subset_closure (by simp [freeAbelianSepSetAux, P])
  have hv : Multiplicative.ofAdd (P ^ 3 + 1) ∈ Subgroup.closure (freeAbelianSepSetAux g h R) :=
    Subgroup.subset_closure (by simp [freeAbelianSepSetAux, P])
  have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ Subgroup.closure (freeAbelianSepSetAux g h R) := by
    have heq : Multiplicative.ofAdd (P ^ 3 + 1) * (Multiplicative.ofAdd (P ^ 2)) ^ (-P) =
        Multiplicative.ofAdd (1 : ℤ) := by
      rw [← ofAdd_zsmul, ← ofAdd_add]
      congr 1; simp; ring
    exact heq ▸ Subgroup.mul_mem _ hv (Subgroup.zpow_mem _ hu (-P))
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hx : (Multiplicative.ofAdd (1 : ℤ)) ^ x.toAdd = x := by
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  exact hx ▸ Subgroup.zpow_mem _ h1 x.toAdd

private lemma freeAbelianSepSetAux_wordLength_ge {g h : Multiplicative ℤ} {R : ℕ}
    (hR : 1 ≤ R) (hnot : ∀ k : ℤ, h ≠ g ^ k) :
    R ≤ wordLength (freeAbelianSepSetAux g h R) h := by
  by_contra! hlt
  have hcl : h ∈ Submonoid.closure (symmUnit (freeAbelianSepSetAux g h R)) := by
    rw [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure,
      freeAbelianSepSetAux_closure_eq_top]
    trivial
  obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hcl
  let P : ℤ := 1 + max (R : ℤ) (max |g.toAdd| |h.toAdd|)
  have hg_eq : g = Multiplicative.ofAdd g.toAdd := (ofAdd_toAdd g).symm
  have hw' : ∀ s ∈ w, s ∈ symmUnit ({Multiplicative.ofAdd g.toAdd,
      Multiplicative.ofAdd (P ^ 2), Multiplicative.ofAdd (P ^ 3 + 1)} :
        Set (Multiplicative ℤ)) := by
    simpa [freeAbelianSepSetAux, P, ← hg_eq] using hw.1
  obtain ⟨c₁, c₂, c₃, heq, hsum⟩ := word_eval_three_int g.toAdd (P ^ 2) (P ^ 3 + 1) w hw'
  rw [hw.2] at heq
  have hP_R : (R : ℤ) < P := by
    have := le_max_left (R : ℤ) (max |g.toAdd| |h.toAdd|); omega
  have hP_g : |g.toAdd| < P := by
    have := (le_max_left |g.toAdd| |h.toAdd|).trans (le_max_right (R : ℤ) _); omega
  have hP_h : |h.toAdd| < P := by
    have := (le_max_right |g.toAdd| |h.toAdd|).trans (le_max_right (R : ℤ) _); omega
  have hsum_R : |c₁| + |c₂| + |c₃| < R := by
    have hlen' : w.length < R := by rw [hlen]; exact hlt
    omega
  obtain ⟨_, _, hb⟩ := int_diophantine_uniqueness hR hP_R hP_g hP_h hsum_R heq
  exact hnot c₁ (toAdd_inj (by simp [toAdd_zpow, hb]))

private lemma not_zpow_or_symm_int {g h : Multiplicative ℤ} (hgh : g ≠ h) (hghinv : g ≠ h⁻¹) :
    (∀ k : ℤ, h ≠ g ^ k) ∨ (∀ k : ℤ, g ≠ h ^ k) := by
  by_contra! hboth
  obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := hboth
  have ha : h.toAdd = k₁ * g.toAdd := by
    simpa [toAdd_zpow, zsmul_eq_mul] using congrArg Multiplicative.toAdd hk₁
  have hb : g.toAdd = k₂ * h.toAdd := by
    simpa [toAdd_zpow, zsmul_eq_mul] using congrArg Multiplicative.toAdd hk₂
  by_cases hg0 : g.toAdd = 0
  · rw [hg0, mul_zero] at ha
    exact hgh (toAdd_inj (hg0.trans ha.symm))
  · have hmul : g.toAdd * (k₂ * k₁) = g.toAdd * 1 := by
      calc g.toAdd * (k₂ * k₁) = k₂ * (k₁ * g.toAdd) := by ring
        _ = k₂ * h.toAdd := by rw [← ha]
        _ = g.toAdd := hb.symm
        _ = g.toAdd * 1 := (mul_one _).symm
    have hk_prod : k₂ * k₁ = 1 := mul_left_cancel₀ hg0 hmul
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hk_prod with rfl | rfl
    · have heq : h.toAdd = g.toAdd := by linarith
      exact hgh (toAdd_inj heq.symm)
    · have hneg : h.toAdd = -g.toAdd := by linarith
      exact hghinv (toAdd_inj (by rw [toAdd_inv, hneg, neg_neg]))

/-- Example 25 in dimension 1: `freeAbelianOptimalFamily` satisfies
`HasOptimalSeparation` on `Multiplicative ℤ`. -/
theorem hasOptimalSeparation_freeAbelian :
    HasOptimalSeparation (Multiplicative ℤ) freeAbelianOptimalFamily := by
  refine hasOptimalSeparation_iff.mpr ⟨⟨intSymmetricGenSet, Or.inl rfl⟩, ?_, ?_⟩
  · rintro S (rfl | ⟨g, h, R, _, _, _, rfl⟩)
    · exact ⟨isSymmetricGeneratingSet_intSymmetricGenSet.closure_eq_top, intSymmetricGenSet_finite⟩
    · dsimp only [freeAbelianSepSet]
      split_ifs
      · exact ⟨freeAbelianSepSetAux_closure_eq_top g h R, freeAbelianSepSetAux_finite g h R⟩
      · exact ⟨freeAbelianSepSetAux_closure_eq_top h g R, freeAbelianSepSetAux_finite h g R⟩
  · intro g h hgh hghinv R hR
    refine ⟨freeAbelianSepSet g h R, Or.inr ⟨g, h, R, hgh, hghinv, hR, rfl⟩, ?_⟩
    dsimp only [freeAbelianSepSet]
    split_ifs with hnot
    · exact Or.inl ⟨by simp [freeAbelianSepSetAux],
        freeAbelianSepSetAux_wordLength_ge hR hnot⟩
    · have hnot' : ∀ k : ℤ, g ≠ h ^ k :=
        (not_zpow_or_symm_int hgh hghinv).resolve_left hnot
      exact Or.inr ⟨by simp [freeAbelianSepSetAux],
        freeAbelianSepSetAux_wordLength_ge hR hnot'⟩

private def piMulSingle {d : ℕ} (i : Fin d) (x : Multiplicative ℤ) :
    Fin d → Multiplicative ℤ :=
  fun j ↦ if j = i then x else 1

@[simp] private lemma piMulSingle_eq_same {d : ℕ} (i : Fin d) (x : Multiplicative ℤ) :
    piMulSingle i x i = x := by simp [piMulSingle]

@[simp] private lemma piMulSingle_eq_of_ne {d : ℕ} {i j : Fin d} (h : j ≠ i)
    (x : Multiplicative ℤ) : piMulSingle i x j = 1 := by simp [piMulSingle, h]

/-- Standard coordinate basis `{piMulSingle i (ofAdd 1) | i : Fin d}` of
`Fin d → Multiplicative ℤ`. -/
def freeAbelianPiStdBasis (d : ℕ) : Set (Fin d → Multiplicative ℤ) :=
  Set.range (fun i : Fin d ↦ piMulSingle i (Multiplicative.ofAdd (1 : ℤ)))

private lemma freeAbelianPiStdBasis_finite (d : ℕ) : (freeAbelianPiStdBasis d).Finite :=
  Set.finite_range _

private lemma closure_pi_stdBasis {d : ℕ} {S : Set (Fin d → Multiplicative ℤ)}
    (hbasis : ∀ i : Fin d, piMulSingle i (Multiplicative.ofAdd (1 : ℤ)) ∈ Subgroup.closure S) :
    Subgroup.closure S = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hx : (∏ i : Fin d, piMulSingle i (x i)) = x := by
    ext j
    rw [Finset.prod_apply, Finset.prod_eq_single j]
    · exact piMulSingle_eq_same j (x j)
    · intro i _ hij; exact piMulSingle_eq_of_ne (Ne.symm hij) (x i)
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [← hx]
  refine Subgroup.prod_mem _ fun i _ ↦ ?_
  have hsingle : piMulSingle i (x i) =
      (piMulSingle i (Multiplicative.ofAdd (1 : ℤ))) ^ (x i).toAdd := by
    ext j
    by_cases hj : j = i
    · subst j
      change piMulSingle i (x i) i = (piMulSingle i (Multiplicative.ofAdd (1 : ℤ)) i) ^ (x i).toAdd
      rw [piMulSingle_eq_same, piMulSingle_eq_same, ← ofAdd_zsmul, smul_eq_mul, mul_one,
        ofAdd_toAdd]
    · change piMulSingle i (x i) j = (piMulSingle i (Multiplicative.ofAdd (1 : ℤ)) j) ^ (x i).toAdd
      rw [piMulSingle_eq_of_ne hj, piMulSingle_eq_of_ne hj, one_zpow]
  rw [hsingle]
  exact Subgroup.zpow_mem _ (hbasis i) (x i).toAdd

private lemma freeAbelianPiStdBasis_closure_eq_top (d : ℕ) :
    Subgroup.closure (freeAbelianPiStdBasis d) = ⊤ :=
  closure_pi_stdBasis fun i ↦ Subgroup.subset_closure ⟨i, rfl⟩

/-- 1-coordinate separating set on `Fin d → Multiplicative ℤ` when `h i₀` is not a power of
`g i₀`. -/
noncomputable def freeAbelianPiSepSet1 (d : ℕ) (g h : Fin d → Multiplicative ℤ)
    (R : ℕ) (i₀ : Fin d) : Set (Fin d → Multiplicative ℤ) :=
  let P : ℤ := 1 + max (R : ℤ) (max |(g i₀).toAdd| |(h i₀).toAdd|)
  {g, piMulSingle i₀ (Multiplicative.ofAdd (P ^ 2)),
    piMulSingle i₀ (Multiplicative.ofAdd (P ^ 3 + 1))} ∪
    Set.range (fun j : {j : Fin d // j ≠ i₀} ↦ piMulSingle j.1 (Multiplicative.ofAdd (1 : ℤ)))

private lemma freeAbelianPiSepSet1_finite (d : ℕ) (g h : Fin d → Multiplicative ℤ)
    (R : ℕ) (i₀ : Fin d) : (freeAbelianPiSepSet1 d g h R i₀).Finite :=
  (((Set.finite_singleton _).insert _).insert _).union (Set.finite_range _)

private lemma freeAbelianPiSepSet1_closure_eq_top (d : ℕ) (g h : Fin d → Multiplicative ℤ)
    (R : ℕ) (i₀ : Fin d) : Subgroup.closure (freeAbelianPiSepSet1 d g h R i₀) = ⊤ := by
  let P : ℤ := 1 + max (R : ℤ) (max |(g i₀).toAdd| |(h i₀).toAdd|)
  refine closure_pi_stdBasis fun i ↦ ?_
  by_cases hi : i = i₀
  · subst hi
    have hu : piMulSingle i (Multiplicative.ofAdd (P ^ 2)) ∈
        Subgroup.closure (freeAbelianPiSepSet1 d g h R i) :=
      Subgroup.subset_closure (Or.inl (by simp [P]))
    have hv : piMulSingle i (Multiplicative.ofAdd (P ^ 3 + 1)) ∈
        Subgroup.closure (freeAbelianPiSepSet1 d g h R i) :=
      Subgroup.subset_closure (Or.inl (by simp [P]))
    have heq : piMulSingle i (Multiplicative.ofAdd (P ^ 3 + 1)) *
        (piMulSingle i (Multiplicative.ofAdd (P ^ 2))) ^ (-P) =
        piMulSingle i (Multiplicative.ofAdd (1 : ℤ)) := by
      ext j
      by_cases hj : j = i
      · subst j
        change piMulSingle i (Multiplicative.ofAdd (P ^ 3 + 1)) i *
          (piMulSingle i (Multiplicative.ofAdd (P ^ 2)) i) ^ (-P) =
          piMulSingle i (Multiplicative.ofAdd (1 : ℤ)) i
        rw [piMulSingle_eq_same, piMulSingle_eq_same, piMulSingle_eq_same,
          ← ofAdd_zsmul, ← ofAdd_add]
        congr 1; simp; ring
      · change piMulSingle i (Multiplicative.ofAdd (P ^ 3 + 1)) j *
          (piMulSingle i (Multiplicative.ofAdd (P ^ 2)) j) ^ (-P) =
          piMulSingle i (Multiplicative.ofAdd (1 : ℤ)) j
        rw [piMulSingle_eq_of_ne hj, piMulSingle_eq_of_ne hj, piMulSingle_eq_of_ne hj,
          one_zpow, mul_one]
    exact heq ▸ Subgroup.mul_mem _ hv (Subgroup.zpow_mem _ hu (-P))
  · exact Subgroup.subset_closure (Or.inr ⟨⟨i, hi⟩, rfl⟩)

private lemma freeAbelianPiSepSet1_wordLength_ge {d : ℕ} {g h : Fin d → Multiplicative ℤ}
    {R : ℕ} {i₀ : Fin d} (hR : 1 ≤ R) (hnot : ∀ k : ℤ, h i₀ ≠ (g i₀) ^ k) :
    R ≤ wordLength (freeAbelianPiSepSet1 d g h R i₀) h := by
  let S₁ := freeAbelianPiSepSet1 d g h R i₀
  let S₀ := freeAbelianSepSetAux (g i₀) (h i₀) R
  have hprod_map : ∀ l : List (Fin d → Multiplicative ℤ),
      (l.map fun u ↦ u i₀).prod = l.prod i₀ := by
    intro l
    induction l with
    | nil => simp
    | cons u l' ih => rw [List.map_cons, List.prod_cons, List.prod_cons, Pi.mul_apply, ih]
  have hproj : ∀ v : Fin d → Multiplicative ℤ,
      wordLength S₀ (v i₀) ≤ wordLength S₁ v := fun v ↦ by
    have hcl : v ∈ Submonoid.closure (symmUnit S₁) := by
      rw [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure,
        freeAbelianPiSepSet1_closure_eq_top]
      trivial
    obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hcl
    have hw₀ : Monoid.IsWordOver (symmUnit S₀) (w.map fun u ↦ u i₀) (v i₀) := by
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
        have hu_mem : ∀ z ∈ S₁, z i₀ ∈ symmUnit S₀ := fun z hz ↦ by
          simp only [S₁, freeAbelianPiSepSet1, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff, Set.mem_range] at hz
          rcases hz with (rfl | rfl | rfl) | ⟨⟨j, hj⟩, rfl⟩
          · exact subset_symmUnit S₀ (by simp [S₀, freeAbelianSepSetAux])
          · exact subset_symmUnit S₀ (by simp [S₀, freeAbelianSepSetAux])
          · exact subset_symmUnit S₀ (by simp [S₀, freeAbelianSepSetAux])
          · simp [piMulSingle_eq_of_ne hj.symm]
        rcases mem_symmUnit_iff.mp (hw.1 u hu) with hz | hinv | rfl
        · exact hu_mem u hz
        · simpa using inv_mem_symmUnit_of_mem (hu_mem u⁻¹ hinv)
        · simp
      · rw [hprod_map w, hw.2]
    exact (Monoid.setWordLength_le_length hw₀).trans_eq (by simp [hlen, wordLength_def])
  exact (freeAbelianSepSetAux_wordLength_ge hR hnot).trans (hproj h)

/-- 2-coordinate separating set on `Fin d → Multiplicative ℤ` when `h i₁ = (g i₁)⁻¹` and
`h i₂ = g i₂` with `g i₁ ≠ 1` and `g i₂ ≠ 1`. -/
noncomputable def freeAbelianPiSepSet2 (d : ℕ) (g h : Fin d → Multiplicative ℤ)
    (R : ℕ) (i₁ i₂ : Fin d) : Set (Fin d → Multiplicative ℤ) :=
  let P : ℤ := 1 + max (R : ℤ)
    (max (max |(g i₁).toAdd| |(h i₁).toAdd|) (max |(g i₂).toAdd| |(h i₂).toAdd|))
  {g, piMulSingle i₁ (Multiplicative.ofAdd (P ^ 2)),
    piMulSingle i₁ (Multiplicative.ofAdd (P ^ 3 + 1)),
    piMulSingle i₂ (Multiplicative.ofAdd (P ^ 2)),
    piMulSingle i₂ (Multiplicative.ofAdd (P ^ 3 + 1))} ∪
    Set.range (fun j : {j : Fin d // j ≠ i₁ ∧ j ≠ i₂} ↦
      piMulSingle j.1 (Multiplicative.ofAdd (1 : ℤ)))

private lemma freeAbelianPiSepSet2_finite (d : ℕ) (g h : Fin d → Multiplicative ℤ)
    (R : ℕ) (i₁ i₂ : Fin d) : (freeAbelianPiSepSet2 d g h R i₁ i₂).Finite :=
  (((((Set.finite_singleton _).insert _).insert _).insert _).insert _).union (Set.finite_range _)

private lemma freeAbelianPiSepSet2_closure_eq_top (d : ℕ) (g h : Fin d → Multiplicative ℤ)
    (R : ℕ) (i₁ i₂ : Fin d) : Subgroup.closure (freeAbelianPiSepSet2 d g h R i₁ i₂) = ⊤ := by
  let P : ℤ := 1 + max (R : ℤ)
    (max (max |(g i₁).toAdd| |(h i₁).toAdd|) (max |(g i₂).toAdd| |(h i₂).toAdd|))
  have gen_coord : ∀ k : Fin d,
      piMulSingle k (Multiplicative.ofAdd (P ^ 2)) ∈
        Subgroup.closure (freeAbelianPiSepSet2 d g h R i₁ i₂) →
      piMulSingle k (Multiplicative.ofAdd (P ^ 3 + 1)) ∈
        Subgroup.closure (freeAbelianPiSepSet2 d g h R i₁ i₂) →
      piMulSingle k (Multiplicative.ofAdd (1 : ℤ)) ∈
        Subgroup.closure (freeAbelianPiSepSet2 d g h R i₁ i₂) := fun k hu hv ↦ by
    have heq : piMulSingle k (Multiplicative.ofAdd (P ^ 3 + 1)) *
        (piMulSingle k (Multiplicative.ofAdd (P ^ 2))) ^ (-P) =
        piMulSingle k (Multiplicative.ofAdd (1 : ℤ)) := by
      ext j
      by_cases hj : j = k
      · subst j
        change piMulSingle k (Multiplicative.ofAdd (P ^ 3 + 1)) k *
          (piMulSingle k (Multiplicative.ofAdd (P ^ 2)) k) ^ (-P) =
          piMulSingle k (Multiplicative.ofAdd (1 : ℤ)) k
        rw [piMulSingle_eq_same, piMulSingle_eq_same, piMulSingle_eq_same,
          ← ofAdd_zsmul, ← ofAdd_add]
        congr 1; simp; ring
      · change piMulSingle k (Multiplicative.ofAdd (P ^ 3 + 1)) j *
          (piMulSingle k (Multiplicative.ofAdd (P ^ 2)) j) ^ (-P) =
          piMulSingle k (Multiplicative.ofAdd (1 : ℤ)) j
        rw [piMulSingle_eq_of_ne hj, piMulSingle_eq_of_ne hj, piMulSingle_eq_of_ne hj,
          one_zpow, mul_one]
    exact heq ▸ Subgroup.mul_mem _ hv (Subgroup.zpow_mem _ hu (-P))
  refine closure_pi_stdBasis fun i ↦ ?_
  by_cases hi1 : i = i₁
  · subst hi1
    exact gen_coord i
      (Subgroup.subset_closure (Or.inl (by simp [P])))
      (Subgroup.subset_closure (Or.inl (by simp [P])))
  · by_cases hi2 : i = i₂
    · subst hi2
      exact gen_coord i
        (Subgroup.subset_closure (Or.inl (by simp [P])))
        (Subgroup.subset_closure (Or.inl (by simp [P])))
    · exact Subgroup.subset_closure (Or.inr ⟨⟨i, hi1, hi2⟩, rfl⟩)

private lemma step_eval_five_pi_mem {d : ℕ} {g h : Fin d → Multiplicative ℤ} {R : ℕ}
    {i₁ i₂ : Fin d} (hne : i₁ ≠ i₂) {s : Fin d → Multiplicative ℤ}
    (hs : s ∈ freeAbelianPiSepSet2 d g h R i₁ i₂) :
    let P : ℤ := 1 + max (R : ℤ)
      (max (max |(g i₁).toAdd| |(h i₁).toAdd|) (max |(g i₂).toAdd| |(h i₂).toAdd|))
    ∃ Δ₀ Δ₁ Δ₂ E₁ E₂ : ℤ,
      (s i₁).toAdd = Δ₀ * (g i₁).toAdd + Δ₁ * P ^ 2 + Δ₂ * (P ^ 3 + 1) ∧
      (s i₂).toAdd = Δ₀ * (g i₂).toAdd + E₁ * P ^ 2 + E₂ * (P ^ 3 + 1) ∧
      |Δ₀| + |Δ₁| + |Δ₂| ≤ 1 ∧ |Δ₀| + |E₁| + |E₂| ≤ 1 := by
  intro P
  simp only [freeAbelianPiSepSet2, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_range] at hs
  rcases hs with (rfl | rfl | rfl | rfl | rfl) | ⟨⟨j, hj1, hj2⟩, rfl⟩
  · exact ⟨1, 0, 0, 0, 0, by simp, by simp, by norm_num, by norm_num⟩
  · refine ⟨0, 1, 0, 0, 0, ?_, ?_, by norm_num, by norm_num⟩
    · simp [P, piMulSingle_eq_same]
    · simp [piMulSingle_eq_of_ne hne.symm]
  · refine ⟨0, 0, 1, 0, 0, ?_, ?_, by norm_num, by norm_num⟩
    · simp [P, piMulSingle_eq_same]
    · simp [piMulSingle_eq_of_ne hne.symm]
  · refine ⟨0, 0, 0, 1, 0, ?_, ?_, by norm_num, by norm_num⟩
    · simp [piMulSingle_eq_of_ne hne]
    · simp [P, piMulSingle_eq_same]
  · refine ⟨0, 0, 0, 0, 1, ?_, ?_, by norm_num, by norm_num⟩
    · simp [piMulSingle_eq_of_ne hne]
    · simp [P, piMulSingle_eq_same]
  · refine ⟨0, 0, 0, 0, 0, ?_, ?_, by norm_num, by norm_num⟩
    · simp [piMulSingle_eq_of_ne hj1.symm]
    · simp [piMulSingle_eq_of_ne hj2.symm]

private lemma word_eval_five_pi {d : ℕ} {g h : Fin d → Multiplicative ℤ} {R : ℕ}
    {i₁ i₂ : Fin d} (hne : i₁ ≠ i₂) (w : List (Fin d → Multiplicative ℤ))
    (hw : ∀ s ∈ w, s ∈ symmUnit (freeAbelianPiSepSet2 d g h R i₁ i₂)) :
    let P : ℤ := 1 + max (R : ℤ)
      (max (max |(g i₁).toAdd| |(h i₁).toAdd|) (max |(g i₂).toAdd| |(h i₂).toAdd|))
    ∃ c₀ c₁ c₂ d₁ d₂ : ℤ,
      (w.prod i₁).toAdd = c₀ * (g i₁).toAdd + c₁ * P ^ 2 + c₂ * (P ^ 3 + 1) ∧
      (w.prod i₂).toAdd = c₀ * (g i₂).toAdd + d₁ * P ^ 2 + d₂ * (P ^ 3 + 1) ∧
      |c₀| + |c₁| + |c₂| ≤ w.length ∧ |c₀| + |d₁| + |d₂| ≤ w.length := by
  intro P
  induction w with
  | nil => exact ⟨0, 0, 0, 0, 0, by simp, by simp, by simp, by simp⟩
  | cons s w ih =>
    obtain ⟨c₀, c₁, c₂, d₁, d₂, heq1, heq2, hb1, hb2⟩ :=
      ih (fun y hy ↦ hw y (List.mem_cons_of_mem s hy))
    have hstep : ∃ Δ₀ Δ₁ Δ₂ E₁ E₂ : ℤ,
        (s i₁).toAdd = Δ₀ * (g i₁).toAdd + Δ₁ * P ^ 2 + Δ₂ * (P ^ 3 + 1) ∧
        (s i₂).toAdd = Δ₀ * (g i₂).toAdd + E₁ * P ^ 2 + E₂ * (P ^ 3 + 1) ∧
        |Δ₀| + |Δ₁| + |Δ₂| ≤ 1 ∧ |Δ₀| + |E₁| + |E₂| ≤ 1 := by
      rcases mem_symmUnit_iff.mp (hw s List.mem_cons_self) with hs | hinv | rfl
      · exact step_eval_five_pi_mem hne hs
      · obtain ⟨Δ₀, Δ₁, Δ₂, E₁, E₂, h1, h2, hbA, hbB⟩ := step_eval_five_pi_mem hne hinv
        have hs1 : (s i₁).toAdd = -(s⁻¹ i₁).toAdd := by
          rw [Pi.inv_apply, toAdd_inv, neg_neg]
        have hs2 : (s i₂).toAdd = -(s⁻¹ i₂).toAdd := by
          rw [Pi.inv_apply, toAdd_inv, neg_neg]
        refine ⟨-Δ₀, -Δ₁, -Δ₂, -E₁, -E₂, ?_, ?_, ?_, ?_⟩
        · rw [hs1, h1]; ring
        · rw [hs2, h2]; ring
        · simpa [abs_neg] using hbA
        · simpa [abs_neg] using hbB
      · exact ⟨0, 0, 0, 0, 0, by simp, by simp, by simp, by simp⟩
    obtain ⟨Δ₀, Δ₁, Δ₂, E₁, E₂, hs1, hs2, hbA, hbB⟩ := hstep
    refine ⟨c₀ + Δ₀, c₁ + Δ₁, c₂ + Δ₂, d₁ + E₁, d₂ + E₂, ?_, ?_, ?_, ?_⟩
    · rw [List.prod_cons, Pi.mul_apply, toAdd_mul, hs1, heq1]; ring
    · rw [List.prod_cons, Pi.mul_apply, toAdd_mul, hs2, heq2]; ring
    · have h0 := abs_add_le c₀ Δ₀
      have h1 := abs_add_le c₁ Δ₁
      have h2 := abs_add_le c₂ Δ₂
      simp only [List.length_cons, Nat.cast_add_one] at *; omega
    · have h0 := abs_add_le c₀ Δ₀
      have h1 := abs_add_le d₁ E₁
      have h2 := abs_add_le d₂ E₂
      simp only [List.length_cons, Nat.cast_add_one] at *; omega

private lemma freeAbelianPiSepSet2_wordLength_ge {d : ℕ} {g h : Fin d → Multiplicative ℤ}
    {R : ℕ} {i₁ i₂ : Fin d} (hR : 1 ≤ R) (hne : i₁ ≠ i₂)
    (hg1 : (g i₁).toAdd ≠ 0) (hh1 : (h i₁).toAdd = -(g i₁).toAdd)
    (hg2 : (g i₂).toAdd ≠ 0) (hh2 : (h i₂).toAdd = (g i₂).toAdd) :
    R ≤ wordLength (freeAbelianPiSepSet2 d g h R i₁ i₂) h := by
  by_contra! hlt
  have hcl : h ∈ Submonoid.closure (symmUnit (freeAbelianPiSepSet2 d g h R i₁ i₂)) := by
    rw [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure,
      freeAbelianPiSepSet2_closure_eq_top]
    trivial
  obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hcl
  obtain ⟨c₀, c₁, c₂, d₁, d₂, heq1, heq2, hb1, hb2⟩ := word_eval_five_pi hne w hw.1
  rw [hw.2] at heq1 heq2
  let M₁ : ℤ := max |(g i₁).toAdd| |(h i₁).toAdd|
  let M₂ : ℤ := max |(g i₂).toAdd| |(h i₂).toAdd|
  let P : ℤ := 1 + max (R : ℤ) (max M₁ M₂)
  have hP_R : (R : ℤ) < P := by
    have := le_max_left (R : ℤ) (max M₁ M₂); omega
  have hP_M1 : M₁ < P := by
    have := (le_max_left M₁ M₂).trans (le_max_right (R : ℤ) (max M₁ M₂)); omega
  have hP_M2 : M₂ < P := by
    have := (le_max_right M₁ M₂).trans (le_max_right (R : ℤ) (max M₁ M₂)); omega
  have hP_g1 : |(g i₁).toAdd| < P := lt_of_le_of_lt (le_max_left _ _) hP_M1
  have hP_h1 : |(h i₁).toAdd| < P := lt_of_le_of_lt (le_max_right _ _) hP_M1
  have hP_g2 : |(g i₂).toAdd| < P := lt_of_le_of_lt (le_max_left _ _) hP_M2
  have hP_h2 : |(h i₂).toAdd| < P := lt_of_le_of_lt (le_max_right _ _) hP_M2
  have hlen' : w.length < R := by rw [hlen]; exact hlt
  obtain ⟨_, _, hrel1⟩ := int_diophantine_uniqueness hR hP_R hP_g1 hP_h1 (by omega) heq1
  obtain ⟨_, _, hrel2⟩ := int_diophantine_uniqueness hR hP_R hP_g2 hP_h2 (by omega) heq2
  have hc0_neg1 : c₀ = -1 := by
    rw [hh1] at hrel1
    have hmul : (g i₁).toAdd * c₀ = (g i₁).toAdd * (-1) := by linarith
    exact mul_left_cancel₀ hg1 hmul
  have hc0_pos1 : c₀ = 1 := by
    rw [hh2] at hrel2
    have hmul : (g i₂).toAdd * c₀ = (g i₂).toAdd * 1 := by linarith
    exact mul_left_cancel₀ hg2 hmul
  omega

/-- Separating generating set `S(g, h, R)` on `Fin d → Multiplicative ℤ`
(Example 25). -/
noncomputable def freeAbelianPiSepSet (d : ℕ) (g h : Fin d → Multiplicative ℤ) (R : ℕ) :
    Set (Fin d → Multiplicative ℤ) :=
  @dite _ (∃ i₀ : Fin d, ∀ k : ℤ, h i₀ ≠ (g i₀) ^ k) (Classical.propDecidable _)
    (fun h1 ↦ freeAbelianPiSepSet1 d g h R (Classical.choose h1))
    (fun _ ↦ @dite _ (∃ i₀ : Fin d, ∀ k : ℤ, g i₀ ≠ (h i₀) ^ k) (Classical.propDecidable _)
      (fun h2 ↦ freeAbelianPiSepSet1 d h g R (Classical.choose h2))
      (fun _ ↦ @dite _ (∃ i₁ i₂ : Fin d, i₁ ≠ i₂ ∧ (g i₁).toAdd ≠ 0 ∧
          (h i₁).toAdd = -(g i₁).toAdd ∧ (g i₂).toAdd ≠ 0 ∧ (h i₂).toAdd = (g i₂).toAdd)
        (Classical.propDecidable _)
        (fun h3 ↦
          freeAbelianPiSepSet2 d g h R (Classical.choose h3)
            (Classical.choose (Classical.choose_spec h3)))
        (fun _ ↦ freeAbelianPiStdBasis d)))

/-- Optimal generating family on `Fin d → Multiplicative ℤ` (Example 25). -/
def freeAbelianPiOptimalFamily (d : ℕ) : GeneratingFamily (Fin d → Multiplicative ℤ) :=
  {freeAbelianPiStdBasis d} ∪
    {S : Set (Fin d → Multiplicative ℤ) | ∃ (g h : Fin d → Multiplicative ℤ) (R : ℕ),
      g ≠ h ∧ g ≠ h⁻¹ ∧ 1 ≤ R ∧ S = freeAbelianPiSepSet d g h R}

/-- Example 25 in arbitrary dimension `d : ℕ`:
`freeAbelianPiOptimalFamily d` satisfies `HasOptimalSeparation` on `Fin d → Multiplicative ℤ`. -/
theorem hasOptimalSeparation_freeAbelian_pi (d : ℕ) :
    HasOptimalSeparation (Fin d → Multiplicative ℤ) (freeAbelianPiOptimalFamily d) := by
  classical
  refine hasOptimalSeparation_iff.mpr ⟨⟨freeAbelianPiStdBasis d, Or.inl rfl⟩, ?_, ?_⟩
  · rintro S (rfl | ⟨g, h, R, _, _, _, rfl⟩)
    · exact ⟨freeAbelianPiStdBasis_closure_eq_top d, freeAbelianPiStdBasis_finite d⟩
    · dsimp only [freeAbelianPiSepSet]
      split_ifs
      · exact ⟨freeAbelianPiSepSet1_closure_eq_top _ _ _ _ _, freeAbelianPiSepSet1_finite _ _ _ _ _⟩
      · exact ⟨freeAbelianPiSepSet1_closure_eq_top _ _ _ _ _, freeAbelianPiSepSet1_finite _ _ _ _ _⟩
      · exact ⟨freeAbelianPiSepSet2_closure_eq_top _ _ _ _ _ _,
          freeAbelianPiSepSet2_finite _ _ _ _ _ _⟩
      · exact ⟨freeAbelianPiStdBasis_closure_eq_top d, freeAbelianPiStdBasis_finite d⟩
  · intro g h hgh hghinv R hR
    refine ⟨freeAbelianPiSepSet d g h R, Or.inr ⟨g, h, R, hgh, hghinv, hR, rfl⟩, ?_⟩
    dsimp only [freeAbelianPiSepSet]
    split_ifs with h1 h2 h3
    · exact Or.inl ⟨by simp [freeAbelianPiSepSet1],
        freeAbelianPiSepSet1_wordLength_ge hR (Classical.choose_spec h1)⟩
    · exact Or.inr ⟨by simp [freeAbelianPiSepSet1],
        freeAbelianPiSepSet1_wordLength_ge hR (Classical.choose_spec h2)⟩
    · obtain ⟨hne, hg1, hh1, hg2, hh2⟩ := Classical.choose_spec (Classical.choose_spec h3)
      exact Or.inl ⟨by simp [freeAbelianPiSepSet2],
        freeAbelianPiSepSet2_wordLength_ge hR hne hg1 hh1 hg2 hh2⟩
    · exfalso
      push Not at h1 h2
      have hcoord : ∀ i : Fin d, (h i).toAdd = (g i).toAdd ∨ (h i).toAdd = -(g i).toAdd := by
        intro i
        obtain ⟨k₁, hk₁⟩ := h1 i
        obtain ⟨k₂, hk₂⟩ := h2 i
        have ha : (h i).toAdd = k₁ * (g i).toAdd := by
          simpa [toAdd_zpow, zsmul_eq_mul] using congrArg Multiplicative.toAdd hk₁
        have hb : (g i).toAdd = k₂ * (h i).toAdd := by
          simpa [toAdd_zpow, zsmul_eq_mul] using congrArg Multiplicative.toAdd hk₂
        by_cases hg0 : (g i).toAdd = 0
        · rw [hg0, mul_zero] at ha; exact Or.inl (ha.trans hg0.symm)
        · have hmul : (g i).toAdd * (k₂ * k₁) = (g i).toAdd * 1 := by
            calc (g i).toAdd * (k₂ * k₁) = k₂ * (k₁ * (g i).toAdd) := by ring
              _ = k₂ * (h i).toAdd := by rw [← ha]
              _ = (g i).toAdd := hb.symm
              _ = (g i).toAdd * 1 := (mul_one _).symm
          rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_left_cancel₀ hg0 hmul) with rfl | rfl
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
      have hex1 : ∃ i₁ : Fin d, (g i₁).toAdd ≠ 0 ∧ (h i₁).toAdd = -(g i₁).toAdd := by
        by_contra! hall
        apply hgh; ext i
        rcases hcoord i with heq | hneg
        · exact toAdd_inj heq.symm
        · by_cases hg0 : (g i).toAdd = 0
          · exact toAdd_inj (by rw [hneg, hg0, neg_zero])
          · exact absurd hneg (hall i hg0)
      have hex2 : ∃ i₂ : Fin d, (g i₂).toAdd ≠ 0 ∧ (h i₂).toAdd = (g i₂).toAdd := by
        by_contra! hall
        apply hghinv; ext i; rw [Pi.inv_apply]
        rcases hcoord i with heq | hneg
        · by_cases hg0 : (g i).toAdd = 0
          · exact toAdd_inj (by rw [toAdd_inv, heq, hg0, neg_zero])
          · exact absurd heq (hall i hg0)
        · exact toAdd_inj (by rw [toAdd_inv, hneg, neg_neg])
      obtain ⟨i₁, hg1, hh1⟩ := hex1
      obtain ⟨i₂, hg2, hh2⟩ := hex2
      have hne : i₁ ≠ i₂ := by
        intro heq; subst heq; rw [hh1] at hh2; omega
      exact h3 ⟨i₁, i₂, hne, hg1, hh1, hg2, hh2⟩

end FreeAbelian

end Papers.arxiv_1005_5569

end
