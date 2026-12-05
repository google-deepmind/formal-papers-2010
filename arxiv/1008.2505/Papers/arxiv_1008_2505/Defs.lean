module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Limeng Xia and Naihong Hu, "Introduction to
   co-split Lie algebras", arXiv:1008.2505 (v1), https://arxiv.org/abs/1008.2505v1 (DOI:
   https://doi.org/10.1007/s10468-009-9183-0; Algebras and Representation Theory 14 (1) (2011),
   191-199). Original paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Coalgebra
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.TensorProduct
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Co-Split Lie Algebras, Lie Bialgebras, and Dual Constructions

This module formalizes Sections 2 and 3 of Limeng Xia and Naihong Hu, *"Introduction to co-split
Lie algebras"* (`arXiv:1008.2505v1`):

* The tensor-product permutation maps $\tau$ (`TensorProduct.comm`) and
  $\xi : u \otimes v \otimes w \mapsto v \otimes w \otimes u$ (`TensorProduct.cyclicPermLeft`),
  together with their equivalence to the cyclic-sum formulation of `LieCoalgebra`.
* The linearized Lie bracket `LieAlgebra.bracketTensor : L ⊗[R] L →ₗ[R] L`.
* Lie bialgebras (`IsLieBialgebra`), characterized by the 1-cocycle derivation identity
  $\delta([x, y]) = x \cdot \delta(y) - y \cdot \delta(x)$ for the tensor-product adjoint action.
* Scaled dual constructions (`LieAlgebra.dualCobracket`, `LieAlgebra.dualLieCoalgebra`,
  `LieCoalgebra.scaledDualBracket`, `LieCoalgebra.ScaledDual`) for finite-dimensional
  Lie algebras and Lie coalgebras (Lemmas 2.1 and 2.2).
* Co-split Lie algebras (`IsCoSplitLieAlgebra`, where $[\cdot,\cdot] \circ \delta = \mathrm{id}_L$)
  and weak co-split Lie algebras (`IsWeakCoSplitLieAlgebra`, where $[\cdot,\cdot] \circ \delta$
  is represented by a non-degenerate diagonal matrix in some basis), together with the derived-ideal
  consequence $[L, L] = L$ (Remark 3.1) and contravariant duality for finite-dimensional (weak)
  co-split Lie algebras (Remark 3.2).

## Main declarations

* `TensorProduct.cyclicPermLeft`, `TensorProduct.cyclicSumLeft`,
  `LieCoalgebra.cyclicSumLeft_comp_lTensor_cobracket`.
* `LieAlgebra.bracketTensor`, `LieAlgebra.IsLieBialgebra`.
* `LieAlgebra.dualCobracket`, `LieAlgebra.dualLieCoalgebra`,
  `LieCoalgebra.scaledDualBracket`, `LieCoalgebra.ScaledDual`,
  `LieCoalgebra.ScaledDual.instLieAlgebra`.
* `LieAlgebra.IsCoSplitLieAlgebra`, `LieAlgebra.IsWeakCoSplitLieAlgebra`,
  `LieAlgebra.derivedSeries_one_eq_top_of_isCoSplitLieAlgebra`.
* `LieAlgebra.dualBracketTensor_comp_dualCobracket`,
  `LieAlgebra.isCoSplitLieAlgebra_dual_of_isCoSplitLieAlgebra`,
  `LieAlgebra.isWeakCoSplitLieAlgebra_dual_of_isWeakCoSplitLieAlgebra`.

## Source correspondence

In `main.tex` (`arXiv:1008.2505v1`):
* Section 2 ($\tau$, $\xi$, (Lc1)–(Lc2), (Lb1)–(Lb3)): `TensorProduct.cyclicPermLeft`,
  `LieCoalgebra.cyclicSumLeft_comp_lTensor_cobracket`, `LieAlgebra.IsLieBialgebra`.
* Section 2, Lemma 2.1: `LieAlgebra.dualCobracket`, `LieAlgebra.dualLieCoalgebra`.
* Section 2, Lemma 2.2: `LieCoalgebra.scaledDualBracket`, `LieCoalgebra.ScaledDual.instLieAlgebra`.
* Section 3, Definition 3.1: `LieAlgebra.IsCoSplitLieAlgebra`,
  `LieAlgebra.IsWeakCoSplitLieAlgebra`.
* Section 3, Remark 3.1: `LieAlgebra.derivedSeries_one_eq_top_of_isCoSplitLieAlgebra`.
* Section 3, Remark 3.2: `LieAlgebra.isCoSplitLieAlgebra_dual_of_isCoSplitLieAlgebra`,
  `LieAlgebra.isWeakCoSplitLieAlgebra_dual_of_isWeakCoSplitLieAlgebra`.
-/

public section

open scoped TensorProduct

namespace Papers.«arxiv_1008_2505»

namespace TensorProduct

open _root_.TensorProduct

section CyclicPermLeft

variable (R : Type*) (M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The left-shifting threefold cyclic permutation `x ⊗ (y ⊗ z) ↦ y ⊗ (z ⊗ x)` on
`M ⊗[R] (M ⊗[R] M)`. -/
def cyclicPermLeft : M ⊗[R] (M ⊗[R] M) ≃ₗ[R] M ⊗[R] (M ⊗[R] M) :=
  (cyclicPermRight R M).symm

/-- The threefold cyclic sum `1 + ξ + ξ²` on `M ⊗[R] (M ⊗[R] M)`, where `ξ = cyclicPermLeft`. -/
def cyclicSumLeft : M ⊗[R] (M ⊗[R] M) →ₗ[R] M ⊗[R] (M ⊗[R] M) :=
  LinearMap.id + (cyclicPermLeft R M).toLinearMap +
    (cyclicPermLeft R M).toLinearMap ∘ₗ (cyclicPermLeft R M).toLinearMap

variable {R M}

theorem cyclicPermLeft_def : cyclicPermLeft R M = (cyclicPermRight R M).symm := by rfl

@[simp, grind =] theorem cyclicPermLeft_tmul (x y z : M) :
    cyclicPermLeft R M (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = y ⊗ₜ[R] (z ⊗ₜ[R] x) :=
  cyclicPermRight_symm_tmul x y z

@[simp, grind =] theorem cyclicPermLeft_symm_tmul (x y z : M) :
    (cyclicPermLeft R M).symm (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = z ⊗ₜ[R] (x ⊗ₜ[R] y) :=
  cyclicPermRight_tmul x y z

@[simp] theorem cyclicPermLeft_cyclicPermLeft (t : M ⊗[R] (M ⊗[R] M)) :
    cyclicPermLeft R M (cyclicPermLeft R M t) = cyclicPermRight R M t := by
  have h : (cyclicPermLeft R M ≪≫ₗ cyclicPermLeft R M).toLinearMap =
      (cyclicPermRight R M).toLinearMap :=
    TensorProduct.ext_threefold' fun x y z ↦ by simp
  exact congr($h t)

@[simp] theorem cyclicSumLeft_eq_cyclicSumRight :
    cyclicSumLeft R M = cyclicSumRight R M := by
  refine TensorProduct.ext_threefold' fun x y z ↦ ?_
  rw [cyclicSumRight_apply]
  change (x ⊗ₜ[R] (y ⊗ₜ[R] z)) + cyclicPermLeft R M (x ⊗ₜ[R] (y ⊗ₜ[R] z)) +
      cyclicPermLeft R M (cyclicPermLeft R M (x ⊗ₜ[R] (y ⊗ₜ[R] z))) = _
  simp only [cyclicPermLeft_tmul, cyclicPermRight_tmul]
  abel

end CyclicPermLeft

end TensorProduct

namespace LieCoalgebra

open _root_.LieCoalgebra

variable {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C] [LieCoalgebra R C]

/-- Pointwise co-Jacobi identity `(1 + ξ + ξ²) ∘ (1 ⊗ δ) ∘ δ = 0` using the left-shifting
cyclic permutation `ξ : u ⊗ (v ⊗ w) ↦ v ⊗ (w ⊗ u)`. -/
theorem cyclicSumLeft_lTensor_cobracket (x : C) :
    TensorProduct.cyclicSumLeft R C ((cobracket (R := R)).lTensor C (cobracket x)) = 0 := by
  rw [TensorProduct.cyclicSumLeft_eq_cyclicSumRight]
  exact cojacobi_right x

/-- Composition form `(1 + ξ + ξ²) ∘ (1 ⊗ δ) ∘ δ = 0` of the right-iterated co-Jacobi identity. -/
theorem cyclicSumLeft_comp_lTensor_cobracket :
    TensorProduct.cyclicSumLeft R C ∘ₗ (cobracket (R := R) (C := C)).lTensor C ∘ₗ cobracket = 0 :=
  LinearMap.ext cyclicSumLeft_lTensor_cobracket

/-- Composition form `(1 + τ) ∘ δ = 0` of the coskewness identity for a Lie coalgebra. -/
theorem id_add_comm_comp_cobracket :
    (LinearMap.id + (TensorProduct.comm R C C).toLinearMap) ∘ₗ cobracket (R := R) (C := C) = 0 := by
  ext x
  exact add_comm_cobracket x

end LieCoalgebra

namespace LieAlgebra

open _root_.LieAlgebra

section BracketTensor

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The Lie bracket linearized as an `R`-linear map `L ⊗[R] L →ₗ[R] L`. -/
def bracketTensor : L ⊗[R] L →ₗ[R] L :=
  TensorProduct.lift
    (LinearMap.mk₂ R (fun x y : L ↦ ⁅x, y⁆)
      (fun _ _ _ ↦ add_lie _ _ _) (fun _ _ _ ↦ smul_lie _ _ _)
      (fun _ _ _ ↦ lie_add _ _ _) (fun _ _ _ ↦ lie_smul _ _ _))

theorem bracketTensor_def :
    bracketTensor R L =
      TensorProduct.lift
        (LinearMap.mk₂ R (fun x y : L ↦ ⁅x, y⁆)
          (fun _ _ _ ↦ add_lie _ _ _) (fun _ _ _ ↦ smul_lie _ _ _)
          (fun _ _ _ ↦ lie_add _ _ _) (fun _ _ _ ↦ lie_smul _ _ _)) := by rfl

@[simp, grind =] theorem bracketTensor_tmul (x y : L) :
    bracketTensor R L (x ⊗ₜ[R] y) = ⁅x, y⁆ := by rfl

/-- The linearized Lie bracket vanishes on symmetric pairs `x ⊗ₜ y + y ⊗ₜ x`. -/
theorem bracketTensor_comp_comm :
    bracketTensor R L ∘ₗ (TensorProduct.comm R L L).toLinearMap = -bracketTensor R L :=
  TensorProduct.ext' fun x y ↦ by simp [lie_skew]

/-- `bracketTensor R L` is `L`-equivariant for the tensor-product adjoint action. -/
theorem bracketTensor_lie (x : L) (t : L ⊗[R] L) :
    bracketTensor R L ⁅x, t⁆ = ⁅x, bracketTensor R L t⁆ := by
  induction t using TensorProduct.inductionOn with
  | tmul y z =>
    rw [TensorProduct.LieModule.lie_tmul_right, map_add, bracketTensor_tmul, bracketTensor_tmul,
      bracketTensor_tmul, leibniz_lie x y z]
  | add t₁ t₂ h₁ h₂ => simp [lie_add, map_add, h₁, h₂]

end BracketTensor

section LieBialgebra

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] [LieCoalgebra R L]

/-- A *Lie bialgebra* `(L, [·,·], δ)` is an `R`-Lie algebra equipped with a `LieCoalgebra`
structure whose cobracket is a 1-cocycle for the adjoint action on `L ⊗[R] L`:
`δ(⁅x, y⁆) = ⁅x, δ(y)⁆ - ⁅y, δ(x)⁆` for all `x, y ∈ L`. -/
@[mk_iff]
class IsLieBialgebra : Prop where
  /-- The 1-cocycle compatibility condition `δ(⁅x, y⁆) = ⁅x, δ(y)⁆ - ⁅y, δ(x)⁆`. -/
  cobracket_lie :
    ∀ x y : L, LieCoalgebra.cobracket (R := R) ⁅x, y⁆ =
      ⁅x, LieCoalgebra.cobracket (R := R) y⁆ - ⁅y, LieCoalgebra.cobracket (R := R) x⁆

theorem isLieBialgebra_def :
    IsLieBialgebra R L ↔
      ∀ x y : L, LieCoalgebra.cobracket (R := R) ⁅x, y⁆ =
        ⁅x, LieCoalgebra.cobracket (R := R) y⁆ - ⁅y, LieCoalgebra.cobracket (R := R) x⁆ :=
  isLieBialgebra_iff R L

end LieBialgebra

section DualCoalgebra

variable (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- For a finite-dimensional Lie algebra `L` over a field `K` and any scalar `c : K`, the dual
cobracket `L* →ₗ[K] L* ⊗[K] L*` characterized by `(δ_{L*, c} f)(x ⊗ y) = c * f ⁅x, y⁆`. -/
noncomputable def dualCobracket (c : K) :
    Module.Dual K L →ₗ[K] Module.Dual K L ⊗[K] Module.Dual K L :=
  c • ((TensorProduct.dualDistribEquiv K L L).symm.toLinearMap ∘ₗ (bracketTensor K L).dualMap)

theorem dualCobracket_def (c : K) :
    dualCobracket K L c =
      c • ((TensorProduct.dualDistribEquiv K L L).symm.toLinearMap ∘ₗ
        (bracketTensor K L).dualMap) := by rfl

/-- Evaluation characterization of `dualCobracket K L c` under `TensorProduct.dualDistrib`:
`(dualDistrib (dualCobracket K L c f)) (x ⊗ₜ y) = c * f ⁅x, y⁆`. -/
@[simp, grind =] theorem dualDistrib_dualCobracket (c : K) (f : Module.Dual K L) (x y : L) :
    TensorProduct.dualDistrib K L L (dualCobracket K L c f) (x ⊗ₜ[K] y) = c * f ⁅x, y⁆ := by
  have hdd : TensorProduct.dualDistrib K L L (dualCobracket K L c f) =
      TensorProduct.dualDistribEquiv K L L (dualCobracket K L c f) :=
    (DFunLike.congr_fun (TensorProduct.toLinearMap_dualDistribEquiv (R := K) (M := L) (N := L))
      (dualCobracket K L c f)).symm
  rw [hdd, dualCobracket_def, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, map_smul, LinearEquiv.apply_symm_apply, LinearMap.smul_apply,
    smul_eq_mul, LinearMap.dualMap_apply, bracketTensor_tmul]

/-- Uniqueness characterization of `dualCobracket K L c`: an element `t ∈ L* ⊗ L*` equals
`dualCobracket K L c f` iff its pairing against every `x ⊗ₜ y` equals `c * f ⁅x, y⁆`. -/
theorem eq_dualCobracket_iff (c : K) (f : Module.Dual K L)
    (t : Module.Dual K L ⊗[K] Module.Dual K L) :
    t = dualCobracket K L c f ↔
      ∀ x y : L, TensorProduct.dualDistrib K L L t (x ⊗ₜ[K] y) = c * f ⁅x, y⁆ := by
  constructor
  · rintro rfl x y; exact dualDistrib_dualCobracket K L c f x y
  · intro h
    apply (TensorProduct.dualDistribEquiv K L L).injective
    refine TensorProduct.ext' fun x y ↦ ?_
    have h1 : TensorProduct.dualDistribEquiv K L L t = TensorProduct.dualDistrib K L L t :=
      DFunLike.congr_fun (TensorProduct.toLinearMap_dualDistribEquiv (R := K) (M := L) (N := L)) t
    have h2 : TensorProduct.dualDistribEquiv K L L (dualCobracket K L c f) =
        TensorProduct.dualDistrib K L L (dualCobracket K L c f) :=
      DFunLike.congr_fun (TensorProduct.toLinearMap_dualDistribEquiv (R := K) (M := L) (N := L)) _
    rw [h1, h2, h x y, dualDistrib_dualCobracket]

omit [FiniteDimensional K L] in
private theorem dualDistrib_comm (t : Module.Dual K L ⊗[K] Module.Dual K L) (x y : L) :
    TensorProduct.dualDistrib K L L (TensorProduct.comm K _ _ t) (x ⊗ₜ[K] y) =
      TensorProduct.dualDistrib K L L t (y ⊗ₜ[K] x) := by
  induction t using TensorProduct.inductionOn with
  | tmul f g => simp [TensorProduct.dualDistrib_apply, mul_comm]
  | add t₁ t₂ h₁ h₂ => simp [map_add, h₁, h₂]

private noncomputable def dualDistrib3Equiv :
    ((Module.Dual K L ⊗[K] Module.Dual K L) ⊗[K] Module.Dual K L) ≃ₗ[K]
      Module.Dual K ((L ⊗[K] L) ⊗[K] L) :=
  (TensorProduct.congr (TensorProduct.dualDistribEquiv K L L) (LinearEquiv.refl K _)) ≪≫ₗ
    TensorProduct.dualDistribEquiv K (L ⊗[K] L) L

private theorem dualDistrib3Equiv_tmul (f g h : Module.Dual K L) (x y z : L) :
    dualDistrib3Equiv K L ((f ⊗ₜ[K] g) ⊗ₜ[K] h) ((x ⊗ₜ[K] y) ⊗ₜ[K] z) = f x * g y * h z := by
  simp only [dualDistrib3Equiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, TensorProduct.dualDistribEquiv_tmul_tmul]
  ring

private theorem dualDistrib3Equiv_cyclicPerm
    (t : (Module.Dual K L ⊗[K] Module.Dual K L) ⊗[K] Module.Dual K L) (x y z : L) :
    dualDistrib3Equiv K L (TensorProduct.cyclicPerm K (Module.Dual K L) t) ((x ⊗ₜ[K] y) ⊗ₜ[K] z) =
      dualDistrib3Equiv K L t ((y ⊗ₜ[K] z) ⊗ₜ[K] x) := by
  induction t using TensorProduct.inductionOn with
  | tmul u h =>
    induction u using TensorProduct.inductionOn with
    | tmul f g =>
      rw [TensorProduct.cyclicPerm_tmul, dualDistrib3Equiv_tmul, dualDistrib3Equiv_tmul]
      ring
    | add u₁ u₂ hu₁ hu₂ => simp [TensorProduct.add_tmul, map_add, hu₁, hu₂]
  | add t₁ t₂ ht₁ ht₂ => simp [map_add, ht₁, ht₂]

private theorem dualDistrib3Equiv_rTensor_dualCobracket (c : K)
    (w : Module.Dual K L ⊗[K] Module.Dual K L) (x y z : L) :
    dualDistrib3Equiv K L ((dualCobracket K L c).rTensor (Module.Dual K L) w)
        ((x ⊗ₜ[K] y) ⊗ₜ[K] z) =
      c * TensorProduct.dualDistrib K L L w (⁅x, y⁆ ⊗ₜ[K] z) := by
  induction w using TensorProduct.inductionOn with
  | tmul f g =>
    rw [LinearMap.rTensor_tmul]
    simp only [dualDistrib3Equiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, TensorProduct.dualDistribEquiv_tmul_tmul,
      TensorProduct.dualDistrib_apply]
    have hdd : TensorProduct.dualDistribEquiv K L L (dualCobracket K L c f) =
        TensorProduct.dualDistrib K L L (dualCobracket K L c f) :=
      DFunLike.congr_fun (TensorProduct.toLinearMap_dualDistribEquiv (R := K) (M := L) (N := L)) _
    rw [hdd, dualDistrib_dualCobracket]
    ring
  | add w₁ w₂ h₁ h₂ => simp [map_add, mul_add, h₁, h₂]

/-- For any finite-dimensional Lie algebra `L` over a field `K` and any scalar `c : K`,
`dualCobracket K L c` equips `Module.Dual K L` with a `LieCoalgebra` structure. -/
@[instance_reducible]
noncomputable def dualLieCoalgebra (c : K) : LieCoalgebra K (Module.Dual K L) where
  cobracket := dualCobracket K L c
  coskew f := by
    apply (TensorProduct.dualDistribEquiv K L L).injective
    refine TensorProduct.ext' fun x y ↦ ?_
    have h1 : TensorProduct.dualDistribEquiv K L L
        (TensorProduct.comm K _ _ (dualCobracket K L c f)) =
      TensorProduct.dualDistrib K L L (TensorProduct.comm K _ _ (dualCobracket K L c f)) :=
      DFunLike.congr_fun (TensorProduct.toLinearMap_dualDistribEquiv (R := K) (M := L) (N := L)) _
    have h2 : TensorProduct.dualDistribEquiv K L L (-dualCobracket K L c f) =
      TensorProduct.dualDistrib K L L (-dualCobracket K L c f) :=
      DFunLike.congr_fun (TensorProduct.toLinearMap_dualDistribEquiv (R := K) (M := L) (N := L)) _
    rw [h1, h2, dualDistrib_comm, dualDistrib_dualCobracket, map_neg, LinearMap.neg_apply,
      dualDistrib_dualCobracket, ← lie_skew y x, map_neg, mul_neg]
  cojacobi f := by
    apply (dualDistrib3Equiv K L).injective
    refine TensorProduct.ext_threefold fun x y z ↦ ?_
    rw [map_zero, LinearMap.zero_apply, TensorProduct.cyclicSum_apply, map_add, map_add,
      LinearMap.add_apply, LinearMap.add_apply, dualDistrib3Equiv_cyclicPerm,
      dualDistrib3Equiv_cyclicPerm, dualDistrib3Equiv_cyclicPerm,
      dualDistrib3Equiv_rTensor_dualCobracket, dualDistrib3Equiv_rTensor_dualCobracket,
      dualDistrib3Equiv_rTensor_dualCobracket, dualDistrib_dualCobracket,
      dualDistrib_dualCobracket, dualDistrib_dualCobracket]
    have hjac : ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
      have h1 : ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆ := by
        rw [leibniz_lie x y z]; abel
      have h2 : ⁅⁅y, z⁆, x⁆ = -⁅x, ⁅y, z⁆⁆ := by
        rw [← lie_skew ⁅y, z⁆ x]
      have h3 : ⁅⁅z, x⁆, y⁆ = ⁅y, ⁅x, z⁆⁆ := by
        rw [← lie_skew ⁅z, x⁆ y, ← lie_skew z x, lie_neg, neg_neg]
      rw [h1, h2, h3]; abel
    have hf : f ⁅⁅x, y⁆, z⁆ + f ⁅⁅y, z⁆, x⁆ + f ⁅⁅z, x⁆, y⁆ = 0 := by
      rw [← map_add, ← map_add, hjac, map_zero]
    calc
      c * (c * f ⁅⁅x, y⁆, z⁆) + c * (c * f ⁅⁅y, z⁆, x⁆) + c * (c * f ⁅⁅z, x⁆, y⁆)
        = c * c * (f ⁅⁅x, y⁆, z⁆ + f ⁅⁅y, z⁆, x⁆ + f ⁅⁅z, x⁆, y⁆) := by ring
      _ = 0 := by rw [hf, mul_zero]

/-- In `dualLieCoalgebra K L c`, `cobracket` equals `dualCobracket K L c`. -/
theorem cobracket_dualLieCoalgebra (c : K) (f : Module.Dual K L) :
    @LieCoalgebra.cobracket K (Module.Dual K L) _ _ _ (dualLieCoalgebra K L c).toLieCoalgebraStruct
      f = dualCobracket K L c f := by rfl

end DualCoalgebra

end LieAlgebra

namespace LieCoalgebra

open _root_.LieCoalgebra

section ScaledDual

variable (R C : Type*) [CommRing R] [AddCommGroup C] [Module R C]

/-- The scaled dual bracket `[f, g]_c(x) = c * (f ⊗ g)(δ(x))` on `Module.Dual R C`. -/
def scaledDualBracket [LieCoalgebraStruct R C] (c : R) :
    Module.Dual R C →ₗ[R] Module.Dual R C →ₗ[R] Module.Dual R C :=
  c • dualBracket R C

variable {R C}

theorem scaledDualBracket_def [LieCoalgebraStruct R C] (c : R) :
    scaledDualBracket R C c = c • dualBracket R C := by rfl

@[simp, grind =] theorem scaledDualBracket_apply [LieCoalgebraStruct R C] (c : R)
    (f g : Module.Dual R C) (x : C) :
    scaledDualBracket R C c f g x =
      c * LinearMap.mul' R R (TensorProduct.map f g (cobracket x)) := by
  rw [scaledDualBracket_def, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul, dualBracket_apply]

end ScaledDual

/-- Wrapper type `LieCoalgebra.ScaledDual R C c` carrying the Lie algebra structure on
`Module.Dual R C` with scaled dual bracket `[f, g]_c(x) = c * (f ⊗ g)(δ(x))`. -/
@[ext] structure ScaledDual (R : Type*) (C : Type*) [CommSemiring R] [AddCommMonoid C]
    [Module R C] (_c : R) where
  /-- Underlying `R`-linear functional `C →ₗ[R] R`. -/
  ofDual : Module.Dual R C

namespace ScaledDual

variable {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C] {c : R}

instance instFunLike : FunLike (ScaledDual R C c) C R where
  coe f := f.ofDual
  coe_injective _ _ h := ScaledDual.ext (DFunLike.coe_injective h)

instance instLinearMapClass : LinearMapClass (ScaledDual R C c) R C R where
  map_add f := f.ofDual.map_add
  map_smulₛₗ f := f.ofDual.map_smul

instance : Zero (ScaledDual R C c) := ⟨⟨0⟩⟩
instance : Add (ScaledDual R C c) := ⟨fun f g ↦ ⟨f.ofDual + g.ofDual⟩⟩
instance : Neg (ScaledDual R C c) := ⟨fun f ↦ ⟨-f.ofDual⟩⟩
instance : Sub (ScaledDual R C c) := ⟨fun f g ↦ ⟨f.ofDual - g.ofDual⟩⟩
instance : SMul ℕ (ScaledDual R C c) := ⟨fun n f ↦ ⟨n • f.ofDual⟩⟩
instance : SMul ℤ (ScaledDual R C c) := ⟨fun z f ↦ ⟨z • f.ofDual⟩⟩
instance : SMul R (ScaledDual R C c) := ⟨fun r f ↦ ⟨r • f.ofDual⟩⟩
instance : Inhabited (ScaledDual R C c) := ⟨0⟩

instance instAddCommGroup : AddCommGroup (ScaledDual R C c) :=
  Function.Injective.addCommGroup ofDual (fun _ _ ↦ ScaledDual.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module R (ScaledDual R C c) :=
  Function.Injective.module R ⟨⟨ofDual, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ ScaledDual.ext)
    fun _ _ ↦ rfl

@[simp, grind =] theorem coe_mk (f : Module.Dual R C) : ⇑(⟨f⟩ : ScaledDual R C c) = f := by rfl
@[simp, grind =] theorem ofDual_zero : (0 : ScaledDual R C c).ofDual = 0 := by rfl
@[simp, grind =] theorem ofDual_add (f g : ScaledDual R C c) :
    (f + g).ofDual = f.ofDual + g.ofDual := by rfl
@[simp, grind =] theorem ofDual_neg (f : ScaledDual R C c) : (-f).ofDual = -f.ofDual := by rfl
@[simp, grind =] theorem ofDual_sub (f g : ScaledDual R C c) :
    (f - g).ofDual = f.ofDual - g.ofDual := by rfl
@[simp, grind =] theorem ofDual_smul (r : R) (f : ScaledDual R C c) :
    (r • f).ofDual = r • f.ofDual := by rfl

variable (R C c) in
/-- Canonical `R`-linear equivalence `ScaledDual R C c ≃ₗ[R] Module.Dual R C`. -/
def toModuleDual : ScaledDual R C c ≃ₗ[R] Module.Dual R C where
  toFun := ofDual
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem toModuleDual_apply (f : ScaledDual R C c) :
    toModuleDual R C c f = f.ofDual := by rfl
@[simp, grind =] theorem toModuleDual_symm_apply (f : Module.Dual R C) :
    (toModuleDual R C c).symm f = ⟨f⟩ := by rfl

instance instBracket [LieCoalgebraStruct R C] :
    Bracket (ScaledDual R C c) (ScaledDual R C c) :=
  ⟨fun f g ↦ ⟨scaledDualBracket R C c f.ofDual g.ofDual⟩⟩

@[simp, grind =] theorem ofDual_lie [LieCoalgebraStruct R C] (f g : ScaledDual R C c) :
    ⁅f, g⁆.ofDual = scaledDualBracket R C c f.ofDual g.ofDual := by rfl

@[simp, grind =] theorem lie_apply [LieCoalgebraStruct R C] (f g : ScaledDual R C c) (x : C) :
    ⁅f, g⁆ x = c * LinearMap.mul' R R (TensorProduct.map f.ofDual g.ofDual (cobracket x)) :=
  scaledDualBracket_apply c f.ofDual g.ofDual x

/-- For any Lie coalgebra `(C, δ)` over a `2`-torsion-free commutative ring `R` and any scalar
`c : R`, `ScaledDual R C c` is a `LieRing` under `[f, g]_c(x) = c * (f ⊗ g)(δ(x))`. -/
instance instLieRing [NoZeroSMulDivisors ℕ R] [LieCoalgebra R C] :
    LieRing (ScaledDual R C c) where
  add_lie _ _ _ := ScaledDual.ext (by simp [scaledDualBracket])
  lie_add _ _ _ := ScaledDual.ext (by simp [scaledDualBracket])
  lie_self f := ScaledDual.ext (by
    ext x
    simp [scaledDualBracket, dualBracket_self_of_noZeroSMulDivisors])
  leibniz_lie f g h := ScaledDual.ext (by
    ext x
    have hl := congrArg (fun φ : Module.Dual R C ↦ φ x)
      (dualBracket_leibniz f.ofDual g.ofDual h.ofDual)
    simp only [LinearMap.add_apply] at hl
    simp only [ofDual_add, ofDual_lie, LinearMap.add_apply, scaledDualBracket_def,
      LinearMap.smul_apply, map_smul, smul_eq_mul]
    rw [hl]
    ring)

/-- `ScaledDual R C c` is an `R`-Lie algebra under the scaled dual bracket
`[f, g]_c(x) = c * (f ⊗ g)(δ(x))` for any `2`-torsion-free commutative ring `R`. -/
instance instLieAlgebra [NoZeroSMulDivisors ℕ R] [LieCoalgebra R C] :
    LieAlgebra R (ScaledDual R C c) where
  lie_smul r f g := ScaledDual.ext (by
    ext x
    simp only [ofDual_lie, ofDual_smul, map_smul])

end ScaledDual

end LieCoalgebra

namespace LieAlgebra

open _root_.LieAlgebra

section CoSplitDefs

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] [LieCoalgebra R L]

/-- A Lie algebra `L` over a commutative ring `R` equipped with a Lie coalgebra structure
`δ : L →ₗ[R] L ⊗[R] L` is a *co-split Lie algebra* (and `δ` is a *co-splitting* of `L`) if
`[·,·] ∘ δ = id_L`. -/
@[mk_iff]
class IsCoSplitLieAlgebra : Prop where
  /-- Compatibility condition `[·,·] ∘ δ = id_L`. -/
  bracketTensor_comp_cobracket :
    bracketTensor R L ∘ₗ LieCoalgebra.cobracket (R := R) (C := L) = LinearMap.id

theorem isCoSplitLieAlgebra_def :
    IsCoSplitLieAlgebra R L ↔
      bracketTensor R L ∘ₗ LieCoalgebra.cobracket (R := R) (C := L) = LinearMap.id :=
  isCoSplitLieAlgebra_iff R L

@[simp, grind =] theorem bracketTensor_cobracket [IsCoSplitLieAlgebra R L] (x : L) :
    bracketTensor R L (LieCoalgebra.cobracket (R := R) x) = x :=
  DFunLike.congr_fun (IsCoSplitLieAlgebra.bracketTensor_comp_cobracket (R := R) (L := L)) x

/-- Every co-split Lie algebra `L` over a commutative ring `R` is perfect: `[L, L] = L`. -/
theorem derivedSeries_one_eq_top_of_isCoSplitLieAlgebra [IsCoSplitLieAlgebra R L] :
    LieAlgebra.derivedSeries R L 1 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hmem : ∀ t : L ⊗[R] L, bracketTensor R L t ∈ LieAlgebra.derivedSeries R L 1 := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      rw [bracketTensor_tmul, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) (LieSubmodule.mem_top b)
    | add t₁ t₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  rw [← bracketTensor_cobracket R L x]
  exact hmem (LieCoalgebra.cobracket (R := R) x)

end CoSplitDefs

section WeakCoSplitDefs

/-- A Lie algebra `L` over a field `K` equipped with a Lie coalgebra structure `δ` is a
*weak co-split Lie algebra* (and `δ` is a *weak co-splitting*) if `[·,·] ∘ δ` is represented by
an invertible diagonal matrix in some finite basis of `L`. -/
def IsWeakCoSplitLieAlgebra (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    [LieCoalgebra K L] : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin n) K L),
    let M := LinearMap.toMatrix b b (bracketTensor K L ∘ₗ LieCoalgebra.cobracket (R := K) (C := L))
    M.IsDiag ∧ IsUnit M

theorem isWeakCoSplitLieAlgebra_def {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieCoalgebra K L] :
    IsWeakCoSplitLieAlgebra K L ↔
      ∃ (n : ℕ) (b : Module.Basis (Fin n) K L),
        let M := LinearMap.toMatrix b b
          (bracketTensor K L ∘ₗ LieCoalgebra.cobracket (R := K) (C := L))
        M.IsDiag ∧ IsUnit M := Iff.rfl

/-- Equivalent eigenvector characterization of `IsWeakCoSplitLieAlgebra`: there is a finite basis
`b` of eigenvectors of `[·,·] ∘ δ` with all eigenvalues nonzero. -/
theorem isWeakCoSplitLieAlgebra_iff_exists_basis_smul {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [LieCoalgebra K L] :
    IsWeakCoSplitLieAlgebra K L ↔
      ∃ (n : ℕ) (b : Module.Basis (Fin n) K L) (d : Fin n → K),
        (∀ i, d i ≠ 0) ∧ ∀ i, bracketTensor K L (LieCoalgebra.cobracket (R := K) (b i)) =
          d i • b i := by
  constructor
  · rintro ⟨n, b, hdiag, hunit⟩
    let f : L →ₗ[K] L := bracketTensor K L ∘ₗ LieCoalgebra.cobracket (R := K) (C := L)
    let M := LinearMap.toMatrix b b f
    have hMeq : M = Matrix.diagonal M.diag := by
      ext j i
      rw [Matrix.diagonal_apply]
      by_cases hji : j = i
      · subst hji; simp [Matrix.diag]
      · simp only [hji, ↓reduceIte]; exact hdiag hji
    refine ⟨n, b, Matrix.diag M, ?_, ?_⟩
    · intro i hi
      have hdet : M.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det M).mp hunit |>.ne_zero
      rw [hMeq, Matrix.det_diagonal] at hdet
      exact hdet (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    · intro i
      have hcol : ∀ j, b.repr (bracketTensor K L (LieCoalgebra.cobracket (R := K) (b i))) j =
          if j = i then M i i else 0 := by
        intro j
        have hMji : M j i =
            b.repr (bracketTensor K L (LieCoalgebra.cobracket (R := K) (b i))) j :=
          LinearMap.toMatrix_apply b b f j i
        rw [← hMji]
        by_cases hji : j = i
        · subst hji; simp
        · simp only [hji, ↓reduceIte]; exact hdiag hji
      apply b.repr.injective
      ext j
      rw [hcol j, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hji : j = i
      · subst hji; simp [Matrix.diag]
      · have hij : i ≠ j := Ne.symm hji
        simp [hji, hij]
  · rintro ⟨n, b, d, hd_ne, hbd⟩
    have hM : LinearMap.toMatrix b b
        (bracketTensor K L ∘ₗ LieCoalgebra.cobracket (R := K) (C := L)) = Matrix.diagonal d := by
      ext j i
      rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, hbd i, map_smul, Finsupp.smul_apply,
        Module.Basis.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := Ne.symm hji
        simp [hji, hij]
    refine ⟨n, b, ?_, ?_⟩
    · rw [hM]; exact Matrix.isDiag_diagonal d
    · rw [hM, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd_ne i

/-- Every finite-dimensional co-split Lie algebra over a field is a weak co-split Lie algebra. -/
theorem isWeakCoSplitLieAlgebra_of_isCoSplitLieAlgebra {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [LieCoalgebra K L] [FiniteDimensional K L] [IsCoSplitLieAlgebra K L] :
    IsWeakCoSplitLieAlgebra K L := by
  rw [isWeakCoSplitLieAlgebra_iff_exists_basis_smul]
  refine ⟨Module.finrank K L, Module.finBasis K L, fun _ ↦ 1, fun _ ↦ one_ne_zero, fun i ↦ ?_⟩
  simp [bracketTensor_cobracket]

/-- Every weak co-split Lie algebra over a field satisfies `[L, L] = L`. -/
theorem derivedSeries_one_eq_top_of_isWeakCoSplitLieAlgebra {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [LieCoalgebra K L] (h : IsWeakCoSplitLieAlgebra K L) :
    LieAlgebra.derivedSeries K L 1 = ⊤ := by
  rcases (isWeakCoSplitLieAlgebra_iff_exists_basis_smul).mp h with ⟨n, b, d, hd_ne, hbd⟩
  have hmem : ∀ t : L ⊗[K] L, bracketTensor K L t ∈ LieAlgebra.derivedSeries K L 1 := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a c =>
      rw [bracketTensor_tmul, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) (LieSubmodule.mem_top c)
    | add t₁ t₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  rw [eq_top_iff]
  intro x _
  rw [← b.sum_repr x]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  have hi : d i • b i ∈ LieAlgebra.derivedSeries K L 1 := by
    rw [← hbd i]; exact hmem _
  have hinv := Submodule.smul_mem _ (d i)⁻¹ hi
  rwa [smul_smul, inv_mul_cancel₀ (hd_ne i), one_smul] at hinv

end WeakCoSplitDefs

section DualCoSplit

variable (K L : Type*) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieCoalgebra K L]

/-- The dual `LieCoalgebra` structure on `LieCoalgebra.Dual K L` transported from
`dualLieCoalgebra K L 1` (with dual cobracket `(δ_{L*} f)(x ⊗ y) = f ⁅x, y⁆`). -/
@[instance_reducible]
noncomputable def dualLieCoalgebraOfDual : LieCoalgebra K (LieCoalgebra.Dual K L) :=
  let _ : LieCoalgebra K (Module.Dual K L) := dualLieCoalgebra K L 1
  LieCoalgebra.ofLinearEquiv (LieCoalgebra.Dual.toModuleDual K L).symm

/-- Contravariant duality identity: on `LieCoalgebra.Dual K L` with `dualLieCoalgebraOfDual`,
the composition `δ* ∘ [·,·]*` equals the linear dual `([·,·] ∘ δ).dualMap` of `[·,·] ∘ δ`. -/
theorem dualBracketTensor_comp_dualCobracket (f : LieCoalgebra.Dual K L) (x : L) :
    let _ : LieCoalgebra K (LieCoalgebra.Dual K L) := dualLieCoalgebraOfDual K L
    (bracketTensor K (LieCoalgebra.Dual K L) (LieCoalgebra.cobracket (R := K) f)) x =
      f (bracketTensor K L (LieCoalgebra.cobracket (R := K) x)) := by
  dsimp only
  let _ : LieCoalgebra K (LieCoalgebra.Dual K L) := dualLieCoalgebraOfDual K L
  let e := (LieCoalgebra.Dual.toModuleDual K L).symm
  have hcomp : ∀ (t : Module.Dual K L ⊗[K] Module.Dual K L),
      (bracketTensor K (LieCoalgebra.Dual K L)
          (TensorProduct.map e.toLinearMap e.toLinearMap t)) x =
        TensorProduct.dualDistrib K L L t (LieCoalgebra.cobracket (R := K) x) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [TensorProduct.map_tmul, bracketTensor_tmul, LieCoalgebra.Dual.lie_apply,
        LinearEquiv.coe_coe, e, LieCoalgebra.Dual.toModuleDual_symm_apply]
      generalize LieCoalgebra.cobracket (R := K) x = w
      induction w using TensorProduct.inductionOn with
      | tmul a b => simp [TensorProduct.dualDistrib_apply]
      | add w₁ w₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | add t₁ t₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply]
      change (bracketTensor K (LieCoalgebra.Dual K L)
            (TensorProduct.map e.toLinearMap e.toLinearMap t₁)) x +
          (bracketTensor K (LieCoalgebra.Dual K L)
            (TensorProduct.map e.toLinearMap e.toLinearMap t₂)) x = _
      rw [h₁, h₂]
  have hcob :
      @LieCoalgebra.cobracket K (LieCoalgebra.Dual K L) _ _ _
          (dualLieCoalgebraOfDual K L).toLieCoalgebraStruct f =
        TensorProduct.map e.toLinearMap e.toLinearMap (dualCobracket K L 1 f.ofDual) := by
    let _ : LieCoalgebra K (Module.Dual K L) := dualLieCoalgebra K L 1
    rw [show dualLieCoalgebraOfDual K L = LieCoalgebra.ofLinearEquiv e from rfl,
      LieCoalgebra.cobracket_ofLinearEquiv e f]
    simp [e, cobracket_dualLieCoalgebra]
  rw [hcob, hcomp]
  have hdd : TensorProduct.dualDistrib K L L (dualCobracket K L 1 f.ofDual) =
      f.ofDual ∘ₗ bracketTensor K L := by
    refine TensorProduct.ext' fun a b ↦ ?_
    simp [dualDistrib_dualCobracket]
  rw [hdd]
  rfl

/-- Contravariant duality for co-split Lie algebras: if `L` is a finite-dimensional co-split Lie
algebra over a field `K` of characteristic zero, then `LieCoalgebra.Dual K L` with
`dualLieCoalgebraOfDual K L` is also a co-split Lie algebra. -/
theorem isCoSplitLieAlgebra_dual_of_isCoSplitLieAlgebra [IsCoSplitLieAlgebra K L] :
    let _ : LieCoalgebra K (LieCoalgebra.Dual K L) := dualLieCoalgebraOfDual K L
    IsCoSplitLieAlgebra K (LieCoalgebra.Dual K L) := by
  let _ : LieCoalgebra K (LieCoalgebra.Dual K L) := dualLieCoalgebraOfDual K L
  refine ⟨LinearMap.ext fun f ↦ LieCoalgebra.Dual.ext <| LinearMap.ext fun x ↦ ?_⟩
  change (bracketTensor K (LieCoalgebra.Dual K L) (LieCoalgebra.cobracket (R := K) f)) x = f x
  rw [dualBracketTensor_comp_dualCobracket K L f x, bracketTensor_cobracket K L x]

/-- Contravariant duality for weak co-split Lie algebras: if `L` is a finite-dimensional weak
co-split Lie algebra over a field `K` of characteristic zero, then `LieCoalgebra.Dual K L` with
`dualLieCoalgebraOfDual K L` is also a weak co-split Lie algebra. -/
theorem isWeakCoSplitLieAlgebra_dual_of_isWeakCoSplitLieAlgebra
    (h : IsWeakCoSplitLieAlgebra K L) :
    let _ : LieCoalgebra K (LieCoalgebra.Dual K L) := dualLieCoalgebraOfDual K L
    IsWeakCoSplitLieAlgebra K (LieCoalgebra.Dual K L) := by
  let _ : LieCoalgebra K (LieCoalgebra.Dual K L) := dualLieCoalgebraOfDual K L
  rcases (isWeakCoSplitLieAlgebra_iff_exists_basis_smul).mp h with ⟨n, b, d, hd_ne, hbd⟩
  rw [isWeakCoSplitLieAlgebra_iff_exists_basis_smul]
  let bStar : Module.Basis (Fin n) K (LieCoalgebra.Dual K L) :=
    b.dualBasis.map (LieCoalgebra.Dual.toModuleDual K L).symm
  refine ⟨n, bStar, d, hd_ne, fun i ↦ ?_⟩
  apply LieCoalgebra.Dual.ext
  apply b.ext
  intro j
  change (bracketTensor K (LieCoalgebra.Dual K L) (LieCoalgebra.cobracket (R := K) (bStar i)))
      (b j) = (d i • bStar i) (b j)
  rw [dualBracketTensor_comp_dualCobracket K L (bStar i) (b j), hbd j]
  simp only [bStar, Module.Basis.map_apply, LieCoalgebra.Dual.toModuleDual_symm_apply,
    LieCoalgebra.Dual.coe_mk, map_smul, smul_eq_mul]
  change d j * b.dualBasis i (b j) = d i * b.dualBasis i (b j)
  rw [Module.Basis.dualBasis_apply_self]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

end DualCoSplit

end LieAlgebra

end Papers.«arxiv_1008_2505»

end
