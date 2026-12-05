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

public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Papers.arxiv_1008_2505.TypeA
public import TauCeti.Algebra.Lie.Killing.DualBasis
public import TauCeti.Algebra.Lie.Killing.Duality
public import TauCeti.Algebra.Lie.Killing.InvariantForm
public import TauCeti.Algebra.Lie.Orthogonal.TypeD.Killing

/-!
# Co-Splitting Theorem for Finite-Dimensional Semisimple Lie Algebras

This module formalizes Section 6 of Limeng Xia and Naihong Hu, *"Introduction to co-split Lie
algebras"* (`arXiv:1008.2505v1`), together with the intrinsic Killing-form co-splitting construction
that proves the main theorem cleanly for all finite-dimensional simple and semisimple Lie algebras
over any field of characteristic zero (in particular $\mathbb{C}$):

* **Intrinsic Killing co-splitting** (`killingCobracket`, `killingLieCoalgebra`,
  `isCoSplitLieAlgebra_of_isKilling`): For any finite-dimensional Lie algebra $L$ with
  nondegenerate Killing form $\kappa$ over a field $K$, the canonical cobracket
  $$\delta_\kappa(x) = \sum_i [x, b_i] \otimes b^i$$
  (independent of the choice of basis $b$ and its Killing-dual basis $b^\vee$) is a Lie coalgebra
  structure satisfying $[\cdot, \cdot] \circ \delta_\kappa = \mathrm{id}_L$, the adjoint
  factorization $\mathrm{ad} = \eta \circ (\mathrm{id} \otimes \kappa^\flat) \circ \delta_\kappa$,
  and $\delta_\kappa$ equals the canonical dual cobracket transported via the Killing duality
  isomorphism $\kappa^\flat : L \simeq L^*$.
* **Section 6, Theorem 6.1 and Remark 6.1**: Every finite-dimensional simple (and more generally,
  every finite-dimensional semisimple) Lie algebra over a field $K$ of characteristic zero (and in
  particular over $\mathbb{C}$) admits a co-split Lie algebra structure
  (`exists_isCoSplitLieAlgebra_of_isSimple`, `exists_isCoSplitLieAlgebra_of_isSemisimple`,
  `exists_isCoSplitLieAlgebra_complex_of_isSimple`,
  `exists_isCoSplitLieAlgebra_complex_of_isSemisimple`).
* **Section 6, Steps 1–4 & Theorem 6.2 (restricted cobracket $\delta_{\mathrm{res}}$)**: Given an
  embedding $\rho : L \hookrightarrow \mathfrak{sl}_n(K)$ with nondegenerate trace-form pullback
  (proved automatically in `exists_ne_zero_hasFormRatio_of_isSimple` for any nonzero homomorphism
  from a finite-dimensional simple Lie algebra over an algebraically closed field of characteristic
  zero), we construct the orthogonal complement $M = \rho(L)^\perp \le \mathfrak{sl}_n(K)$
  (`orthoCompl`), prove it is a $\rho(L)$-submodule complementary to $\rho(L)$
  (`isCompl_range_orthoCompl`, Step 2), construct the orthogonal projection `orthoProj` and
  restricted cobracket `deltaRes` (Step 3), prove that
  $2n \delta_{\mathrm{res}} = c^{-1} \delta_\kappa$ where $c$ is the Killing-to-trace form
  ratio (`deltaRes_eq_smul_killingCobracket`), thereby proving directly that:
  - $(\rho(L), \delta_{\mathrm{res}})$ is a Lie coalgebra (Lemma 6.1),
  - $[\cdot, \cdot] \circ \delta_{\mathrm{res}} = (2nc)^{-1} \mathrm{id}_{\rho(L)}$ with nonzero
    scalar $(2nc)^{-1}$ (Lemma 6.2), and
  - $2n \, \eta \circ (\mathrm{id}_{\mathfrak{sl}_n} \otimes B^{-1}) \circ \delta_{\mathrm{res}} =
    \mathrm{ad}_{\rho(L)}|_{\rho(L)}$ on $\rho(L)$ and vanishes on $M$ (Theorem 6.2).
* **Intended-domain non-vacuity witnesses**: Explicit non-type-$A$ simple Lie algebra witness
  $\mathfrak{so}_8(\mathbb{C})$ (`typeD (Fin 4) ℂ`, dimension 28, rank 4) alongside
  $\mathfrak{sl}_3(\mathbb{C})$ (`sl (Fin 3) ℂ`), showing all hypotheses of Theorems 4.2, 5.1–5.3,
  6.1, and 6.2 are jointly inhabited on genuine non-degenerate objects.

## Main declarations

* `LieAlgebra.killingCobracket`, `LieAlgebra.killingLieCoalgebra`,
  `LieAlgebra.isCoSplitLieAlgebra_of_isKilling`,
  `LieAlgebra.ad_eq_tensorDualEndEquiv_comp_killingCobracket`.
* `LieAlgebra.exists_isCoSplitLieAlgebra_of_isSimple`,
  `LieAlgebra.exists_isCoSplitLieAlgebra_of_isSemisimple`,
  `LieAlgebra.exists_isCoSplitLieAlgebra_complex_of_isSimple`,
  `LieAlgebra.exists_isCoSplitLieAlgebra_complex_of_isSemisimple`.
* `LieAlgebra.SpecialLinear.exists_ne_zero_hasFormRatio_of_isSimple`,
  `LieAlgebra.SpecialLinear.orthoCompl`, `LieAlgebra.SpecialLinear.isCompl_range_orthoCompl`,
  `LieAlgebra.SpecialLinear.orthoProj`, `LieAlgebra.SpecialLinear.deltaRes`.
* `LieAlgebra.SpecialLinear.deltaResLieCoalgebra`,
  `LieAlgebra.SpecialLinear.bracketTensor_comp_deltaRes`,
  `LieAlgebra.SpecialLinear.ad_eq_smul_tensorDualEndEquiv_comp_deltaRes`,
  `LieAlgebra.SpecialLinear.ad_eq_smul_tensorDualEndEquiv_comp_deltaRes_add`.
* `LieAlgebra.exists_isCoSplitLieAlgebra_typeD_fin4_complex`,
  `LieAlgebra.exists_isCoSplitLieAlgebra_sl3_complex`.

## Source correspondence

In `main.tex` (`arXiv:1008.2505v1`):
* Section 6, Theorem 6.1: `LieAlgebra.exists_isCoSplitLieAlgebra_of_isSimple`,
  `LieAlgebra.exists_isCoSplitLieAlgebra_complex_of_isSimple`.
* Section 6, Steps 1–2: `LieAlgebra.SpecialLinear.exists_ne_zero_hasFormRatio_of_isSimple`,
  `LieAlgebra.SpecialLinear.orthoCompl`, `LieAlgebra.SpecialLinear.isCompl_range_orthoCompl`,
  `LieAlgebra.SpecialLinear.orthoCompl_lie_mem`.
* Section 6, Step 3 & Lemma 6.1: `LieAlgebra.SpecialLinear.deltaRes`,
  `LieAlgebra.SpecialLinear.deltaResLieCoalgebra`.
* Section 6, Step 4 & Lemma 6.2: `LieAlgebra.SpecialLinear.bracketTensor_comp_deltaRes`,
  `LieAlgebra.SpecialLinear.exists_ne_zero_bracketTensor_comp_deltaRes`.
* Section 6, Theorem 6.2: `LieAlgebra.SpecialLinear.ad_eq_smul_tensorDualEndEquiv_comp_deltaRes`,
  `LieAlgebra.SpecialLinear.tensorDualEndEquiv_deltaRes_eq_zero_of_mem_orthoCompl`,
  `LieAlgebra.SpecialLinear.ad_eq_smul_tensorDualEndEquiv_comp_deltaRes_add`.
* Section 6, Remark 6.1: `LieAlgebra.exists_isCoSplitLieAlgebra_of_isSemisimple`,
  `LieAlgebra.exists_isCoSplitLieAlgebra_complex_of_isSemisimple`.
-/

public section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Papers.«arxiv_1008_2505»

open _root_.LieAlgebra _root_.LieAlgebra.SpecialLinear

namespace LieAlgebra

section KillingCoSplit

variable (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.IsKilling K L]

/-- The canonical Killing cobracket `δ_κ : L →ₗ[K] L ⊗[K] L` on a finite-dimensional Lie algebra
with nondegenerate Killing form, obtained by transporting `dualCobracket K L (-1)` across the
Killing duality isomorphism `κ : L ≃ₗ L*`. -/
noncomputable def killingCobracket : L →ₗ[K] L ⊗[K] L :=
  let ν := (TauCeti.killingDuality K L).toLinearEquiv
  TensorProduct.map ν.symm.toLinearMap ν.symm.toLinearMap ∘ₗ
    dualCobracket K L (-1) ∘ₗ ν.toLinearMap

theorem killingCobracket_def :
    killingCobracket K L =
      let ν := (TauCeti.killingDuality K L).toLinearEquiv
      TensorProduct.map ν.symm.toLinearMap ν.symm.toLinearMap ∘ₗ
        dualCobracket K L (-1) ∘ₗ ν.toLinearMap := by rfl

/-- Pairing characterization of `killingCobracket`: for any `x, u, v : L`,
`(κ(u) ⊗ κ(v))(δ_κ(x)) = -κ(x, [u, v])`. -/
theorem killingForm_pair_killingCobracket (x u v : L) :
    LinearMap.mul' K K (TensorProduct.map (killingForm K L u) (killingForm K L v)
      (killingCobracket K L x)) = -killingForm K L x ⁅u, v⁆ := by
  let ν := (TauCeti.killingDuality K L).toLinearEquiv
  have hpair : ∀ t : Module.Dual K L ⊗[K] Module.Dual K L,
      LinearMap.mul' K K (TensorProduct.map (killingForm K L u) (killingForm K L v)
        (TensorProduct.map ν.symm.toLinearMap ν.symm.toLinearMap t)) =
      TensorProduct.dualDistrib K L L t (u ⊗ₜ[K] v) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul f g =>
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, LinearMap.mul'_apply,
        TensorProduct.dualDistrib_apply]
      have hfu : killingForm K L u (ν.symm f) = f u := by
        rw [LieModule.traceForm_comm]
        exact TauCeti.killingForm_killingDuality_symm_apply K L f u
      have hgv : killingForm K L v (ν.symm g) = g v := by
        rw [LieModule.traceForm_comm]
        exact TauCeti.killingForm_killingDuality_symm_apply K L g v
      rw [hfu, hgv]
    | add t₁ t₂ h₁ h₂ => simp [map_add, h₁, h₂]
  rw [killingCobracket_def, LinearMap.comp_apply, LinearMap.comp_apply, hpair,
    dualDistrib_dualCobracket]
  simp only [LinearEquiv.coe_toLinearMap, neg_one_mul]
  change -(TauCeti.killingDuality K L x ⁅u, v⁆) = -killingForm K L x ⁅u, v⁆
  rw [TauCeti.killingDuality_apply]

/-- Explicit dual-basis expansion of `killingCobracket`: for any finite basis `b` of `L` and its
Killing-dual basis `b' = TauCeti.killingDualBasis b`,
`δ_κ(x) = ∑ i, ⁅x, b i⁆ ⊗ₜ b' i`. -/
theorem killingCobracket_eq_sum_dualBasis {ι : Type*} [DecidableEq ι] [Fintype ι]
    (b : Module.Basis ι K L) (x : L) :
    killingCobracket K L x = ∑ i : ι, ⁅x, b i⁆ ⊗ₜ[K] TauCeti.killingDualBasis b i := by
  let ν := (TauCeti.killingDuality K L).toLinearEquiv
  apply (TensorProduct.congr ν ν ≪≫ₗ TensorProduct.dualDistribEquiv K L L).injective
  refine TensorProduct.ext' fun u v ↦ ?_
  have h1 : ∀ t : L ⊗[K] L,
      (TensorProduct.congr ν ν ≪≫ₗ TensorProduct.dualDistribEquiv K L L) t (u ⊗ₜ[K] v) =
        LinearMap.mul' K K (TensorProduct.map (killingForm K L u) (killingForm K L v) t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a c =>
      simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul,
        TensorProduct.dualDistribEquiv_tmul_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply]
      change TauCeti.killingDuality K L c v * TauCeti.killingDuality K L a u =
        killingForm K L u a * killingForm K L v c
      rw [TauCeti.killingDuality_apply, TauCeti.killingDuality_apply,
        LieModule.traceForm_comm K L L c v, LieModule.traceForm_comm K L L a u, mul_comm]
    | add t₁ t₂ ht₁ ht₂ =>
      rw [map_add, LinearMap.add_apply, map_add, map_add, ht₁, ht₂]
  rw [h1, h1, killingForm_pair_killingCobracket, map_sum, map_sum]
  simp only [TensorProduct.map_tmul, LinearMap.mul'_apply]
  have hsum :
      ∑ i : ι, killingForm K L u ⁅x, b i⁆ * killingForm K L v (TauCeti.killingDualBasis b i) =
        killingForm K L u ⁅x, v⁆ := by
    have hv2 := LinearMap.BilinForm.sum_apply_dualBasis_smul
      (LieAlgebra.IsKilling.killingForm_nondegenerate K L) b v
    calc
      ∑ i : ι, killingForm K L u ⁅x, b i⁆ * killingForm K L v (TauCeti.killingDualBasis b i)
        = ∑ i : ι, killingForm K L (TauCeti.killingDualBasis b i) v *
            killingForm K L u ⁅x, b i⁆ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [LieModule.traceForm_comm K L L v _, mul_comm]
      _ = killingForm K L u
            ⁅x, ∑ i : ι, killingForm K L (TauCeti.killingDualBasis b i) v • b i⁆ := by
          simp only [lie_sum, lie_smul, map_sum, map_smul, smul_eq_mul]
      _ = killingForm K L u ⁅x, v⁆ := by rw [hv2]
  rw [hsum]
  have ha : killingForm K L ⁅x, u⁆ v = killingForm K L x ⁅u, v⁆ :=
    LieModule.traceForm_apply_lie_apply K L L x u v
  have hb : killingForm K L ⁅x, u⁆ v = -killingForm K L u ⁅x, v⁆ :=
    LieModule.traceForm_apply_lie_apply' K L L x u v
  rw [← ha, hb, neg_neg]

/-- Canonical `LieCoalgebra` structure on any finite-dimensional Lie algebra `L` with
nondegenerate Killing form (`LieAlgebra.IsKilling K L`), induced by `killingCobracket K L`. -/
@[instance_reducible]
noncomputable def killingLieCoalgebra : LieCoalgebra K L :=
  let _ : LieCoalgebra K (Module.Dual K L) := dualLieCoalgebra K L (-1)
  LieCoalgebra.ofLinearEquiv (TauCeti.killingDuality K L).toLinearEquiv.symm

theorem cobracket_killingLieCoalgebra_eq :
    @LieCoalgebra.cobracket K L _ _ _ (killingLieCoalgebra K L).toLieCoalgebraStruct =
      killingCobracket K L := by
  let _ : LieCoalgebra K (Module.Dual K L) := dualLieCoalgebra K L (-1)
  let ν := (TauCeti.killingDuality K L).toLinearEquiv
  ext x
  rw [show killingLieCoalgebra K L = LieCoalgebra.ofLinearEquiv ν.symm from rfl,
    LieCoalgebra.cobracket_ofLinearEquiv ν.symm x]
  simp only [LinearEquiv.symm_symm, cobracket_dualLieCoalgebra, killingCobracket_def,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rfl

theorem cobracket_killingLieCoalgebra (x : L) :
    @LieCoalgebra.cobracket K L _ _ _ (killingLieCoalgebra K L).toLieCoalgebraStruct x =
      killingCobracket K L x :=
  DFunLike.congr_fun (cobracket_killingLieCoalgebra_eq K L) x

/-- Every finite-dimensional Lie algebra `L` with nondegenerate Killing form over any field `K` is
a co-split Lie algebra under `killingLieCoalgebra K L`. -/
theorem isCoSplitLieAlgebra_of_isKilling :
    let _ : LieCoalgebra K L := killingLieCoalgebra K L
    IsCoSplitLieAlgebra K L := by
  dsimp only
  let _ : LieCoalgebra K L := killingLieCoalgebra K L
  refine ⟨LinearMap.ext fun x ↦ ?_⟩
  change bracketTensor K L (@LieCoalgebra.cobracket K L _ _ _
    (killingLieCoalgebra K L).toLieCoalgebraStruct x) = x
  rw [cobracket_killingLieCoalgebra, killingCobracket_eq_sum_dualBasis K L (Module.finBasis K L),
    map_sum]
  simp only [bracketTensor_tmul]
  exact TauCeti.sum_lie_lie_killingDualBasis (Module.finBasis K L) x

/-- On any finite-dimensional Lie algebra `L` with nondegenerate Killing form over a field `K`,
the adjoint representation factors as `ad = η ∘ (id ⊗ κ) ∘ δ_κ`, where `η = tensorDualEndEquiv K L`
and `κ = TauCeti.killingDuality K L`. -/
theorem ad_eq_tensorDualEndEquiv_comp_killingCobracket :
    (LieAlgebra.ad K L).toLinearMap =
      (SpecialLinear.tensorDualEndEquiv K L).toLinearMap ∘ₗ
        ((TauCeti.killingDuality K L).toLinearEquiv.toLinearMap.lTensor L) ∘ₗ
        killingCobracket K L := by
  ext1 x; ext1 y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    killingCobracket_eq_sum_dualBasis K L (Module.finBasis K L) x, map_sum, map_sum,
    LinearMap.sum_apply]
  simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
    SpecialLinear.tensorDualEndEquiv_tmul]
  change ⁅x, y⁆ = ∑ i,
      TauCeti.killingDuality K L (TauCeti.killingDualBasis (Module.finBasis K L) i) y •
      ⁅x, Module.finBasis K L i⁆
  simp only [TauCeti.killingDuality_apply, ← lie_smul, ← lie_sum]
  congr 1
  exact (LinearMap.BilinForm.sum_apply_dualBasis_smul
    (LieAlgebra.IsKilling.killingForm_nondegenerate K L) (Module.finBasis K L) y).symm

end KillingCoSplit

section CoSplittingTheorem

/-- Any finite-dimensional simple Lie algebra `L` over a field `K` of characteristic zero admits
a co-split Lie algebra structure. -/
theorem exists_isCoSplitLieAlgebra_of_isSimple (K L : Type*) [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsSimple K L] :
    ∃ (_ : LieCoalgebra K L), IsCoSplitLieAlgebra K L :=
  ⟨killingLieCoalgebra K L, isCoSplitLieAlgebra_of_isKilling K L⟩

/-- Any finite-dimensional complex simple Lie algebra admits a co-split Lie algebra structure. -/
theorem exists_isCoSplitLieAlgebra_complex_of_isSimple (L : Type*)
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L] :
    ∃ (_ : LieCoalgebra ℂ L), IsCoSplitLieAlgebra ℂ L :=
  exists_isCoSplitLieAlgebra_of_isSimple ℂ L

/-- Any finite-dimensional semisimple Lie algebra `L` over a field `K` of characteristic zero
admits a co-split Lie algebra structure. -/
theorem exists_isCoSplitLieAlgebra_of_isSemisimple (K L : Type*) [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsSemisimple K L] :
    ∃ (_ : LieCoalgebra K L), IsCoSplitLieAlgebra K L :=
  ⟨killingLieCoalgebra K L, isCoSplitLieAlgebra_of_isKilling K L⟩

/-- Any finite-dimensional complex semisimple Lie algebra admits a co-split Lie algebra
structure. -/
theorem exists_isCoSplitLieAlgebra_complex_of_isSemisimple (L : Type*)
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsSemisimple ℂ L] :
    ∃ (_ : LieCoalgebra ℂ L), IsCoSplitLieAlgebra ℂ L :=
  exists_isCoSplitLieAlgebra_of_isSemisimple ℂ L

end CoSplittingTheorem

end LieAlgebra

/-! ### Restricted Cobracket $\delta_{\mathrm{res}}$ for Representations into $\mathfrak{sl}_m$ -/

namespace LieAlgebra.SpecialLinear

section RestrictedCobracket

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  {m : ℕ} (hm : m ≠ 0)

theorem slFormB_comm (x y : sl (Fin m) K) : slFormB K hm x y = slFormB K hm y x := by
  rw [slFormB_eq_traceBilinForm]; exact traceBilinForm_comm (Fin m) K x y

theorem slFormB_isSymm : (slFormB K hm).IsSymm := ⟨slFormB_comm hm⟩

/-- The orthogonal complement `{z ∈ sl_m(K) | (z, ρ(x))_B = 0 ∀ x ∈ L}` of the image of `ρ` in
`sl_m(K)` with respect to `slFormB K hm`. -/
noncomputable def orthoCompl (ρ : L →ₗ⁅K⁆ sl (Fin m) K) : Submodule K (sl (Fin m) K) :=
  (slFormB K hm).orthogonal (LinearMap.range ρ.toLinearMap)

theorem mem_orthoCompl_iff (ρ : L →ₗ⁅K⁆ sl (Fin m) K) (z : sl (Fin m) K) :
    z ∈ orthoCompl hm ρ ↔ ∀ x : L, slFormB K hm z (ρ x) = 0 := by
  rw [orthoCompl, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h x
    have hx := h (ρ x) (LinearMap.mem_range_self ρ.toLinearMap x)
    exact (slFormB_comm hm (ρ x) z).symm.trans hx
  · rintro h _ ⟨x, rfl⟩
    exact (slFormB_comm hm (ρ x) z).trans (h x)

/-- The orthogonal complement `orthoCompl hm ρ` is stable under the adjoint action of `ρ(L)`:
for all `x : L` and `z ∈ orthoCompl hm ρ`, `⁅ρ x, z⁆ ∈ orthoCompl hm ρ`. -/
theorem orthoCompl_lie_mem (ρ : L →ₗ⁅K⁆ sl (Fin m) K) {z : sl (Fin m) K}
    (hz : z ∈ orthoCompl hm ρ) (x : L) :
    ⁅ρ x, z⁆ ∈ orthoCompl hm ρ := by
  rw [mem_orthoCompl_iff] at hz ⊢
  intro y
  rw [slFormB_eq_traceBilinForm K hm]
  have hinv := traceBilinForm_lieInvariant (Fin m) K (ρ x) z (ρ y)
  rw [hinv, ← ρ.map_lie, neg_eq_zero, ← slFormB_eq_traceBilinForm K hm]
  exact hz ⁅x, y⁆

/-- Whenever `ρ : L →ₗ⁅K⁆ sl_m(K)` pulls `slFormB K hm` back to a nonzero multiple `c ≠ 0` of
`killingForm K L` on a Killing Lie algebra `L`, `sl_m(K)` splits as `range ρ ⊕ orthoCompl hm ρ`. -/
theorem isCompl_range_orthoCompl [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (ρ : L →ₗ⁅K⁆ sl (Fin m) K) {c : K} (hc : c ≠ 0)
    (hform : ρ.HasFormRatio (killingForm K L) (slFormB K hm) c) :
    IsCompl (LinearMap.range ρ.toLinearMap) (orthoCompl hm ρ) := by
  rw [orthoCompl]
  exact LinearMap.BilinForm.isCompl_range_orthogonal_of_adjointRetract
    (ν₁ := (TauCeti.killingDuality K L).toLinearEquiv)
    (ν₂ := (slDualEquiv K hm).symm)
    (TauCeti.killingDuality_apply K L)
    (fun x y ↦ (slFormB_apply K hm x y).symm)
    (slFormB_isSymm hm).isRefl hc (fun x y ↦ hform.apply x y)

/-- The orthogonal retraction `sl_m(K) →ₗ[K] L` associated with a Killing-to-trace form ratio `c`,
satisfying `orthoRetract ∘ ρ = id` and `ker orthoRetract = orthoCompl hm ρ` when `c ≠ 0`. -/
noncomputable def orthoRetract [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (ρ : L →ₗ⁅K⁆ sl (Fin m) K) (c : K) : sl (Fin m) K →ₗ[K] L :=
  LinearMap.BilinForm.adjointRetract
    (TauCeti.killingDuality K L).toLinearEquiv (slDualEquiv K hm).symm ρ.toLinearMap c

theorem orthoRetract_comp_eq_id [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (ρ : L →ₗ⁅K⁆ sl (Fin m) K) {c : K} (hc : c ≠ 0)
    (hform : ρ.HasFormRatio (killingForm K L) (slFormB K hm) c) :
    orthoRetract hm ρ c ∘ₗ ρ.toLinearMap = LinearMap.id :=
  LieHom.adjointRetract_comp (TauCeti.killingDuality_apply K L)
    (fun x y ↦ (slFormB_apply K hm x y).symm) hc hform

theorem orthoRetract_apply_of_mem_orthoCompl [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (ρ : L →ₗ⁅K⁆ sl (Fin m) K) {c : K} (hc : c ≠ 0) {z : sl (Fin m) K}
    (hz : z ∈ orthoCompl hm ρ) :
    orthoRetract hm ρ c z = 0 := by
  have hker : LinearMap.ker (orthoRetract hm ρ c) = orthoCompl hm ρ :=
    LinearMap.BilinForm.ker_adjointRetract (TauCeti.killingDuality K L).toLinearEquiv
      (fun x y ↦ (slFormB_apply K hm x y).symm) (slFormB_isSymm hm).isRefl
      ρ.toLinearMap hc
  rw [← hker, LinearMap.mem_ker] at hz
  exact hz

/-- The orthogonal projection `sl_m(K) →ₗ[K] sl_m(K)` onto `range ρ` along `orthoCompl hm ρ`. -/
noncomputable def orthoProj [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (ρ : L →ₗ⁅K⁆ sl (Fin m) K) (c : K) : sl (Fin m) K →ₗ[K] sl (Fin m) K :=
  ρ.toLinearMap ∘ₗ orthoRetract hm ρ c

@[simp, grind =] theorem orthoProj_apply_range [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (ρ : L →ₗ⁅K⁆ sl (Fin m) K) {c : K} (hc : c ≠ 0)
    (hform : ρ.HasFormRatio (killingForm K L) (slFormB K hm) c) (x : L) :
    orthoProj hm ρ c (ρ x) = ρ x := by
  change ρ (orthoRetract hm ρ c (ρ x)) = ρ x
  have h := DFunLike.congr_fun (orthoRetract_comp_eq_id hm ρ hc hform) x
  simpa using congrArg ρ h

@[simp, grind =] theorem orthoProj_apply_orthoCompl [FiniteDimensional K L]
    [LieAlgebra.IsKilling K L] (ρ : L →ₗ⁅K⁆ sl (Fin m) K) {c : K} (hc : c ≠ 0)
    {z : sl (Fin m) K} (hz : z ∈ orthoCompl hm ρ) :
    orthoProj hm ρ c z = 0 := by
  change ρ (orthoRetract hm ρ c z) = 0
  rw [orthoRetract_apply_of_mem_orthoCompl hm ρ hc hz, map_zero]

/-- The restricted cobracket `L →ₗ[K] L ⊗[K] L` obtained by composing `slCobracket K m ∘ ρ` with
the tensor square of `orthoRetract hm ρ c`. -/
noncomputable def deltaRes [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (ρ : L →ₗ⁅K⁆ sl (Fin m) K) (c : K) : L →ₗ[K] L ⊗[K] L :=
  TensorProduct.map (orthoRetract hm ρ c) (orthoRetract hm ρ c) ∘ₗ
    slCobracket K m ∘ₗ ρ.toLinearMap

/-- The ambient restricted cobracket `L →ₗ[K] sl_m(K) ⊗[K] sl_m(K)` obtained by applying
`orthoProj ⊗ orthoProj` to `slCobracket K m (ρ x)`. -/
noncomputable def deltaResAmbient [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (ρ : L →ₗ⁅K⁆ sl (Fin m) K) (c : K) : L →ₗ[K] sl (Fin m) K ⊗[K] sl (Fin m) K :=
  TensorProduct.map (orthoProj hm ρ c) (orthoProj hm ρ c) ∘ₗ
    slCobracket K m ∘ₗ ρ.toLinearMap

theorem deltaResAmbient_eq_map_deltaRes [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (ρ : L →ₗ⁅K⁆ sl (Fin m) K) (c : K) (x : L) :
    deltaResAmbient hm ρ c x =
      TensorProduct.map ρ.toLinearMap ρ.toLinearMap (deltaRes hm ρ c x) := by
  simp only [deltaResAmbient, deltaRes, orthoProj, LinearMap.comp_apply, TensorProduct.map_map]

/-- Whenever `ρ : L →ₗ⁅K⁆ sl_m(K)` satisfies `(ρ(x), ρ(y))_B = c * κ_L(x, y)` with `c ≠ 0`, the
restricted cobracket `deltaRes hm ρ c` coincides with `((2 * m * c)⁻¹) • killingCobracket K L`. -/
theorem deltaRes_eq_smul_killingCobracket [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (ρ : L →ₗ⁅K⁆ sl (Fin m) K) {c : K} (hc : c ≠ 0)
    (hform : ρ.HasFormRatio (killingForm K L) (slFormB K hm) c) (x : L) :
    deltaRes hm ρ c x = ((2 * (m : K) * c)⁻¹) • killingCobracket K L x := by
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have h2m : (2 * (m : K)) ≠ 0 := mul_ne_zero two_ne_zero hmK
  let ν := (TauCeti.killingDuality K L).toLinearEquiv
  apply (TensorProduct.congr ν ν ≪≫ₗ TensorProduct.dualDistribEquiv K L L).injective
  refine TensorProduct.ext' fun u v ↦ ?_
  have hpair : ∀ t : L ⊗[K] L,
      (TensorProduct.congr ν ν ≪≫ₗ TensorProduct.dualDistribEquiv K L L) t (u ⊗ₜ[K] v) =
        LinearMap.mul' K K (TensorProduct.map (killingForm K L u) (killingForm K L v) t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul,
        TensorProduct.dualDistribEquiv_tmul_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply]
      change TauCeti.killingDuality K L b v * TauCeti.killingDuality K L a u =
        killingForm K L u a * killingForm K L v b
      rw [TauCeti.killingDuality_apply, TauCeti.killingDuality_apply,
        LieModule.traceForm_comm K L L b v, LieModule.traceForm_comm K L L a u, mul_comm]
    | add t₁ t₂ ht₁ ht₂ =>
      rw [map_add, LinearMap.add_apply, map_add, map_add, ht₁, ht₂]
  rw [hpair, map_smul, LinearMap.smul_apply, smul_eq_mul, hpair, killingForm_pair_killingCobracket]
  have hpull : ∀ w : L,
      killingForm K L w ∘ₗ orthoRetract hm ρ c = c⁻¹ • (slFormB K hm (ρ w)) := by
    intro w; ext y
    rw [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, LieModule.traceForm_comm]
    have h := LinearMap.BilinForm.bilin_adjointRetract_left
      (ν₁ := (TauCeti.killingDuality K L).toLinearEquiv)
      (ν₂ := (slDualEquiv K hm).symm)
      (TauCeti.killingDuality_apply K L) (fun a b ↦ (slFormB_apply K hm a b).symm)
      ρ.toLinearMap c y w
    change killingForm K L (LinearMap.BilinForm.adjointRetract
        (TauCeti.killingDuality K L).toLinearEquiv (slDualEquiv K hm).symm ρ.toLinearMap c y) w =
      c⁻¹ * slFormB K hm (ρ w) y
    rw [h, LieHom.coe_toLinearMap, slFormB_comm hm y (ρ w)]
  rw [deltaRes, LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_map,
    hpull u, hpull v, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
    LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hU : slFormB K hm (ρ u) =
      TauCeti.traceBilinForm K (Fin m) (ρ u : Matrix (Fin m) (Fin m) K) ∘ₗ
        (sl (Fin m) K).incl.toLinearMap := by
    ext y
    rw [slFormB_apply, slDualEquiv_symm_apply, LinearMap.comp_apply, LieHom.coe_toLinearMap,
      LieSubalgebra.coe_incl, TauCeti.traceBilinForm_apply]
  have hV : slFormB K hm (ρ v) =
      TauCeti.traceBilinForm K (Fin m) (ρ v : Matrix (Fin m) (Fin m) K) ∘ₗ
        (sl (Fin m) K).incl.toLinearMap := by
    ext y
    rw [slFormB_apply, slDualEquiv_symm_apply, LinearMap.comp_apply, LieHom.coe_toLinearMap,
      LieSubalgebra.coe_incl, TauCeti.traceBilinForm_apply]
  rw [hU, hV, ← TensorProduct.map_map, map_incl_slCobracket, LieHom.coe_toLinearMap]
  have htr : LinearMap.mul' K K (TensorProduct.map
        (TauCeti.traceBilinForm K (Fin m) (ρ u : Matrix (Fin m) (Fin m) K))
        (TauCeti.traceBilinForm K (Fin m) (ρ v : Matrix (Fin m) (Fin m) K))
        (glCobracket K m (ρ x : Matrix (Fin m) (Fin m) K))) =
      ((2 * (m : K))⁻¹) * (-slFormB K hm (ρ ⁅u, v⁆) (ρ x)) := by
    rw [trace_pair_glCobracket, slFormB_apply, slDualEquiv_symm_apply, ρ.map_lie]
    change ((2 * (m : K))⁻¹) *
        ((((ρ v : Matrix (Fin m) (Fin m) K) * ρ u - ρ u * ρ v) * ρ x).trace) =
      ((2 * (m : K))⁻¹) *
        -((((ρ u : Matrix (Fin m) (Fin m) K) * ρ v - ρ v * ρ u) * ρ x).trace)
    rw [← Matrix.trace_neg, ← Matrix.neg_mul, neg_sub]
  rw [htr, hform.apply ⁅u, v⁆ x, LieModule.traceForm_comm K L L ⁅u, v⁆ x]
  field_simp [hc, h2m]

/-- The restricted cobracket `deltaRes hm ρ c` equips `L` with a `LieCoalgebra` structure whenever
`ρ : L →ₗ⁅K⁆ sl_m(K)` has nonzero Killing-to-trace form ratio `c ≠ 0`. -/
@[instance_reducible]
noncomputable def deltaResLieCoalgebra [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (ρ : L →ₗ⁅K⁆ sl (Fin m) K) {c : K} (hc : c ≠ 0)
    (hform : ρ.HasFormRatio (killingForm K L) (slFormB K hm) c) :
    LieCoalgebra K L where
  cobracket := deltaRes hm ρ c
  coskew x := by
    rw [deltaRes_eq_smul_killingCobracket hm ρ hc hform x, map_smul, ← smul_neg]
    congr 1
    let _ : LieCoalgebra K L := killingLieCoalgebra K L
    simpa [cobracket_killingLieCoalgebra] using LieCoalgebra.comm_cobracket (R := K) x
  cojacobi x := by
    let α : K := (2 * (m : K) * c)⁻¹
    have hδ : deltaRes hm ρ c = α • killingCobracket K L :=
      LinearMap.ext (deltaRes_eq_smul_killingCobracket hm ρ hc hform)
    rw [hδ, LinearMap.smul_apply, LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul,
      map_smul, map_smul]
    have hcj : TensorProduct.cyclicSum K L ((killingCobracket K L).rTensor L
        (killingCobracket K L x)) = 0 := by
      let _ : LieCoalgebra K L := killingLieCoalgebra K L
      have h0 := LieCoalgebra.cyclicSum_rTensor_cobracket (R := K) (C := L) x
      rwa [cobracket_killingLieCoalgebra_eq K L] at h0
    rw [hcj, smul_zero, smul_zero]

/-- For a representation `ρ : L →ₗ⁅K⁆ sl_m(K)` with nonzero Killing-to-trace form ratio `c ≠ 0`,
`bracketTensor K L ∘ₗ deltaRes hm ρ c = ((2 * m * c)⁻¹) • LinearMap.id`. -/
theorem bracketTensor_comp_deltaRes [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (ρ : L →ₗ⁅K⁆ sl (Fin m) K) {c : K} (hc : c ≠ 0)
    (hform : ρ.HasFormRatio (killingForm K L) (slFormB K hm) c) :
    bracketTensor K L ∘ₗ deltaRes hm ρ c = ((2 * (m : K) * c)⁻¹) • LinearMap.id := by
  ext x
  rw [LinearMap.comp_apply, deltaRes_eq_smul_killingCobracket hm ρ hc hform x, map_smul]
  have hcosplit : bracketTensor K L (killingCobracket K L x) = x := by
    let _ : LieCoalgebra K L := killingLieCoalgebra K L
    have _ : IsCoSplitLieAlgebra K L := isCoSplitLieAlgebra_of_isKilling K L
    simpa [cobracket_killingLieCoalgebra] using bracketTensor_cobracket K L x
  rw [hcosplit, LinearMap.smul_apply, LinearMap.id_apply]

/-- For a representation `ρ : L →ₗ⁅K⁆ sl_m(K)` with nonzero Killing-to-trace form ratio `c ≠ 0`,
`[·,·] ∘ deltaRes hm ρ c` is a nonzero scalar multiple of `LinearMap.id`. -/
theorem exists_ne_zero_bracketTensor_comp_deltaRes [FiniteDimensional K L]
    [LieAlgebra.IsKilling K L] (ρ : L →ₗ⁅K⁆ sl (Fin m) K) {c : K} (hc : c ≠ 0)
    (hform : ρ.HasFormRatio (killingForm K L) (slFormB K hm) c) :
    ∃ a : K, a ≠ 0 ∧ bracketTensor K L ∘ₗ deltaRes hm ρ c = a • LinearMap.id := by
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm
  refine ⟨(2 * (m : K) * c)⁻¹, inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hmK) hc),
    bracketTensor_comp_deltaRes hm ρ hc hform⟩

/-- For all `x, y : L` and any `ρ : L →ₗ⁅K⁆ sl_m(K)` with nonzero Killing-to-trace form ratio
`c ≠ 0`, `2m • (η ∘ (id_{sl_m} ⊗ B⁻¹) ∘ deltaResAmbient)(x)(ρ y) = ⁅ρ x, ρ y⁆`. -/
theorem ad_eq_smul_tensorDualEndEquiv_comp_deltaRes [FiniteDimensional K L]
    [LieAlgebra.IsKilling K L] (ρ : L →ₗ⁅K⁆ sl (Fin m) K) {c : K} (hc : c ≠ 0)
    (hform : ρ.HasFormRatio (killingForm K L) (slFormB K hm) c) (x y : L) :
    (2 * (m : K)) •
        tensorDualEndEquiv K (sl (Fin m) K)
          (((slDualEquiv K hm).symm.toLinearMap.lTensor (sl (Fin m) K))
            (deltaResAmbient hm ρ c x)) (ρ y) =
      ⁅ρ x, ρ y⁆ := by
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have h2m : (2 * (m : K)) ≠ 0 := mul_ne_zero two_ne_zero hmK
  rw [deltaResAmbient_eq_map_deltaRes, deltaRes_eq_smul_killingCobracket hm ρ hc hform x,
    map_smul, map_smul, map_smul, LinearMap.smul_apply, smul_smul]
  have hcoeff : (2 * (m : K)) * (2 * (m : K) * c)⁻¹ = c⁻¹ := by field_simp [h2m, hc]
  rw [hcoeff]
  have heval : ∀ t : L ⊗[K] L,
      tensorDualEndEquiv K (sl (Fin m) K)
        (((slDualEquiv K hm).symm.toLinearMap.lTensor (sl (Fin m) K))
          (TensorProduct.map ρ.toLinearMap ρ.toLinearMap t)) (ρ y) =
        c • ρ (tensorDualEndEquiv K L
          (((TauCeti.killingDuality K L).toLinearEquiv.toLinearMap.lTensor L) t) y) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
        tensorDualEndEquiv_tmul, LieHom.coe_toLinearMap, map_smul, smul_smul]
      rw [← slFormB_apply K hm (ρ b) (ρ y), hform.apply b y]
      have hkd : (TauCeti.killingDuality K L).toLinearEquiv b y = killingForm K L b y :=
        TauCeti.killingDuality_apply K L b y
      rw [hkd]
    | add t₁ t₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, LinearMap.add_apply, h₁, h₂, map_add, map_add,
        LinearMap.add_apply, map_add, smul_add]
  rw [heval, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have had := DFunLike.congr_fun
    (DFunLike.congr_fun (ad_eq_tensorDualEndEquiv_comp_killingCobracket K L) x) y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at had
  rw [← had]
  exact ρ.map_lie x y

/-- For all `x : L` and `z ∈ orthoCompl hm ρ`,
`2m • (η ∘ (id_{sl_m} ⊗ B⁻¹) ∘ deltaResAmbient)(x)(z) = 0`. -/
theorem tensorDualEndEquiv_deltaRes_eq_zero_of_mem_orthoCompl [FiniteDimensional K L]
    [LieAlgebra.IsKilling K L] (ρ : L →ₗ⁅K⁆ sl (Fin m) K) (c : K) (x : L)
    {z : sl (Fin m) K} (hz : z ∈ orthoCompl hm ρ) :
    (2 * (m : K)) •
        tensorDualEndEquiv K (sl (Fin m) K)
          (((slDualEquiv K hm).symm.toLinearMap.lTensor (sl (Fin m) K))
            (deltaResAmbient hm ρ c x)) z = 0 := by
  rw [deltaResAmbient_eq_map_deltaRes]
  suffices h0 : ∀ t : L ⊗[K] L,
      tensorDualEndEquiv K (sl (Fin m) K)
        (((slDualEquiv K hm).symm.toLinearMap.lTensor (sl (Fin m) K))
          (TensorProduct.map ρ.toLinearMap ρ.toLinearMap t)) z = 0 by
    rw [h0, smul_zero]
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
      tensorDualEndEquiv_tmul, LieHom.coe_toLinearMap]
    rw [← slFormB_apply K hm (ρ b) z, slFormB_comm hm (ρ b) z,
      (mem_orthoCompl_iff hm ρ z).mp hz b, zero_smul]
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, h₁, h₂, add_zero]

/-- For any finite-dimensional simple Lie algebra `L` over an algebraically closed field `K` of
characteristic zero and any nonzero Lie homomorphism `ρ : L →ₗ⁅K⁆ sl (Fin m) K` (`m ≠ 0`), `ρ` is
injective and pulls `slFormB K hm` back to a nonzero scalar multiple `c • killingForm K L`. -/
theorem exists_ne_zero_hasFormRatio_of_isSimple [IsAlgClosed K] [FiniteDimensional K L]
    [LieAlgebra.IsSimple K L] (ρ : L →ₗ⁅K⁆ sl (Fin m) K) (hρ : ρ ≠ 0) :
    Function.Injective ρ ∧
      ∃ c : K, c ≠ 0 ∧ ρ.HasFormRatio (killingForm K L) (slFormB K hm) c := by
  have _ : LieModule.IsIrreducible K L L := inferInstance
  have _ : LieAlgebra.IsKilling K L := inferInstance
  have hinv : (slFormB K hm).lieInvariant (sl (Fin m) K) := by
    rw [slFormB_eq_traceBilinForm K hm]; exact traceBilinForm_lieInvariant (Fin m) K
  have hker : ρ.ker = ⊥ := by
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (R := K) ρ.ker with h | h
    · exact h
    · exfalso; apply hρ; refine LieHom.ext fun x ↦ ?_
      have hx : x ∈ ρ.ker := h ▸ LieSubmodule.mem_top x
      exact LieHom.mem_ker.mp hx
  have hinj : Function.Injective ρ := (LieHom.ker_eq_bot ρ).mp hker
  obtain ⟨c, hc, _⟩ := LieHom.existsUnique_hasFormRatio_of_isKilling hinv ρ
  refine ⟨hinj, c, ?_, hc⟩
  intro hc0
  rw [hc0] at hc
  let φ : L →ₗ⁅K⁆ Module.End K (Fin m → K) :=
    ((@lieEquivMatrix' K _ (Fin m) _ _).symm : Matrix (Fin m) (Fin m) K →ₗ⁅K⁆
      Module.End K (Fin m → K)).comp ((sl (Fin m) K).incl.comp ρ)
  let _ : LieRingModule L (Fin m → K) :=
    { bracket := fun x v ↦ φ x v
      add_lie := fun x y v ↦ by simp [map_add]
      lie_add := fun x v w ↦ map_add (φ x) v w
      leibniz_lie := fun x y v ↦ by
        have h := φ.map_lie x y
        change (φ x) ((φ y) v) = (φ ⁅x, y⁆) v + (φ y) ((φ x) v)
        rw [h]
        change (φ x) ((φ y) v) = (φ x * φ y - φ y * φ x) v + (φ y) ((φ x) v)
        simp only [LinearMap.sub_apply, mul_apply_eq_comp]
        abel }
  let _ : LieModule K L (Fin m → K) :=
    { smul_lie := fun r x v ↦ by change (φ (r • x)) v = r • (φ x) v; simp [map_smul]
      lie_smul := fun r x v ↦ map_smul (φ x) r v }
  have htoEnd : ∀ x : L, LieModule.toEnd K L (Fin m → K) x = φ x := fun _ ↦ rfl
  have htf : LieModule.traceForm K L (Fin m → K) = 0 := by
    ext x y
    rw [LieModule.traceForm_apply_apply, htoEnd x, htoEnd y, LinearMap.zero_apply,
      LinearMap.zero_apply]
    change LinearMap.trace K (Fin m → K)
      (Matrix.toLin' (ρ x : Matrix (Fin m) (Fin m) K) ∘ₗ
        Matrix.toLin' (ρ y : Matrix (Fin m) (Fin m) K)) = 0
    rw [← Matrix.toLin'_mul, LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin m))]
    have hmat : LinearMap.toMatrix (Pi.basisFun K (Fin m)) (Pi.basisFun K (Fin m))
        (Matrix.toLin' ((ρ x : Matrix (Fin m) (Fin m) K) * (ρ y : Matrix (Fin m) (Fin m) K))) =
        (ρ x : Matrix (Fin m) (Fin m) K) * (ρ y : Matrix (Fin m) (Fin m) K) :=
      LinearMap.toMatrix'_toLin'
        ((ρ x : Matrix (Fin m) (Fin m) K) * (ρ y : Matrix (Fin m) (Fin m) K))
    rw [hmat]
    have hxy := hc.apply x y
    rw [zero_mul, slFormB_apply, slDualEquiv_symm_apply] at hxy
    exact hxy
  have hnilp : LieModule.IsNilpotent (LieAlgebra.derivedSeries K L 1) (Fin m → K) :=
    LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero htf
  have hperf : LieAlgebra.derivedSeries K L 1 = ⊤ :=
    TauCeti.derivedSeries_one_eq_top_of_isKilling K L
  have hnilp_top : ∀ x : L, IsNilpotent (φ x) := fun x ↦ by
    have hx : x ∈ LieAlgebra.derivedSeries K L 1 := hperf ▸ LieSubmodule.mem_top x
    exact (LieModule.isNilpotent_iff_forall' (R := K)).mp hnilp ⟨x, hx⟩
  have hnilp_L : LieRing.IsNilpotent L := by
    rw [LieAlgebra.isNilpotent_iff_forall (R := K)]
    intro x
    have hφ_inj : Function.Injective φ :=
      (@lieEquivMatrix' K _ (Fin m) _ _).symm.injective.comp (Subtype.val_injective.comp hinj)
    obtain ⟨n, hn⟩ := LieAlgebra.ad_nilpotent_of_nilpotent (R := K) (hnilp_top x)
    refine ⟨n, LinearMap.ext fun y ↦ hφ_inj ?_⟩
    rw [LinearMap.zero_apply, map_zero]
    have hpow : ∀ k : ℕ, φ (((LieAlgebra.ad K L x) ^ k) y) =
        ((LieAlgebra.ad K (Module.End K (Fin m → K)) (φ x)) ^ k) (φ y) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply, φ.map_lie, ih,
          pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
    rw [hpow n, hn, LinearMap.zero_apply]
  have hsolv : LieAlgebra.IsSolvable L := inferInstance
  have hrad_top : (⊤ : LieIdeal K L) ≤ LieAlgebra.radical K L :=
    (LieIdeal.solvable_iff_le_radical (R := K) (L := L) (⊤ : LieIdeal K L)).mp inferInstance
  have hrad_bot : LieAlgebra.radical K L = ⊥ := LieAlgebra.HasTrivialRadical.radical_eq_bot
  rw [hrad_bot] at hrad_top
  have htop_bot : (⊤ : LieIdeal K L) = ⊥ := le_antisymm hrad_top bot_le
  exact LieAlgebra.IsSimple.non_abelian K (L := L) ⟨fun x y ↦ by
    have hx : x ∈ (⊥ : LieIdeal K L) := htop_bot ▸ LieSubmodule.mem_top x
    have hx0 : x = 0 := hx
    rw [hx0, zero_lie]⟩

/-- Combined adjoint-factorization formula on `ρ y + z` (`y ∈ L`, `z ∈ orthoCompl hm ρ`):
`2m • (η ∘ (id_{sl_m} ⊗ B⁻¹) ∘ deltaResAmbient)(x)(ρ y + z) = ⁅ρ x, ρ y⁆`. -/
theorem ad_eq_smul_tensorDualEndEquiv_comp_deltaRes_add [FiniteDimensional K L]
    [LieAlgebra.IsKilling K L] (ρ : L →ₗ⁅K⁆ sl (Fin m) K) {c : K} (hc : c ≠ 0)
    (hform : ρ.HasFormRatio (killingForm K L) (slFormB K hm) c) (x y : L)
    {z : sl (Fin m) K} (hz : z ∈ orthoCompl hm ρ) :
    (2 * (m : K)) •
        tensorDualEndEquiv K (sl (Fin m) K)
          (((slDualEquiv K hm).symm.toLinearMap.lTensor (sl (Fin m) K))
            (deltaResAmbient hm ρ c x)) (ρ y + z) =
      ⁅ρ x, ρ y⁆ := by
  rw [map_add, smul_add, ad_eq_smul_tensorDualEndEquiv_comp_deltaRes hm ρ hc hform x y,
    tensorDualEndEquiv_deltaRes_eq_zero_of_mem_orthoCompl hm ρ c x hz, add_zero]

end RestrictedCobracket

end LieAlgebra.SpecialLinear

/-! ### Intended-Domain Non-Vacuity Witnesses (Types $A_2$ and $D_4$ over $\mathbb{C}$) -/

namespace LieAlgebra

/-- Concrete non-type-$A$ simple Lie algebra witness: the complex simple Lie algebra
$\mathfrak{so}_8(\mathbb{C})$ (`typeD (Fin 4) ℂ`) admits a co-split Lie algebra structure. -/
theorem exists_isCoSplitLieAlgebra_typeD_fin4_complex :
    ∃ (_ : LieCoalgebra ℂ (LieAlgebra.Orthogonal.typeD (Fin 4) ℂ)),
      IsCoSplitLieAlgebra ℂ (LieAlgebra.Orthogonal.typeD (Fin 4) ℂ) := by
  let _ : LieAlgebra.IsSimple ℂ (LieAlgebra.Orthogonal.typeD (Fin 4) ℂ) :=
    TauCeti.TypeDStd.isSimple_typeD (K := ℂ) 4 le_rfl
  exact exists_isCoSplitLieAlgebra_complex_of_isSimple (LieAlgebra.Orthogonal.typeD (Fin 4) ℂ)

/-- Concrete type-$A_2$ simple Lie algebra witness: $\mathfrak{sl}_3(\mathbb{C})$ is a co-split
Lie algebra under `slCobracket ℂ 3`. -/
theorem exists_isCoSplitLieAlgebra_sl3_complex :
    ∃ (_ : LieCoalgebra ℂ (LieAlgebra.SpecialLinear.sl (Fin 3) ℂ)),
      IsCoSplitLieAlgebra ℂ (LieAlgebra.SpecialLinear.sl (Fin 3) ℂ) :=
  ⟨SpecialLinear.slLieCoalgebra ℂ 3, SpecialLinear.slComplex_isCoSplitLieAlgebra 2⟩

end LieAlgebra

end Papers.«arxiv_1008_2505»

end
