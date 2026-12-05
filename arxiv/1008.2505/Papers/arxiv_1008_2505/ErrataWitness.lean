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

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_1008_2505.CoSplitting
public import TauCeti.Algebra.Lie.GeneralLinear.Finrank
public import TauCeti.Algebra.Lie.Sl2.Killing
public import TauCeti.Algebra.Lie.Sl2.Standard
public import TauCeti.Algebra.Lie.Weights.Central
public import TauCeti.LinearAlgebra.BilinearForm.Diagonalization

/-!
# Counterexamples to the Intermediate Step 3 Subspace Inclusion in Section 6

This module provides compiling, genuine-carrier counterexamples to an intermediate subspace
inclusion asserted in Step 3 (proof of Lemma 6.1, line 357 of
`main.tex`, `arXiv:1008.2505v1`):

For a simple complex Lie algebra $L$ (scoped on lines 313–314 of `main.tex` to types other than
type $A$) and a non-trivial $n$-dimensional irreducible representation
$\rho : L \hookrightarrow \mathfrak{sl}_n(\mathbb{C})$ with $(,)_B$-orthogonal decomposition
$\mathfrak{sl}_n(\mathbb{C}) = \rho(L) \oplus M$, the proof of Lemma 6.1 claims
$$(1 \otimes \delta) \circ \delta(\rho(L)) \subseteq
  \rho(L) \otimes \rho(L) \otimes \rho(L) + \rho(L) \otimes M \otimes M +
  M \otimes \rho(L) \otimes M + M \otimes M \otimes \rho(L),$$
i.e., that the $M \otimes M \otimes M$ component of $(1 \otimes \delta)(\delta(\rho(x)))$ vanishes
identically. Using the exact triple-pairing formula
$$((B^{-1}(a) \otimes B^{-1}(b) \otimes B^{-1}(c)) \circ (1 \otimes \delta) \circ \delta)(X)
  = \frac{1}{4n^2} \mathrm{tr}([a, X][c, b])$$
(`tripleTracePair_lTensor_glCobracket`), we prove:

1. **Universal adjoint counterexample for every complex simple Lie algebra with $\dim L \ge 4$**
   (`exists_not_lTensor_slCobracket_mem_step3Subspace_of_isSimple_adjoint`): in a
   Killing-orthonormal basis, the irreducible adjoint representation
   $\rho : L \hookrightarrow \mathfrak{sl}_n(\mathbb{C})$ ($n = \dim L \ge 4$) lands inside
   skew-symmetric matrices, so every symmetric traceless matrix lies in $M$. If the claimed
   four-summand inclusion held for all $x \in L$, Schur's lemma on the irreducible adjoint module
   would force $[M, M] \subseteq \rho(L)$, placing all $\binom{n}{2}$ skew-symmetric basis
   matrices inside $\rho(L)$ and contradicting $\dim L = n < \binom{n}{2}$ for $n \ge 4$.
2. **Concrete non-type-$A$ witness of type $D_4$**
   (`exists_not_lTensor_slCobracket_mem_step3Subspace_typeD_fin4`): instantiates the universal
   theorem on the $28$-dimensional complex simple Lie algebra
   `LieAlgebra.Orthogonal.typeD (Fin 4) ℂ` ($\mathfrak{so}_8(\mathbb{C})$, proved not isomorphic
   to any $\mathfrak{sl}_m(\mathbb{C})$ in `not_nonempty_lieEquiv_typeD_fin4_sl`), satisfying every
   standing and local assumption of Section 6, Steps 1–4 (including *"rather than of type $A$"*).
3. **Explicit low-dimensional matrix illustration**
   (`not_lTensor_slCobracket_mem_step3Subspace_sl2Sym3`): on the $4$-dimensional irreducible
   representation $\rho : \mathfrak{sl}_2(\mathbb{C}) \hookrightarrow \mathfrak{sl}_4(\mathbb{C})$
   acting on $\mathrm{Sym}^3(\mathbb{C}^2)$ (`TauCeti.Sl2Std ℂ 3`), pairing
   $(1 \otimes \delta)(\delta(\rho(H)))$ with explicit orthogonal-complement matrices
   $a = E_{0,2}$, $b = E_{2,0}$, $c = \mathrm{diag}(1, -1, -1, 1)$ yields $1/8 \ne 0$.

The statement of Lemma 6.1 itself holds unconditionally and is proved cleanly via Killing duality
in `Papers.«arxiv_1008_2505».CoSplitting` (`deltaResLieCoalgebra`).

## Main declarations

* `LieAlgebra.SpecialLinear.tripleTracePair_lTensor_glCobracket`,
  `LieAlgebra.SpecialLinear.step3ClaimedSubspace`,
  `LieAlgebra.SpecialLinear.tripleTracePair_eq_zero_of_mem_step3ClaimedSubspace`.
* `LieAlgebra.SpecialLinear.exists_not_lTensor_slCobracket_mem_step3Subspace_of_isSimple_adjoint`,
  `LieAlgebra.SpecialLinear.finrank_typeD_fin4_complex`,
  `LieAlgebra.SpecialLinear.not_nonempty_lieEquiv_typeD_fin4_sl`,
  `LieAlgebra.SpecialLinear.exists_not_lTensor_slCobracket_mem_step3Subspace_typeD_fin4`.
* `LieAlgebra.SpecialLinear.sl2Sym3Embed`, `LieAlgebra.SpecialLinear.sl2Sym3_isIrreducible`,
  `LieAlgebra.SpecialLinear.sl2Sym3_hasFormRatio`,
  `LieAlgebra.SpecialLinear.not_lTensor_slCobracket_mem_step3Subspace_sl2Sym3`.

## Source correspondence

In `main.tex` (`arXiv:1008.2505v1`):
* Section 6, Step 3, proof of Lemma 6.1 (line 357):
  `LieAlgebra.SpecialLinear.exists_not_lTensor_slCobracket_mem_step3Subspace_typeD_fin4`,
  `LieAlgebra.SpecialLinear.exists_not_lTensor_slCobracket_mem_step3Subspace_of_isSimple_adjoint`,
  and `LieAlgebra.SpecialLinear.not_lTensor_slCobracket_mem_step3Subspace_sl2Sym3`.
-/

public section

open scoped Matrix TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Papers.«arxiv_1008_2505»

open _root_.LieAlgebra _root_.LieAlgebra.SpecialLinear

namespace LieAlgebra.SpecialLinear

section TriplePairing

variable (K : Type*) [Field K] (m : ℕ)

/-- Triple trace pairing `((A, B, C), X) ↦ (tr(A ·) ⊗ tr(B ·) ⊗ tr(C ·)) ((1 ⊗ δ_gl)(δ_gl(X)))`
on `Matrix (Fin m) (Fin m) K`, proved equal to `((2m)⁻¹)^2 * tr((A X - X A) (C B - B C))`. -/
theorem tripleTracePair_lTensor_glCobracket (X A B C : Matrix (Fin m) (Fin m) K) :
    LinearMap.mul' K K (TensorProduct.map (TauCeti.traceBilinForm K (Fin m) A)
      (LinearMap.mul' K K ∘ₗ TensorProduct.map (TauCeti.traceBilinForm K (Fin m) B)
        (TauCeti.traceBilinForm K (Fin m) C))
      ((glCobracket K m).lTensor (Matrix (Fin m) (Fin m) K) (glCobracket K m X))) =
      ((2 * (m : K))⁻¹) * ((2 * (m : K))⁻¹) *
        ((A * X - X * A) * (C * B - B * C)).trace := by
  let M := Matrix (Fin m) (Fin m) K
  have hcomp :
      LinearMap.mul' K K ∘ₗ
        TensorProduct.map (TauCeti.traceBilinForm K (Fin m) A)
          (LinearMap.mul' K K ∘ₗ TensorProduct.map (TauCeti.traceBilinForm K (Fin m) B)
            (TauCeti.traceBilinForm K (Fin m) C)) ∘ₗ
        (glCobracket K m).lTensor M =
      LinearMap.mul' K K ∘ₗ
        TensorProduct.map (TauCeti.traceBilinForm K (Fin m) A)
          (((2 * (m : K))⁻¹) • TauCeti.traceBilinForm K (Fin m) (C * B - B * C)) := by
    refine TensorProduct.ext' fun x y ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, TensorProduct.map_tmul,
      LinearMap.mul'_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [trace_pair_glCobracket K m y B C, TauCeti.traceBilinForm_apply,
      TauCeti.traceBilinForm_apply]
  have h1 := congr($hcomp (glCobracket K m X))
  simp only [LinearMap.comp_apply] at h1
  rw [h1, TensorProduct.map_smul_right, LinearMap.smul_apply, map_smul, smul_eq_mul,
    trace_pair_glCobracket]
  have hcyc :
      (((C * B - B * C) * A - A * (C * B - B * C)) * X).trace =
        ((A * X - X * A) * (C * B - B * C)).trace := by
    set D := C * B - B * C
    simp only [Matrix.sub_mul, Matrix.trace_sub]
    rw [Matrix.mul_assoc D A X, Matrix.trace_mul_comm D (A * X),
      Matrix.trace_mul_comm (A * D) X, Matrix.mul_assoc X A D]
  rw [hcyc]
  ring

/-- The four-summand subspace
`ρ(L) ⊗ ρ(L) ⊗ ρ(L) + ρ(L) ⊗ M ⊗ M + M ⊗ ρ(L) ⊗ M + M ⊗ M ⊗ ρ(L)` of
`sl_m(K) ⊗ (sl_m(K) ⊗ sl_m(K))`, where `M = orthoCompl hm ρ`. -/
noncomputable def step3ClaimedSubspace {L : Type*} [LieRing L] [LieAlgebra K L]
    [CharZero K] {m : ℕ} (hm : m ≠ 0) (ρ : L →ₗ⁅K⁆ sl (Fin m) K) :
    Submodule K (sl (Fin m) K ⊗[K] (sl (Fin m) K ⊗[K] sl (Fin m) K)) :=
  let R := LinearMap.range ρ.toLinearMap
  let M := orthoCompl hm ρ
  let tensor3 (A B C : Submodule K (sl (Fin m) K)) :
      Submodule K (sl (Fin m) K ⊗[K] (sl (Fin m) K ⊗[K] sl (Fin m) K)) :=
    LinearMap.range (TensorProduct.map A.subtype (TensorProduct.map B.subtype C.subtype))
  tensor3 R R R ⊔ tensor3 R M M ⊔ tensor3 M R M ⊔ tensor3 M M R

/-- Any triple `(a, b, c) ∈ M × M × M` annihilates every element of `step3ClaimedSubspace` under
the triple trace pairing `tr(a ·) ⊗ tr(b ·) ⊗ tr(c ·)`. -/
theorem tripleTracePair_eq_zero_of_mem_step3ClaimedSubspace
    {L : Type*} [LieRing L] [LieAlgebra K L] [CharZero K] {m : ℕ} (hm : m ≠ 0)
    (ρ : L →ₗ⁅K⁆ sl (Fin m) K) {a b c : sl (Fin m) K}
    (ha : a ∈ orthoCompl hm ρ) (hb : b ∈ orthoCompl hm ρ) (hc : c ∈ orthoCompl hm ρ)
    {t : sl (Fin m) K ⊗[K] (sl (Fin m) K ⊗[K] sl (Fin m) K)}
    (ht : t ∈ step3ClaimedSubspace K hm ρ) :
    LinearMap.mul' K K (TensorProduct.map (slFormB K hm a)
      (LinearMap.mul' K K ∘ₗ TensorProduct.map (slFormB K hm b) (slFormB K hm c)) t) = 0 := by
  let P : sl (Fin m) K ⊗[K] (sl (Fin m) K ⊗[K] sl (Fin m) K) →ₗ[K] K :=
    LinearMap.mul' K K ∘ₗ TensorProduct.map (slFormB K hm a)
      (LinearMap.mul' K K ∘ₗ TensorProduct.map (slFormB K hm b) (slFormB K hm c))
  change P t = 0
  have hle : step3ClaimedSubspace K hm ρ ≤ LinearMap.ker P := by
    have hvanish : ∀ (A B C : Submodule K (sl (Fin m) K)),
        (∀ x ∈ A, slFormB K hm a x = 0) ∨
        (∀ y ∈ B, slFormB K hm b y = 0) ∨
        (∀ z ∈ C, slFormB K hm c z = 0) →
        LinearMap.range (TensorProduct.map A.subtype (TensorProduct.map B.subtype C.subtype)) ≤
          LinearMap.ker P := by
      intro A B C hdisj
      rw [LinearMap.range_le_ker_iff]
      refine TensorProduct.ext' fun x w ↦ ?_
      induction w using TensorProduct.inductionOn with
      | tmul y z =>
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, Submodule.coe_subtype, P,
          LinearMap.mul'_apply, LinearMap.zero_apply]
        rcases hdisj with hA | hB | hC
        · rw [hA x.1 x.2, zero_mul]
        · rw [hB y.1 y.2, zero_mul, mul_zero]
        · rw [hC z.1 z.2, mul_zero, mul_zero]
      | add w₁ w₂ h₁ h₂ =>
        rw [LinearMap.zero_apply] at h₁ h₂ ⊢
        rw [TensorProduct.tmul_add, map_add, h₁, h₂, add_zero]
    have hRa : ∀ x ∈ LinearMap.range ρ.toLinearMap, slFormB K hm a x = 0 := by
      rintro _ ⟨x, rfl⟩; exact (mem_orthoCompl_iff hm ρ a).mp ha x
    have hRb : ∀ y ∈ LinearMap.range ρ.toLinearMap, slFormB K hm b y = 0 := by
      rintro _ ⟨y, rfl⟩; exact (mem_orthoCompl_iff hm ρ b).mp hb y
    have hRc : ∀ z ∈ LinearMap.range ρ.toLinearMap, slFormB K hm c z = 0 := by
      rintro _ ⟨z, rfl⟩; exact (mem_orthoCompl_iff hm ρ c).mp hc z
    unfold step3ClaimedSubspace
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · exact hvanish _ _ _ (Or.inl hRa)
    · exact hvanish _ _ _ (Or.inl hRa)
    · exact hvanish _ _ _ (Or.inr (Or.inl hRb))
    · exact hvanish _ _ _ (Or.inr (Or.inr hRc))
  exact hle ht

/-- Triple trace pairing of `(1 ⊗ slCobracket) (slCobracket X)` agrees with the ambient
`glCobracket` triple pairing `((2m)⁻¹)^2 * tr([a, X][c, b])`. -/
theorem tripleTracePair_lTensor_slCobracket [CharZero K] {m : ℕ} (hm : m ≠ 0)
    (X a b c : sl (Fin m) K) :
    LinearMap.mul' K K (TensorProduct.map (slFormB K hm a)
      (LinearMap.mul' K K ∘ₗ TensorProduct.map (slFormB K hm b) (slFormB K hm c))
      ((slCobracket K m).lTensor (sl (Fin m) K) (slCobracket K m X))) =
      ((2 * (m : K))⁻¹) * ((2 * (m : K))⁻¹) *
        (((a : Matrix (Fin m) (Fin m) K) * X - X * a) *
          ((c : Matrix (Fin m) (Fin m) K) * b - b * c)).trace := by
  let ι := (sl (Fin m) K).incl.toLinearMap
  have hForm : ∀ u : sl (Fin m) K,
      slFormB K hm u = TauCeti.traceBilinForm K (Fin m) (u : Matrix (Fin m) (Fin m) K) ∘ₗ ι := by
    intro u
    ext y
    rw [slFormB_apply, slDualEquiv_symm_apply, LinearMap.comp_apply, LieHom.coe_toLinearMap,
      LieSubalgebra.coe_incl, TauCeti.traceBilinForm_apply]
  have hl :
      TensorProduct.map ι (TensorProduct.map ι ι)
          ((slCobracket K m).lTensor (sl (Fin m) K) (slCobracket K m X)) =
        (glCobracket K m).lTensor (Matrix (Fin m) (Fin m) K)
          (glCobracket K m (X : Matrix (Fin m) (Fin m) K)) := by
    rw [← map_incl_slCobracket K m X]
    have hcomp :
        TensorProduct.map ι (TensorProduct.map ι ι) ∘ₗ (slCobracket K m).lTensor (sl (Fin m) K) =
          (glCobracket K m).lTensor (Matrix (Fin m) (Fin m) K) ∘ₗ TensorProduct.map ι ι := by
      refine TensorProduct.ext' fun x y ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, TensorProduct.map_tmul]
      congr 1
      exact map_incl_slCobracket K m y
    exact congr($hcomp (slCobracket K m X))
  rw [← tripleTracePair_lTensor_glCobracket K m (X : Matrix (Fin m) (Fin m) K)
    (a : Matrix (Fin m) (Fin m) K) (b : Matrix (Fin m) (Fin m) K) (c : Matrix (Fin m) (Fin m) K),
    ← hl]
  have hcomp2 :
      LinearMap.mul' K K ∘ₗ
        TensorProduct.map (TauCeti.traceBilinForm K (Fin m) (a : Matrix (Fin m) (Fin m) K))
          (LinearMap.mul' K K ∘ₗ
            TensorProduct.map (TauCeti.traceBilinForm K (Fin m) (b : Matrix (Fin m) (Fin m) K))
              (TauCeti.traceBilinForm K (Fin m) (c : Matrix (Fin m) (Fin m) K))) ∘ₗ
        TensorProduct.map ι (TensorProduct.map ι ι) =
      LinearMap.mul' K K ∘ₗ
        TensorProduct.map (slFormB K hm a)
          (LinearMap.mul' K K ∘ₗ TensorProduct.map (slFormB K hm b) (slFormB K hm c)) := by
    refine TensorProduct.ext' fun x w ↦ ?_
    induction w using TensorProduct.inductionOn with
    | tmul y z =>
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply, hForm]
    | add w₁ w₂ h₁ h₂ =>
      simp only [TensorProduct.tmul_add, map_add, LinearMap.comp_apply] at h₁ h₂ ⊢
      rw [h₁, h₂]
  exact (congr($hcomp2 ((slCobracket K m).lTensor (sl (Fin m) K) (slCobracket K m X)))).symm

end TriplePairing

section Sl2Sym3Counterexample

/-- Explicit `4 × 4` matrix for the raising operator `E` on `TauCeti.Sl2Std ℂ 3`
(`(E v) i = (i + 1) * v (i + 1)`). -/
private def sym3E : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 2 then 2
    else if i = 2 ∧ j = 3 then 3
    else 0

/-- Explicit `4 × 4` matrix for the lowering operator `F` on `TauCeti.Sl2Std ℂ 3`
(`(F v) i = (4 - i) * v (i - 1)`). -/
private def sym3F : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    if i = 1 ∧ j = 0 then 3
    else if i = 2 ∧ j = 1 then 2
    else if i = 3 ∧ j = 2 then 1
    else 0

/-- Explicit `4 × 4` matrix for the Cartan operator `H` on `TauCeti.Sl2Std ℂ 3`. -/
private def sym3H : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![3, 1, -1, -3]

private lemma toMatrix_rep_slFinTwoBasis_zero :
    LinearMap.toMatrix (TauCeti.Sl2Std.basis ℂ 3) (TauCeti.Sl2Std.basis ℂ 3)
      (TauCeti.Sl2Std.rep ℂ 3 (TauCeti.slFinTwoBasis ℂ 0)) = sym3E := by
  ext i j
  rw [LinearMap.toMatrix_apply, TauCeti.Sl2Std.rep_apply_basis, TauCeti.Sl2Std.basis_repr_apply]
  fin_cases i <;> fin_cases j <;>
    simp [sym3E, TauCeti.Sl2Std.raise_apply, TauCeti.Sl2Std.basis_apply] <;> norm_num

private lemma toMatrix_rep_slFinTwoBasis_one :
    LinearMap.toMatrix (TauCeti.Sl2Std.basis ℂ 3) (TauCeti.Sl2Std.basis ℂ 3)
      (TauCeti.Sl2Std.rep ℂ 3 (TauCeti.slFinTwoBasis ℂ 1)) = sym3F := by
  ext i j
  rw [LinearMap.toMatrix_apply, TauCeti.Sl2Std.rep_apply_basis, TauCeti.Sl2Std.basis_repr_apply]
  fin_cases i <;> fin_cases j <;>
    simp [sym3F, TauCeti.Sl2Std.lower_apply, TauCeti.Sl2Std.basis_apply]
  norm_num

private lemma toMatrix_rep_slFinTwoBasis_two :
    LinearMap.toMatrix (TauCeti.Sl2Std.basis ℂ 3) (TauCeti.Sl2Std.basis ℂ 3)
      (TauCeti.Sl2Std.rep ℂ 3 (TauCeti.slFinTwoBasis ℂ 2)) = sym3H := by
  ext i j
  rw [LinearMap.toMatrix_apply, TauCeti.Sl2Std.rep_apply_basis, TauCeti.Sl2Std.basis_repr_apply]
  fin_cases i <;> fin_cases j <;>
    simp [sym3H, TauCeti.Sl2Std.diag_apply, TauCeti.Sl2Std.basis_apply]
  all_goals norm_num

private lemma trace_toMatrix_rep_sl2Sym3 (X : sl (Fin 2) ℂ) :
    (LinearMap.toMatrix (TauCeti.Sl2Std.basis ℂ 3) (TauCeti.Sl2Std.basis ℂ 3)
      (TauCeti.Sl2Std.rep ℂ 3 X)).trace = 0 := by
  rw [← (TauCeti.slFinTwoBasis ℂ).sum_repr X, map_sum, map_sum, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [map_smul, map_smul, Matrix.trace_smul]
  suffices h0 : (LinearMap.toMatrix (TauCeti.Sl2Std.basis ℂ 3) (TauCeti.Sl2Std.basis ℂ 3)
      (TauCeti.Sl2Std.rep ℂ 3 (TauCeti.slFinTwoBasis ℂ k))).trace = 0 by
    rw [h0, smul_zero]
  fin_cases k
  · change (LinearMap.toMatrix (TauCeti.Sl2Std.basis ℂ 3) (TauCeti.Sl2Std.basis ℂ 3)
        (TauCeti.Sl2Std.rep ℂ 3 (TauCeti.slFinTwoBasis ℂ 0))).trace = 0
    rw [toMatrix_rep_slFinTwoBasis_zero]
    simp [Matrix.trace, Fin.sum_univ_four, sym3E]
  · change (LinearMap.toMatrix (TauCeti.Sl2Std.basis ℂ 3) (TauCeti.Sl2Std.basis ℂ 3)
        (TauCeti.Sl2Std.rep ℂ 3 (TauCeti.slFinTwoBasis ℂ 1))).trace = 0
    rw [toMatrix_rep_slFinTwoBasis_one]
    simp [Matrix.trace, Fin.sum_univ_four, sym3F]
  · change (LinearMap.toMatrix (TauCeti.Sl2Std.basis ℂ 3) (TauCeti.Sl2Std.basis ℂ 3)
        (TauCeti.Sl2Std.rep ℂ 3 (TauCeti.slFinTwoBasis ℂ 2))).trace = 0
    rw [toMatrix_rep_slFinTwoBasis_two]
    simp [Matrix.trace, Fin.sum_univ_four, sym3H]

/-- The $4$-dimensional irreducible representation $\rho : \mathfrak{sl}_2(\mathbb{C})
\hookrightarrow \mathfrak{sl}_4(\mathbb{C})$ on $\mathrm{Sym}^3(\mathbb{C}^2)$
(`TauCeti.Sl2Std ℂ 3`), in the standard coordinate basis. -/
noncomputable def sl2Sym3Embed : sl (Fin 2) ℂ →ₗ⁅ℂ⁆ sl (Fin 4) ℂ where
  toFun X :=
    ⟨LinearMap.toMatrix (TauCeti.Sl2Std.basis ℂ 3) (TauCeti.Sl2Std.basis ℂ 3)
        (TauCeti.Sl2Std.rep ℂ 3 X),
      mem_sl_iff.mpr (trace_toMatrix_rep_sl2Sym3 X)⟩
  map_add' X Y := Subtype.ext (by simp)
  map_smul' c X := Subtype.ext (by simp)
  map_lie' {X Y} := Subtype.ext (by
    change LinearMap.toMatrix (TauCeti.Sl2Std.basis ℂ 3) (TauCeti.Sl2Std.basis ℂ 3)
        (TauCeti.Sl2Std.rep ℂ 3 ⁅X, Y⁆) =
      LinearMap.toMatrix (TauCeti.Sl2Std.basis ℂ 3) (TauCeti.Sl2Std.basis ℂ 3)
          (TauCeti.Sl2Std.rep ℂ 3 X) *
        LinearMap.toMatrix (TauCeti.Sl2Std.basis ℂ 3) (TauCeti.Sl2Std.basis ℂ 3)
          (TauCeti.Sl2Std.rep ℂ 3 Y) -
      LinearMap.toMatrix (TauCeti.Sl2Std.basis ℂ 3) (TauCeti.Sl2Std.basis ℂ 3)
          (TauCeti.Sl2Std.rep ℂ 3 Y) *
        LinearMap.toMatrix (TauCeti.Sl2Std.basis ℂ 3) (TauCeti.Sl2Std.basis ℂ 3)
          (TauCeti.Sl2Std.rep ℂ 3 X)
    rw [LieHom.map_lie]
    change LinearMap.toMatrix _ _ (TauCeti.Sl2Std.rep ℂ 3 X * TauCeti.Sl2Std.rep ℂ 3 Y -
      TauCeti.Sl2Std.rep ℂ 3 Y * TauCeti.Sl2Std.rep ℂ 3 X) = _
    rw [map_sub, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul])

private lemma val_sl2Sym3Embed_basis_zero :
    (sl2Sym3Embed (TauCeti.slFinTwoBasis ℂ 0) : Matrix (Fin 4) (Fin 4) ℂ) = sym3E :=
  toMatrix_rep_slFinTwoBasis_zero

private lemma val_sl2Sym3Embed_basis_one :
    (sl2Sym3Embed (TauCeti.slFinTwoBasis ℂ 1) : Matrix (Fin 4) (Fin 4) ℂ) = sym3F :=
  toMatrix_rep_slFinTwoBasis_one

private lemma val_sl2Sym3Embed_basis_two :
    (sl2Sym3Embed (TauCeti.slFinTwoBasis ℂ 2) : Matrix (Fin 4) (Fin 4) ℂ) = sym3H :=
  toMatrix_rep_slFinTwoBasis_two

/-- The underlying `sl (Fin 2) ℂ`-module `TauCeti.Sl2Std ℂ 3` is irreducible of dimension `4`. -/
theorem sl2Sym3_isIrreducible :
    LieModule.IsIrreducible ℂ (sl (Fin 2) ℂ) (TauCeti.Sl2Std ℂ 3) :=
  inferInstance

/-- `sl2Sym3Embed` pulls `slFormB ℂ (by decide)` back to `(5 / 2) • killingForm ℂ (sl (Fin 2) ℂ)`,
so the trace form is nondegenerate on `ρ(sl₂(ℂ))` and `ρ` is injective. -/
theorem sl2Sym3_hasFormRatio :
    sl2Sym3Embed.HasFormRatio (killingForm ℂ (sl (Fin 2) ℂ))
      (slFormB ℂ (by decide : (4 : ℕ) ≠ 0)) (5 / 2 : ℂ) := by
  rw [LieHom.hasFormRatio_iff_comp_eq_smul]
  let b := TauCeti.slFinTwoBasis ℂ
  apply b.ext
  intro i
  apply b.ext
  intro j
  rw [LinearMap.BilinForm.comp_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    slFormB_apply, slDualEquiv_symm_apply]
  have hki := TauCeti.killingForm_slFinTwoBasis (R := ℂ) i j
  change (((sl2Sym3Embed (b i) : sl (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) *
      (sl2Sym3Embed (b j) : sl (Fin 4) ℂ)).trace =
    (5 / 2 : ℂ) * killingForm ℂ (sl (Fin 2) ℂ) (b i) (b j)
  rw [hki]
  have hval : ∀ k : Fin 3,
      (sl2Sym3Embed (b k) : Matrix (Fin 4) (Fin 4) ℂ) =
        match k with | 0 => sym3E | 1 => sym3F | 2 => sym3H := fun k ↦ by
    fin_cases k
    · exact val_sl2Sym3Embed_basis_zero
    · exact val_sl2Sym3Embed_basis_one
    · exact val_sl2Sym3Embed_basis_two
  rw [hval i, hval j]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, sym3E, sym3F, sym3H]
  all_goals norm_num

/-- `sl2Sym3Embed : sl (Fin 2) ℂ →ₗ⁅ℂ⁆ sl (Fin 4) ℂ` is injective. -/
theorem sl2Sym3Embed_injective : Function.Injective sl2Sym3Embed :=
  sl2Sym3_hasFormRatio.injective_of_separatingLeft (by norm_num)
    (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ (sl (Fin 2) ℂ)).1

/-- Explicit witnesses `a = E_{0,2}`, `b = E_{2,0}`, `c = diag(1, -1, -1, 1)` in `sl (Fin 4) ℂ`. -/
private noncomputable def witA : sl (Fin 4) ℂ := slSingle ℂ 4 (by decide : (0 : Fin 4) ≠ 2)
private noncomputable def witB : sl (Fin 4) ℂ := slSingle ℂ 4 (by decide : (2 : Fin 4) ≠ 0)
private noncomputable def witC : sl (Fin 4) ℂ :=
  ⟨Matrix.diagonal ![1, -1, -1, 1], by
    rw [mem_sl_iff]; simp [Matrix.trace, Fin.sum_univ_four]⟩

private lemma witA_mem_orthoCompl :
    witA ∈ orthoCompl (by decide : (4 : ℕ) ≠ 0) sl2Sym3Embed := by
  rw [mem_orthoCompl_iff]
  intro X
  rw [← (TauCeti.slFinTwoBasis ℂ).sum_repr X, map_sum, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul]
  suffices h0 : slFormB ℂ (by decide : (4 : ℕ) ≠ 0) witA
      (sl2Sym3Embed (TauCeti.slFinTwoBasis ℂ k)) = 0 by
    rw [h0, mul_zero]
  rw [slFormB_apply, slDualEquiv_symm_apply]
  fin_cases k
  · change ((witA : Matrix (Fin 4) (Fin 4) ℂ) *
        (sl2Sym3Embed (TauCeti.slFinTwoBasis ℂ 0) : Matrix (Fin 4) (Fin 4) ℂ)).trace = 0
    rw [witA, val_slSingle, val_sl2Sym3Embed_basis_zero]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, sym3E]
  · change ((witA : Matrix (Fin 4) (Fin 4) ℂ) *
        (sl2Sym3Embed (TauCeti.slFinTwoBasis ℂ 1) : Matrix (Fin 4) (Fin 4) ℂ)).trace = 0
    rw [witA, val_slSingle, val_sl2Sym3Embed_basis_one]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, sym3F]
  · change ((witA : Matrix (Fin 4) (Fin 4) ℂ) *
        (sl2Sym3Embed (TauCeti.slFinTwoBasis ℂ 2) : Matrix (Fin 4) (Fin 4) ℂ)).trace = 0
    rw [witA, val_slSingle, val_sl2Sym3Embed_basis_two]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, sym3H]

private lemma witB_mem_orthoCompl :
    witB ∈ orthoCompl (by decide : (4 : ℕ) ≠ 0) sl2Sym3Embed := by
  rw [mem_orthoCompl_iff]
  intro X
  rw [← (TauCeti.slFinTwoBasis ℂ).sum_repr X, map_sum, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul]
  suffices h0 : slFormB ℂ (by decide : (4 : ℕ) ≠ 0) witB
      (sl2Sym3Embed (TauCeti.slFinTwoBasis ℂ k)) = 0 by
    rw [h0, mul_zero]
  rw [slFormB_apply, slDualEquiv_symm_apply]
  fin_cases k
  · change ((witB : Matrix (Fin 4) (Fin 4) ℂ) *
        (sl2Sym3Embed (TauCeti.slFinTwoBasis ℂ 0) : Matrix (Fin 4) (Fin 4) ℂ)).trace = 0
    rw [witB, val_slSingle, val_sl2Sym3Embed_basis_zero]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, sym3E]
  · change ((witB : Matrix (Fin 4) (Fin 4) ℂ) *
        (sl2Sym3Embed (TauCeti.slFinTwoBasis ℂ 1) : Matrix (Fin 4) (Fin 4) ℂ)).trace = 0
    rw [witB, val_slSingle, val_sl2Sym3Embed_basis_one]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, sym3F]
  · change ((witB : Matrix (Fin 4) (Fin 4) ℂ) *
        (sl2Sym3Embed (TauCeti.slFinTwoBasis ℂ 2) : Matrix (Fin 4) (Fin 4) ℂ)).trace = 0
    rw [witB, val_slSingle, val_sl2Sym3Embed_basis_two]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, sym3H]

private lemma witC_mem_orthoCompl :
    witC ∈ orthoCompl (by decide : (4 : ℕ) ≠ 0) sl2Sym3Embed := by
  rw [mem_orthoCompl_iff]
  intro X
  rw [← (TauCeti.slFinTwoBasis ℂ).sum_repr X, map_sum, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul]
  suffices h0 : slFormB ℂ (by decide : (4 : ℕ) ≠ 0) witC
      (sl2Sym3Embed (TauCeti.slFinTwoBasis ℂ k)) = 0 by
    rw [h0, mul_zero]
  rw [slFormB_apply, slDualEquiv_symm_apply]
  fin_cases k
  · change ((witC : Matrix (Fin 4) (Fin 4) ℂ) *
        (sl2Sym3Embed (TauCeti.slFinTwoBasis ℂ 0) : Matrix (Fin 4) (Fin 4) ℂ)).trace = 0
    rw [val_sl2Sym3Embed_basis_zero]
    simp [witC, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, sym3E]
  · change ((witC : Matrix (Fin 4) (Fin 4) ℂ) *
        (sl2Sym3Embed (TauCeti.slFinTwoBasis ℂ 1) : Matrix (Fin 4) (Fin 4) ℂ)).trace = 0
    rw [val_sl2Sym3Embed_basis_one]
    simp [witC, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, sym3F]
  · change ((witC : Matrix (Fin 4) (Fin 4) ℂ) *
        (sl2Sym3Embed (TauCeti.slFinTwoBasis ℂ 2) : Matrix (Fin 4) (Fin 4) ℂ)).trace = 0
    rw [val_sl2Sym3Embed_basis_two]
    simp [witC, Matrix.trace, Fin.sum_univ_four, sym3H]

/-- For the $4$-dimensional irreducible representation
`sl2Sym3Embed : sl (Fin 2) ℂ →ₗ⁅ℂ⁆ sl (Fin 4) ℂ`, the image of `ρ(H)` under `(1 ⊗ δ) ∘ δ` does
not lie in `step3ClaimedSubspace ℂ _ sl2Sym3Embed`, because its triple trace pairing with
`(witA, witB, witC) ∈ M × M × M` equals `1 / 8 ≠ 0`. -/
theorem not_lTensor_slCobracket_mem_step3Subspace_sl2Sym3 :
    (slCobracket ℂ 4).lTensor (sl (Fin 4) ℂ)
        (slCobracket ℂ 4 (sl2Sym3Embed (TauCeti.slFinTwoBasis ℂ 2))) ∉
      step3ClaimedSubspace ℂ (by decide : (4 : ℕ) ≠ 0) sl2Sym3Embed := by
  intro hmem
  have hzero := tripleTracePair_eq_zero_of_mem_step3ClaimedSubspace ℂ (by decide : (4 : ℕ) ≠ 0)
    sl2Sym3Embed witA_mem_orthoCompl witB_mem_orthoCompl witC_mem_orthoCompl hmem
  rw [tripleTracePair_lTensor_slCobracket ℂ (by decide : (4 : ℕ) ≠ 0)] at hzero
  have hval :
      (((witA : Matrix (Fin 4) (Fin 4) ℂ) *
            (sl2Sym3Embed (TauCeti.slFinTwoBasis ℂ 2) : Matrix (Fin 4) (Fin 4) ℂ) -
          (sl2Sym3Embed (TauCeti.slFinTwoBasis ℂ 2) : Matrix (Fin 4) (Fin 4) ℂ) * witA) *
        ((witC : Matrix (Fin 4) (Fin 4) ℂ) * witB - witB * witC)).trace = 8 := by
    rw [val_sl2Sym3Embed_basis_two, witA, val_slSingle, witB, val_slSingle]
    simp [witC, sym3H, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four]
    norm_num
  rw [hval] at hzero
  norm_num at hzero

end Sl2Sym3Counterexample

section AdjointCounterexample

private lemma transpose_toMatrix_ad_eq_neg {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ L)
    (hb : LinearMap.BilinForm.toMatrix b (killingForm ℂ L) = 1) (x : L) :
    (LinearMap.toMatrix b b (LieAlgebra.ad ℂ L x))ᵀ =
      -(LinearMap.toMatrix b b (LieAlgebra.ad ℂ L x)) := by
  ext i j
  have hdot : ∀ u v : Fin n, killingForm ℂ L (b u) (b v) = (1 : Matrix (Fin n) (Fin n) ℂ) u v :=
    fun u v ↦ by
      simpa [LinearMap.BilinForm.toMatrix_apply] using congrFun (congrFun hb u) v
  have hcomp : ∀ u v : Fin n,
      killingForm ℂ L ⁅x, b u⁆ (b v) =
        LinearMap.toMatrix b b (LieAlgebra.ad ℂ L x) v u := by
    intro u v
    rw [← b.sum_repr ⁅x, b u⁆, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hdot, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [LinearMap.toMatrix_apply]
    rfl
  have hij := LieModule.traceForm_apply_lie_apply' ℂ L L x (b j) (b i)
  have hsymm : killingForm ℂ L (b j) ⁅x, b i⁆ = killingForm ℂ L ⁅x, b i⁆ (b j) :=
    LieModule.traceForm_comm ℂ L L (b j) ⁅x, b i⁆
  have h1 : LinearMap.toMatrix b b (LieAlgebra.ad ℂ L x) i j +
      LinearMap.toMatrix b b (LieAlgebra.ad ℂ L x) j i = 0 := by
    rw [← hcomp j i, ← hcomp i j, ← hsymm]
    exact add_eq_zero_iff_eq_neg.mpr hij
  simp only [Matrix.transpose_apply, Matrix.neg_apply]
  exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h1)

/-- Matrix of `ad x` in a basis `b : Module.Basis (Fin n) ℂ L` whose Killing Gram matrix is `1`.
Each such matrix is skew-symmetric and traceless. -/
private noncomputable def adjointMatrixEmbed {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ L)
    (hb : LinearMap.BilinForm.toMatrix b (killingForm ℂ L) = 1) :
    L →ₗ⁅ℂ⁆ sl (Fin n) ℂ where
  toFun x :=
    ⟨LinearMap.toMatrix b b (LieAlgebra.ad ℂ L x), by
      rw [mem_sl_iff]
      have hskew := transpose_toMatrix_ad_eq_neg b hb x
      have htr : (LinearMap.toMatrix b b (LieAlgebra.ad ℂ L x)).trace =
          -(LinearMap.toMatrix b b (LieAlgebra.ad ℂ L x)).trace := by
        conv_lhs => rw [← Matrix.trace_transpose, hskew, Matrix.trace_neg]
      have h2 : (2 : ℂ) * (LinearMap.toMatrix b b (LieAlgebra.ad ℂ L x)).trace = 0 := by
        linear_combination htr
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' c x := Subtype.ext (by simp)
  map_lie' {x y} := Subtype.ext (by
    change LinearMap.toMatrix b b (LieAlgebra.ad ℂ L ⁅x, y⁆) =
      LinearMap.toMatrix b b (LieAlgebra.ad ℂ L x) *
          LinearMap.toMatrix b b (LieAlgebra.ad ℂ L y) -
        LinearMap.toMatrix b b (LieAlgebra.ad ℂ L y) *
          LinearMap.toMatrix b b (LieAlgebra.ad ℂ L x)
    rw [LieHom.map_lie]
    change LinearMap.toMatrix b b (LieAlgebra.ad ℂ L x * LieAlgebra.ad ℂ L y -
      LieAlgebra.ad ℂ L y * LieAlgebra.ad ℂ L x) = _
    rw [map_sub, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul])

private lemma transpose_adjointMatrixEmbed {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ L)
    (hb : LinearMap.BilinForm.toMatrix b (killingForm ℂ L) = 1) (x : L) :
    ((adjointMatrixEmbed b hb x : sl (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᵀ =
      -((adjointMatrixEmbed b hb x : sl (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) :=
  transpose_toMatrix_ad_eq_neg b hb x

private lemma adjointMatrixEmbed_hasFormRatio {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {n : ℕ} (hn : n ≠ 0) (b : Module.Basis (Fin n) ℂ L)
    (hb : LinearMap.BilinForm.toMatrix b (killingForm ℂ L) = 1) :
    (adjointMatrixEmbed b hb).HasFormRatio (killingForm ℂ L) (slFormB ℂ hn) 1 := by
  rw [LieHom.hasFormRatio_iff_comp_eq_smul, one_smul]
  ext x y
  rw [LinearMap.BilinForm.comp_apply, slFormB_apply, slDualEquiv_symm_apply]
  change (LinearMap.toMatrix b b (LieAlgebra.ad ℂ L x) *
      LinearMap.toMatrix b b (LieAlgebra.ad ℂ L y)).trace = killingForm ℂ L x y
  rw [← LinearMap.toMatrix_mul, ← LinearMap.trace_eq_matrix_trace ℂ b]
  rfl

private lemma mem_orthoCompl_adjointMatrixEmbed_of_isSymm {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {n : ℕ} (hn : n ≠ 0) (b : Module.Basis (Fin n) ℂ L)
    (hb : LinearMap.BilinForm.toMatrix b (killingForm ℂ L) = 1)
    {s : sl (Fin n) ℂ} (hs : (s : Matrix (Fin n) (Fin n) ℂ)ᵀ = (s : Matrix (Fin n) (Fin n) ℂ)) :
    s ∈ orthoCompl hn (adjointMatrixEmbed b hb) := by
  rw [mem_orthoCompl_iff]
  intro x
  rw [slFormB_apply, slDualEquiv_symm_apply]
  let A : Matrix (Fin n) (Fin n) ℂ :=
    ((adjointMatrixEmbed b hb x : sl (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
  let S : Matrix (Fin n) (Fin n) ℂ := (s : Matrix (Fin n) (Fin n) ℂ)
  change (S * A).trace = 0
  have hA : Aᵀ = -A := transpose_adjointMatrixEmbed b hb x
  have htr : (S * A).trace = -(S * A).trace := by
    calc (S * A).trace = (S * A)ᵀ.trace := (Matrix.trace_transpose _).symm
      _ = (Aᵀ * Sᵀ).trace := by rw [Matrix.transpose_mul]
      _ = ((-A) * S).trace := by rw [hA, hs]
      _ = -(A * S).trace := by rw [Matrix.neg_mul, Matrix.trace_neg]
      _ = -(S * A).trace := by rw [Matrix.trace_mul_comm]
  have h2 : (2 : ℂ) * (S * A).trace = 0 := by linear_combination htr
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma slFormB_eq_zero_of_forall_mem_orthoCompl {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L] {n : ℕ} (hn : n ≠ 0)
    (ρ : L →ₗ⁅ℂ⁆ sl (Fin n) ℂ) {c : ℂ} (hc : c ≠ 0)
    (hform : ρ.HasFormRatio (killingForm ℂ L) (slFormB ℂ hn) c)
    {m : sl (Fin n) ℂ} (hm : m ∈ orthoCompl hn ρ)
    (h0 : ∀ a ∈ orthoCompl hn ρ, slFormB ℂ hn a m = 0) : m = 0 := by
  have hcompl := isCompl_range_orthoCompl hn ρ hc hform
  have hall : ∀ y : sl (Fin n) ℂ, slFormB ℂ hn y m = 0 := by
    intro y
    have hy : y ∈ LinearMap.range ρ.toLinearMap ⊔ orthoCompl hn ρ := by
      rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hy with ⟨r, hr, a, ha, rfl⟩
    rw [map_add, LinearMap.add_apply, h0 a ha, add_zero]
    rcases hr with ⟨x, rfl⟩
    change slFormB ℂ hn (ρ x) m = 0
    rw [slFormB_comm hn (ρ x) m]
    exact (mem_orthoCompl_iff hn ρ m).mp hm x
  have hsymm : (slDualEquiv ℂ hn).symm m = 0 := by
    ext y
    rw [← slFormB_apply ℂ hn m y, slFormB_comm hn m y]
    exact hall y
  exact (slDualEquiv ℂ hn).symm.injective (by rw [hsymm, map_zero])

private lemma card_strictUpperFin (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) / 2 := by
  let ι := {p : Fin n × Fin n // p.1 < p.2}
  have hcompl_card : Fintype.card {p : Fin n × Fin n // p.1 ≠ p.2} = n * (n - 1) := by
    have hdiag : Fintype.card {p : Fin n × Fin n // p.1 = p.2} = n :=
      Fintype.card_congr
        { toFun := fun p ↦ p.1.1
          invFun := fun i ↦ ⟨(i, i), rfl⟩
          left_inv := fun ⟨⟨i, j⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl h)
          right_inv := fun _ ↦ rfl } |>.trans (Fintype.card_fin n)
    have hsum := Fintype.card_subtype_compl (fun p : Fin n × Fin n ↦ p.1 = p.2)
    simp only [Fintype.card_prod, Fintype.card_fin, hdiag] at hsum
    have hmul : n * n - n = n * (n - 1) := by
      cases n with
      | zero => rfl
      | succ k =>
        change (k + 1) * (k + 1) - (k + 1) = (k + 1) * k
        have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
        omega
    exact hsum.trans hmul
  have hdouble : 2 * Fintype.card ι = Fintype.card {p : Fin n × Fin n // p.1 ≠ p.2} := by
    have hbool : Fintype.card (Bool × ι) = 2 * Fintype.card ι := by
      rw [Fintype.card_prod, Fintype.card_bool]
    rw [← hbool]
    exact Fintype.card_congr
      { toFun := fun ⟨b, p⟩ ↦ if b then ⟨p.1, ne_of_lt p.2⟩ else ⟨(p.1.2, p.1.1), ne_of_gt p.2⟩
        invFun := fun p ↦ if h : p.1.1 < p.1.2 then (true, ⟨p.1, h⟩)
          else (false, ⟨(p.1.2, p.1.1), lt_of_le_of_ne (not_lt.mp h) p.2.symm⟩)
        left_inv := fun ⟨b, p⟩ ↦ by cases b <;> simp [p.2, not_lt.mpr (le_of_lt p.2)]
        right_inv := fun p ↦ by by_cases h : p.1.1 < p.1.2 <;> simp [h] }
  change Fintype.card ι = n * (n - 1) / 2
  omega

/-- For any finite-dimensional complex simple Lie algebra `L` with `4 ≤ finrank ℂ L`, its
irreducible adjoint representation in a Killing-orthonormal basis gives an injective Lie
homomorphism `ρ : L →ₗ⁅ℂ⁆ sl (Fin (finrank ℂ L)) ℂ` with `HasFormRatio _ _ 1` for which there
exists `x : L` whose image `(1 ⊗ δ)(δ(ρ x))` does **not** lie in `step3ClaimedSubspace`. -/
theorem exists_not_lTensor_slCobracket_mem_step3Subspace_of_isSimple_adjoint
    (L : Type*) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [LieAlgebra.IsSimple ℂ L] (hdim : 4 ≤ Module.finrank ℂ L) :
    let n := Module.finrank ℂ L
    let hn : n ≠ 0 := by omega
    ∃ (ρ : L →ₗ⁅ℂ⁆ sl (Fin n) ℂ) (x : L),
      Function.Injective ρ ∧
      ρ.HasFormRatio (killingForm ℂ L) (slFormB ℂ hn) 1 ∧
      LieModule.IsIrreducible ℂ L L ∧
      (slCobracket ℂ n).lTensor (sl (Fin n) ℂ) (slCobracket ℂ n (ρ x)) ∉
        step3ClaimedSubspace ℂ hn ρ := by
  intro n hn
  let _ : LieAlgebra.IsKilling ℂ L := inferInstance
  have hsq : ∀ a : ℂ, IsSquare a := IsAlgClosed.isSquare
  have hsymmK : (killingForm ℂ L).IsSymm := ⟨LieModule.traceForm_comm ℂ L L⟩
  have hnotalt : (killingForm ℂ L).IsAlt → killingForm ℂ L = 0 := by
    intro halt
    ext u v
    have h1 := LieModule.traceForm_comm ℂ L L u v
    have h2 : -killingForm ℂ L u v = killingForm ℂ L v u := halt.neg_eq u v
    have h3 : (2 : ℂ) * killingForm ℂ L u v = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
  obtain ⟨b, hb⟩ :=
    hsymmK.exists_basis_toMatrix_eq_one hsq
      (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ L) hnotalt
  let ρ := adjointMatrixEmbed b hb
  have hform : ρ.HasFormRatio (killingForm ℂ L) (slFormB ℂ hn) 1 :=
    adjointMatrixEmbed_hasFormRatio hn b hb
  have hinj : Function.Injective ρ :=
    hform.injective_of_separatingLeft one_ne_zero
      (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ L).1
  refine ⟨ρ, ?_⟩
  by_contra hall
  push Not at hall
  have hmem : ∀ x : L, (slCobracket ℂ n).lTensor (sl (Fin n) ℂ) (slCobracket ℂ n (ρ x)) ∈
      step3ClaimedSubspace ℂ hn ρ := fun x ↦ hall x hinj hform inferInstance
  have hcompl := isCompl_range_orthoCompl hn ρ one_ne_zero hform
  -- Every bracket `[c, b]` of elements `b, c ∈ M` must lie in `range ρ`.
  have hMM : ∀ b₁ c₁ : sl (Fin n) ℂ, b₁ ∈ orthoCompl hn ρ → c₁ ∈ orthoCompl hn ρ →
      ⁅c₁, b₁⁆ ∈ LinearMap.range ρ.toLinearMap := by
    intro b₁ c₁ hb₁ hc₁
    have hsup : ⁅c₁, b₁⁆ ∈ LinearMap.range ρ.toLinearMap ⊔ orthoCompl hn ρ := by
      rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hsup with ⟨r, hr, m, hm, hrm⟩
    have hcomm : ∀ x : L, ⁅ρ x, m⁆ = 0 := by
      intro x
      refine slFormB_eq_zero_of_forall_mem_orthoCompl hn ρ one_ne_zero hform
        (orthoCompl_lie_mem hn ρ hm x) fun a ha ↦ ?_
      have hzero := tripleTracePair_eq_zero_of_mem_step3ClaimedSubspace ℂ hn ρ ha hb₁ hc₁ (hmem x)
      rw [tripleTracePair_lTensor_slCobracket ℂ hn] at hzero
      have h2n : ((2 * (n : ℂ))⁻¹) * ((2 * (n : ℂ))⁻¹) ≠ 0 := by
        have hnz : (2 * (n : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hn)
        exact mul_ne_zero (inv_ne_zero hnz) (inv_ne_zero hnz)
      have htr0 : (((a : Matrix (Fin n) (Fin n) ℂ) * ρ x - ρ x * a) *
          ((c₁ : Matrix (Fin n) (Fin n) ℂ) * b₁ - b₁ * c₁)).trace = 0 :=
        (mul_eq_zero.mp hzero).resolve_left h2n
      have hpair0 : slFormB ℂ hn ⁅a, ρ x⁆ ⁅c₁, b₁⁆ = 0 := by
        rw [slFormB_apply, slDualEquiv_symm_apply]
        exact htr0
      have hpair_r : slFormB ℂ hn ⁅a, ρ x⁆ r = 0 := by
        rcases hr with ⟨y, rfl⟩
        have ha_mem : ⁅a, ρ x⁆ ∈ orthoCompl hn ρ := by
          rw [← lie_skew a (ρ x)]
          exact Submodule.neg_mem _ (orthoCompl_lie_mem hn ρ ha x)
        exact (mem_orthoCompl_iff hn ρ _).mp ha_mem (y)
      have hpair_m : slFormB ℂ hn ⁅a, ρ x⁆ m = 0 := by
        have := hpair0
        rw [← hrm, map_add, hpair_r, zero_add] at this
        exact this
      have hinv := traceBilinForm_lieInvariant (Fin n) ℂ (ρ x) a m
      have hinvB : slFormB ℂ hn ⁅ρ x, a⁆ m = -slFormB ℂ hn a ⁅ρ x, m⁆ := by
        rw [slFormB_eq_traceBilinForm ℂ hn, hinv]
      rw [← lie_skew a (ρ x), map_neg, LinearMap.neg_apply, neg_eq_zero] at hpair_m
      rw [← neg_eq_zero, ← hinvB]
      exact hpair_m
    -- By Schur's lemma on the irreducible adjoint module `L`, `m` acts as a scalar on `L`.
    let f : L →ₗ[ℂ] L := (LinearMap.toMatrix b b).symm (m : Matrix (Fin n) (Fin n) ℂ)
    let fHom : L →ₗ⁅ℂ,L⁆ L :=
      { toLinearMap := f
        map_lie' := fun {x y} ↦ by
          have hxm : (ρ x : Matrix (Fin n) (Fin n) ℂ) * (m : Matrix (Fin n) (Fin n) ℂ) -
              (m : Matrix (Fin n) (Fin n) ℂ) * (ρ x : Matrix (Fin n) (Fin n) ℂ) = 0 :=
            congrArg Subtype.val (hcomm x)
          have hmul : (ρ x : Matrix (Fin n) (Fin n) ℂ) * (m : Matrix (Fin n) (Fin n) ℂ) =
              (m : Matrix (Fin n) (Fin n) ℂ) * (ρ x : Matrix (Fin n) (Fin n) ℂ) :=
            sub_eq_zero.mp hxm
          have hlin : (LieAlgebra.ad ℂ L x) * f = f * (LieAlgebra.ad ℂ L x) := by
            apply (LinearMap.toMatrix b b).injective
            rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul]
            simpa [f, ρ, adjointMatrixEmbed] using hmul
          have hy := congrArg (fun g : Module.End ℂ L ↦ g y) hlin
          exact hy.symm }
    obtain ⟨lam, hlam⟩ := TauCeti.exists_forall_apply_eq_smul ℂ L L fHom
    have hfeq : f = lam • LinearMap.id := LinearMap.ext fun y ↦ hlam y
    have hm_mat : (m : Matrix (Fin n) (Fin n) ℂ) = lam • 1 := by
      have h1 : LinearMap.toMatrix b b f = (m : Matrix (Fin n) (Fin n) ℂ) := by
        simp [f]
      rw [← h1, hfeq, map_smul, LinearMap.toMatrix_id]
    have htr : (m : Matrix (Fin n) (Fin n) ℂ).trace = 0 := mem_sl_iff.mp m.2
    rw [hm_mat, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr
    have hlam0 : lam = 0 := (mul_eq_zero.mp htr).resolve_right (Nat.cast_ne_zero.mpr hn)
    have hm0 : m = 0 := Subtype.ext (by rw [hm_mat, hlam0, zero_smul]; rfl)
    rw [← hrm, hm0, add_zero]
    exact hr
  -- Construct `n * (n - 1) / 2` linearly independent skew-symmetric matrices in `range ρ`.
  let ι := {p : Fin n × Fin n // p.1 < p.2}
  let skew (p : ι) : sl (Fin n) ℂ :=
    slSingle ℂ n (ne_of_lt p.2) - slSingle ℂ n (ne_of_gt p.2)
  have hskew_mem : ∀ p : ι, skew p ∈ LinearMap.range ρ.toLinearMap := by
    intro p
    let A : sl (Fin n) ℂ := slDiagDiff ℂ n p.1.1 p.1.2
    let B : sl (Fin n) ℂ := slSingle ℂ n (ne_of_lt p.2) + slSingle ℂ n (ne_of_gt p.2)
    have hA_symm : (A : Matrix (Fin n) (Fin n) ℂ)ᵀ = (A : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      simp only [A, val_slDiagDiff, Matrix.transpose_apply, Matrix.sub_apply, Matrix.single_apply,
        and_comm]
    have hB_symm : (B : Matrix (Fin n) (Fin n) ℂ)ᵀ = (B : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      simp only [B, AddMemClass.coe_add, val_slSingle, Matrix.transpose_apply, Matrix.add_apply,
        Matrix.single_apply, and_comm]
      ring
    have hA_M : A ∈ orthoCompl hn ρ :=
      mem_orthoCompl_adjointMatrixEmbed_of_isSymm hn b hb hA_symm
    have hB_M : B ∈ orthoCompl hn ρ :=
      mem_orthoCompl_adjointMatrixEmbed_of_isSymm hn b hb hB_symm
    have hAB_mem : ⁅A, B⁆ ∈ LinearMap.range ρ.toLinearMap := hMM B A hB_M hA_M
    have hAB_eq : ⁅A, B⁆ = (2 : ℂ) • skew p := by
      apply Subtype.ext
      have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
      have hne' : p.1.2 ≠ p.1.1 := ne_of_gt p.2
      change (A : Matrix (Fin n) (Fin n) ℂ) * (B : Matrix (Fin n) (Fin n) ℂ) -
          (B : Matrix (Fin n) (Fin n) ℂ) * (A : Matrix (Fin n) (Fin n) ℂ) =
        (2 : ℂ) • ((skew p : sl (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
      simp only [A, B, skew, AddSubgroupClass.coe_sub, AddMemClass.coe_add, val_slDiagDiff,
        val_slSingle, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
        Matrix.single_mul_single_same, mul_one]
      rw [Matrix.single_mul_single_of_ne (1 : ℂ) p.1.2 p.1.2 p.1.1 hne',
        Matrix.single_mul_single_of_ne (1 : ℂ) p.1.1 p.1.1 p.1.2 hne,
        Matrix.single_mul_single_of_ne (1 : ℂ) p.1.1 p.1.2 p.1.1 hne',
        Matrix.single_mul_single_of_ne (1 : ℂ) p.1.2 p.1.1 p.1.2 hne]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul]
      ring
    rw [hAB_eq] at hAB_mem
    have hsmul := Submodule.smul_mem (LinearMap.range ρ.toLinearMap) ((2 : ℂ)⁻¹) hAB_mem
    simpa [inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)] using hsmul
  have hlin : LinearIndependent ℂ skew := by
    rw [Fintype.linearIndependent_iff]
    intro g hg p
    have hsub : (∑ q : ι, g q • skew q : sl (Fin n) ℂ) = 0 := hg
    have hmat : ∑ q : ι, g q • ((skew q : sl (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 0 := by
      simpa using congrArg (sl (Fin n) ℂ).incl.toLinearMap hsub
    have hval := congrFun (congrFun hmat p.1.1) p.1.2
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hval
    have heval : ∀ q : ι, ((skew q : sl (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) p.1.1 p.1.2 =
        if q = p then 1 else 0 := by
      intro q
      by_cases hqp : q = p
      · subst hqp
        simp [skew, val_slSingle, ne_of_lt q.2, ne_of_gt q.2]
      · simp only [hqp, ↓reduceIte, skew, AddSubgroupClass.coe_sub, val_slSingle,
          Matrix.sub_apply, Matrix.single_apply]
        have h1 : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := fun ⟨h1, h2⟩ ↦
          hqp (Subtype.ext (Prod.ext h1 h2))
        have h2 : ¬ (q.1.2 = p.1.1 ∧ q.1.1 = p.1.2) := fun ⟨h1, h2⟩ ↦
          lt_asymm p.2 (h1 ▸ h2 ▸ q.2)
        have hite1 : (if q.1.1 = p.1.1 ∧ q.1.2 = p.1.2 then (1 : ℂ) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ (h1 h).elim
        have hite2 : (if q.1.2 = p.1.1 ∧ q.1.1 = p.1.2 then (1 : ℂ) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ (h2 h).elim
        rw [hite1, hite2, sub_zero]
    simp_rw [heval, mul_ite, mul_one, mul_zero] at hval
    simpa using hval
  let skewSub (p : ι) : LinearMap.range ρ.toLinearMap := ⟨skew p, hskew_mem p⟩
  have hlinSub : LinearIndependent ℂ skewSub :=
    LinearIndependent.of_comp (LinearMap.range ρ.toLinearMap).subtype hlin
  have hcard_le : Fintype.card ι ≤ Module.finrank ℂ (LinearMap.range ρ.toLinearMap) :=
    hlinSub.fintype_card_le_finrank
  have hfinrank_range : Module.finrank ℂ (LinearMap.range ρ.toLinearMap) = n := by
    rw [LinearMap.finrank_range_of_inj hinj]
  rw [hfinrank_range, card_strictUpperFin] at hcard_le
  have hgt : n < n * (n - 1) / 2 := by
    obtain ⟨m, hm⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [hm]
    have : (m + 4) * (m + 4 - 1) = m * (m + 5) + 2 * (m + 4) + 4 := by
      change (m + 4) * (m + 3) = m * (m + 5) + 2 * (m + 4) + 4
      ring
    omega
  omega

/-- The split even orthogonal Lie algebra `LieAlgebra.Orthogonal.typeD (Fin 4) ℂ` (`so_8(ℂ)`) has
complex dimension `28`. -/
theorem finrank_typeD_fin4_complex :
    Module.finrank ℂ (LieAlgebra.Orthogonal.typeD (Fin 4) ℂ) = 28 := by
  let ι := {p : Fin 4 × Fin 4 // p.1 < p.2}
  let Mat := Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ
  let toCoord : LieAlgebra.Orthogonal.typeD (Fin 4) ℂ →ₗ[ℂ]
      (Fin 4 → Fin 4 → ℂ) × (ι → ℂ) × (ι → ℂ) :=
    { toFun := fun A ↦
        (fun i j ↦ (A : Mat) (.inl i) (.inl j),
         fun p ↦ (A : Mat) (.inl p.1.1) (.inr p.1.2),
         fun p ↦ (A : Mat) (.inr p.1.1) (.inl p.1.2))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hskew (X : LieAlgebra.Orthogonal.typeD (Fin 4) ℂ) :
      (X : Mat)ᵀ * LieAlgebra.Orthogonal.JD (Fin 4) ℂ +
        LieAlgebra.Orthogonal.JD (Fin 4) ℂ * (X : Mat) = 0 := by
    have hmem : (X : Mat) ∈ skewAdjointMatricesLieSubalgebra (LieAlgebra.Orthogonal.JD (Fin 4) ℂ) :=
      X.2
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
      Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] at hmem
    simpa [add_eq_zero_iff_eq_neg] using hmem
  have hblock (X : LieAlgebra.Orthogonal.typeD (Fin 4) ℂ) (i j : Fin 4) :
      ((X : Mat) (.inr i) (.inr j) = -(X : Mat) (.inl j) (.inl i)) ∧
      ((X : Mat) (.inl j) (.inr i) = -(X : Mat) (.inl i) (.inr j)) ∧
      ((X : Mat) (.inr j) (.inl i) = -(X : Mat) (.inr i) (.inl j)) := by
    have h0 := hskew X
    have h1 := congrFun (congrFun h0 (.inl i)) (.inr j)
    have h2 := congrFun (congrFun h0 (.inr i)) (.inr j)
    have h3 := congrFun (congrFun h0 (.inl i)) (.inl j)
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
      Fintype.sum_sum_type, LieAlgebra.Orthogonal.JD, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.one_apply, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
      mul_ite, mul_one, ite_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h1 h2 h3
    refine ⟨eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h1),
      eq_neg_of_add_eq_zero_left h2, eq_neg_of_add_eq_zero_left h3⟩
  let fromCoord : (Fin 4 → Fin 4 → ℂ) × (ι → ℂ) × (ι → ℂ) →
      LieAlgebra.Orthogonal.typeD (Fin 4) ℂ := fun ⟨A, B, C⟩ ↦
    ⟨Matrix.fromBlocks
      (Matrix.of fun i j ↦ A i j)
      (Matrix.of fun i j ↦
        if h : i < j then B ⟨(i, j), h⟩
        else if h' : j < i then -B ⟨(j, i), h'⟩ else 0)
      (Matrix.of fun i j ↦
        if h : i < j then C ⟨(i, j), h⟩
        else if h' : j < i then -C ⟨(j, i), h'⟩ else 0)
      (Matrix.of fun i j ↦ -A j i), by
      change _ ∈ skewAdjointMatricesLieSubalgebra (LieAlgebra.Orthogonal.JD (Fin 4) ℂ)
      rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
        Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, LieAlgebra.Orthogonal.JD,
        Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg,
        Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
        zero_add, add_zero]
      congr 1 <;> ext i j <;> simp only [Matrix.transpose_apply, Matrix.neg_apply,
        Matrix.of_apply, neg_neg]
      · by_cases h : i < j
        · simp [h, not_lt.mpr (le_of_lt h)]
        · by_cases h' : j < i <;> simp [h, h']
      · by_cases h : i < j
        · simp [h, not_lt.mpr (le_of_lt h)]
        · by_cases h' : j < i <;> simp [h, h']⟩
  let e : LieAlgebra.Orthogonal.typeD (Fin 4) ℂ ≃ₗ[ℂ]
      (Fin 4 → Fin 4 → ℂ) × (ι → ℂ) × (ι → ℂ) :=
    LinearEquiv.ofLinearMap toCoord
      { toFun := fromCoord
        map_add' := fun ⟨A₁, B₁, C₁⟩ ⟨A₂, B₂, C₂⟩ ↦ by
          apply Subtype.ext
          ext (i | i) (j | j) <;>
            simp only [fromCoord, AddMemClass.coe_add, Matrix.add_apply, Matrix.fromBlocks_apply₁₁,
              Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
              Matrix.of_apply, Pi.add_apply]
          · split_ifs <;> ring
          · split_ifs <;> ring
          · ring
        map_smul' := fun r ⟨A, B, C⟩ ↦ by
          apply Subtype.ext
          ext (i | i) (j | j) <;>
            simp only [fromCoord, SetLike.val_smul, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁,
              Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
              Matrix.of_apply, Prod.smul_mk, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
          · split_ifs <;> ring
          · split_ifs <;> ring
          · ring }
      (LinearMap.ext fun ⟨A, B, C⟩ ↦ by
        refine Prod.ext (funext fun i ↦ funext fun j ↦ rfl) (Prod.ext ?_ ?_)
        · ext p
          change (if h : p.1.1 < p.1.2 then B ⟨(p.1.1, p.1.2), h⟩
            else if h' : p.1.2 < p.1.1 then -B ⟨(p.1.2, p.1.1), h'⟩ else 0) = B p
          simp [p.2]
        · ext p
          change (if h : p.1.1 < p.1.2 then C ⟨(p.1.1, p.1.2), h⟩
            else if h' : p.1.2 < p.1.1 then -C ⟨(p.1.2, p.1.1), h'⟩ else 0) = C p
          simp [p.2])
      (LinearMap.ext fun X ↦ by
        apply Subtype.ext
        ext (i | i) (j | j)
        · rfl
        · change (if h : i < j then (X : Mat) (.inl i) (.inr j)
            else if _ : j < i then -(X : Mat) (.inl j) (.inr i) else 0) =
              (X : Mat) (.inl i) (.inr j)
          split_ifs with h h'
          · rfl
          · rw [(hblock X i j).2.1, neg_neg]
          · have hij : i = j := le_antisymm (not_lt.mp h') (not_lt.mp h)
            subst hij
            have h2 : (2 : ℂ) * (X : Mat) (.inl i) (.inr i) = 0 := by
              linear_combination (hblock X i i).2.1
            exact ((mul_eq_zero.mp h2).resolve_left (by norm_num)).symm
        · change (if h : i < j then (X : Mat) (.inr i) (.inl j)
            else if _ : j < i then -(X : Mat) (.inr j) (.inl i) else 0) =
              (X : Mat) (.inr i) (.inl j)
          split_ifs with h h'
          · rfl
          · rw [(hblock X i j).2.2, neg_neg]
          · have hij : i = j := le_antisymm (not_lt.mp h') (not_lt.mp h)
            subst hij
            have h2 : (2 : ℂ) * (X : Mat) (.inr i) (.inl i) = 0 := by
              linear_combination (hblock X i i).2.2
            exact ((mul_eq_zero.mp h2).resolve_left (by norm_num)).symm
        · exact (hblock X i j).1.symm)
  rw [LinearEquiv.finrank_eq e, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_pi_fintype ℂ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Module.finrank_pi, Module.finrank_pi]
  have hcard : Fintype.card ι = 6 := card_strictUpperFin 4
  simp [hcard]

/-- `LieAlgebra.Orthogonal.typeD (Fin 4) ℂ` (`so_8(ℂ)`) is not isomorphic as a complex Lie algebra
to `sl (Fin m) ℂ` for any `m : ℕ`, since `28` is not of the form `m^2 - 1`. -/
theorem not_nonempty_lieEquiv_typeD_fin4_sl (m : ℕ) :
    ¬ Nonempty (LieAlgebra.Orthogonal.typeD (Fin 4) ℂ ≃ₗ⁅ℂ⁆ sl (Fin m) ℂ) := by
  rintro ⟨e⟩
  have hdim : Module.finrank ℂ (LieAlgebra.Orthogonal.typeD (Fin 4) ℂ) =
      Module.finrank ℂ (sl (Fin m) ℂ) := e.toLinearEquiv.finrank_eq
  rw [finrank_typeD_fin4_complex, TauCeti.finrank_sl, Fintype.card_fin] at hdim
  have hm_lt : m < 6 := by
    by_contra hge
    have h6 : 6 ≤ m := Nat.le_of_not_lt hge
    have h36 : 36 ≤ m ^ 2 := by nlinarith
    omega
  interval_cases m <;> norm_num at hdim

/-- Concrete non-type-`A` witness: for the simple $28$-dimensional complex Lie algebra
`LieAlgebra.Orthogonal.typeD (Fin 4) ℂ` (type $D_4$, not isomorphic to any `sl_m(ℂ)`), its
irreducible adjoint representation gives an injective embedding
`ρ : so_8(ℂ) →ₗ⁅ℂ⁆ sl (Fin 28) ℂ` with `HasFormRatio _ _ 1` for which `(1 ⊗ δ)(δ(ρ x))` does not
lie in `step3ClaimedSubspace` for some `x`. -/
theorem exists_not_lTensor_slCobracket_mem_step3Subspace_typeD_fin4 :
    ∃ (n : ℕ) (hn : n ≠ 0)
      (ρ : LieAlgebra.Orthogonal.typeD (Fin 4) ℂ →ₗ⁅ℂ⁆ sl (Fin n) ℂ)
      (x : LieAlgebra.Orthogonal.typeD (Fin 4) ℂ),
      n = Module.finrank ℂ (LieAlgebra.Orthogonal.typeD (Fin 4) ℂ) ∧
      Function.Injective ρ ∧
      ρ.HasFormRatio (killingForm ℂ (LieAlgebra.Orthogonal.typeD (Fin 4) ℂ))
        (slFormB ℂ hn) 1 ∧
      LieModule.IsIrreducible ℂ (LieAlgebra.Orthogonal.typeD (Fin 4) ℂ)
        (LieAlgebra.Orthogonal.typeD (Fin 4) ℂ) ∧
      (∀ m : ℕ, ¬ Nonempty (LieAlgebra.Orthogonal.typeD (Fin 4) ℂ ≃ₗ⁅ℂ⁆ sl (Fin m) ℂ)) ∧
      (slCobracket ℂ n).lTensor (sl (Fin n) ℂ) (slCobracket ℂ n (ρ x)) ∉
        step3ClaimedSubspace ℂ hn ρ := by
  let L := LieAlgebra.Orthogonal.typeD (Fin 4) ℂ
  let _ : LieAlgebra.IsSimple ℂ L := TauCeti.TypeDStd.isSimple_typeD (K := ℂ) 4 le_rfl
  have hdim : 4 ≤ Module.finrank ℂ L := by rw [finrank_typeD_fin4_complex]; omega
  have hn : Module.finrank ℂ L ≠ 0 := by omega
  obtain ⟨ρ, x, hinj, hform, hirr, hnotmem⟩ :=
    exists_not_lTensor_slCobracket_mem_step3Subspace_of_isSimple_adjoint L hdim
  exact ⟨Module.finrank ℂ L, hn, ρ, x, rfl, hinj, hform, hirr,
    not_nonempty_lieEquiv_typeD_fin4_sl, hnotmem⟩

end AdjointCounterexample

end LieAlgebra.SpecialLinear

end Papers.«arxiv_1008_2505»

end
