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

public import PaperLib.Algebra.Lie.DynkinIndex
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_1008_2505.Defs

/-!
# Co-Split Structure, Dual Lie Algebra, and Adjoint Representation of $\mathfrak{sl}_m$

This module formalizes Sections 4 and 5 of Limeng Xia and Naihong Hu, *"Introduction to co-split
Lie algebras"* (`arXiv:1008.2505v1`):

* **Section 4 (Co-split Lie algebras of type $A$)**:
  - The ambient cobracket `glCobracket` on $\mathfrak{gl}_m(K)$ and its well-defined restriction
    `slCobracket` to $\mathfrak{sl}_m(K)$, given on matrix units by
    $$\delta(E_{i,j}) = \frac{1}{2m} \sum_{k=1}^m (E_{i,k} \otimes E_{k,j}
    - E_{k,j} \otimes E_{i,k})$$
    (Proposition 4.1, including explicit formulas on off-diagonal $E_{i,j}$ and diagonal
    $E_{i,i} - E_{j,j}$).
  - The Lie coalgebra structure `slLieCoalgebra` on $\mathfrak{sl}_m(K)$ (Theorem 4.1).
  - The co-split Lie algebra theorem `sl_isCoSplitLieAlgebra` for $\mathfrak{sl}_m(K)$
    (Theorem 4.2, valid over any field $K$ of characteristic zero and any $m \ge 1$, and
    specialized to $m = n + 1$ over $\mathbb{C}$).
* **Section 5 (Dual Lie algebras, Killing form, and adjoint representation)**:
  - The transpose-trace duality isomorphism
    `slDualEquiv : Module.Dual K (sl (Fin m) K) ≃ₗ[K] sl (Fin m) K`
    sending the restricted dual basis functional $f_{i,j}$ to $E_{j,i}$ (Remark 5.1) and its
    Lie-algebra isomorphism upgrade `slScaledDualLieEquiv` for the scaled dual bracket
    $-2m \delta^*$ (Theorem 5.1).
  - The bilinear form `slFormB (x, y) = B⁻¹(x)(y) = tr(x y)` and its exact proportionality to the
    Killing form: `killingForm K (sl (Fin m) K) = (2 * m) • slFormB` (Theorem 5.2).
  - The canonical tensor-endomorphism isomorphism `tensorDualEndEquiv : V ⊗ V* ≃ₗ End(V)` sending
    $x \otimes f \mapsto (y \mapsto f(y) x)$ and the factorization of the adjoint representation
    $$\mathrm{ad} = 2m \, \eta \circ (\mathrm{id} \otimes B^{-1}) \circ \delta$$
    (Theorem 5.3).

## Main declarations

* `LieAlgebra.SpecialLinear.glCobracket`, `LieAlgebra.SpecialLinear.slCobracket`,
  `LieAlgebra.SpecialLinear.slCobracket_single_ne`,
  `LieAlgebra.SpecialLinear.slCobracket_singleSubSingle`.
* `LieAlgebra.SpecialLinear.slLieCoalgebra`, `LieAlgebra.SpecialLinear.sl_isCoSplitLieAlgebra`.
* `LieAlgebra.SpecialLinear.slDualEquiv`, `LieAlgebra.SpecialLinear.slScaledDualLieEquiv`,
  `LieAlgebra.SpecialLinear.slFormB`, `LieAlgebra.SpecialLinear.killingForm_eq_smul_slFormB`.
* `LieAlgebra.SpecialLinear.tensorDualEndEquiv`,
  `LieAlgebra.SpecialLinear.ad_eq_smul_tensorDualEndEquiv_comp_slCobracket`.

## Source correspondence

In `main.tex` (`arXiv:1008.2505v1`):
* Section 4, Proposition 4.1: `slCobracket`, `slCobracket_single_ne`,
  `slCobracket_singleSubSingle`, `map_incl_slCobracket`.
* Section 4, Theorem 4.1: `slLieCoalgebra`.
* Section 4, Theorem 4.2: `sl_isCoSplitLieAlgebra`, `slComplex_isCoSplitLieAlgebra`.
* Section 5, Theorem 5.1 & Remark 5.1: `slDualEquiv`, `slScaledDualLieEquiv`.
* Section 5, Theorem 5.2: `slFormB`, `killingForm_eq_smul_slFormB`,
  `slFormB_eq_inv_smul_killingForm`.
* Section 5, Theorem 5.3: `tensorDualEndEquiv`,
  `ad_eq_smul_tensorDualEndEquiv_comp_slCobracket`.
-/

public section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Papers.«arxiv_1008_2505»

open _root_.LieAlgebra _root_.LieAlgebra.SpecialLinear

namespace LieAlgebra.SpecialLinear

section Helpers

variable {K : Type*} [Field K] {m : ℕ}

private lemma matrix_single_mul_single (a b c d : Fin m) :
    Matrix.single a b (1 : K) * Matrix.single c d (1 : K) =
      if b = c then Matrix.single a d (1 : K) else 0 := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.single_apply]
  by_cases hbc : b = c
  · subst hbc
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single b]
    · by_cases hra : a = r <;> by_cases hds : d = s <;> simp [hra, hds]
    · intro x _ hxb; have hbx : b ≠ x := hxb.symm; simp [hbx]
    · intro h; exact absurd (Finset.mem_univ b) h
  · simp only [hbc, ↓reduceIte, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxb : b = x
    · subst hxb; have hcb : c ≠ b := Ne.symm hbc; simp [hcb]
    · simp [hxb]

private lemma sum_single_diag_eq_one :
    ∑ p : Fin m, Matrix.single p p (1 : K) = (1 : Matrix (Fin m) (Fin m) K) := by
  ext r s
  simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases hrs : r = s
  · subst hrs; simp only [↓reduceIte]
    rw [Finset.sum_eq_single r]
    · simp
    · intro p _ hpr; simp [hpr]
    · intro h; exact absurd (Finset.mem_univ r) h
  · simp only [hrs, ↓reduceIte]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hpr : p = r
    · subst hpr; simp [hrs]
    · simp [hpr]

private lemma matrix_eq_sum_single (A : Matrix (Fin m) (Fin m) K) :
    ∑ i : Fin m, ∑ j : Fin m, A i j • Matrix.single i j (1 : K) = A := by
  ext r s
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro j _ hjs; simp [hjs]
    · intro h; exact absurd (Finset.mem_univ s) h
  · intro i _ hir; refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [hir]
  · intro h; exact absurd (Finset.mem_univ r) h

private lemma trace_mul_single (M : Matrix (Fin m) (Fin m) K) (a b : Fin m) :
    (M * Matrix.single a b (1 : K)).trace = M b a := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hxa; simp [hxa.symm]
    · intro h; exact absurd (Finset.mem_univ a) h
  · intro x _ hxb; refine Finset.sum_eq_zero fun y _ ↦ ?_; simp [hxb.symm]
  · intro h; exact absurd (Finset.mem_univ b) h

private lemma trace_single_mul (a b : Fin m) (M : Matrix (Fin m) (Fin m) K) :
    (Matrix.single a b (1 : K) * M).trace = M b a := by
  rw [Matrix.trace_mul_comm, trace_mul_single]

end Helpers

section BasicOps

variable (K : Type*) [Field K] (m : ℕ)

/-- Explicit off-diagonal basis element `E_{i,j} ∈ sl (Fin m) K` for `i ≠ j`. -/
def slSingle {i j : Fin m} (hij : i ≠ j) : sl (Fin m) K :=
  ⟨Matrix.single i j (1 : K), by rw [mem_sl_iff]; exact Matrix.trace_single_eq_of_ne i j 1 hij⟩

/-- Explicit Cartan basis element `E_{i,i} - E_{j,j} ∈ sl (Fin m) K`. -/
def slDiagDiff (i j : Fin m) : sl (Fin m) K :=
  ⟨Matrix.single i i (1 : K) - Matrix.single j j (1 : K), by rw [mem_sl_iff]; simp⟩

@[simp, grind =] theorem val_slSingle {i j : Fin m} (hij : i ≠ j) :
    (slSingle K m hij : Matrix (Fin m) (Fin m) K) = Matrix.single i j (1 : K) := by rfl

@[simp, grind =] theorem val_slDiagDiff (i j : Fin m) :
    (slDiagDiff K m i j : Matrix (Fin m) (Fin m) K) =
      Matrix.single i i (1 : K) - Matrix.single j j (1 : K) := by rfl

/-- The ambient matrix-unit coordinate functional `f_{i,j}(A) = A i j` restricted to `sl_m(K)`. -/
def slCoordFunctional (i j : Fin m) : Module.Dual K (sl (Fin m) K) where
  toFun X := (X : Matrix (Fin m) (Fin m) K) i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem slCoordFunctional_apply (i j : Fin m) (X : sl (Fin m) K) :
    slCoordFunctional K m i j X = (X : Matrix (Fin m) (Fin m) K) i j := by rfl

/-- The canonical isomorphism `η : V ⊗ V* ≃ₗ[K] End(V)` sending `(x ⊗ f)(y) = f(y) • x` for a
finite-dimensional vector space `V` over `K`. -/
noncomputable def tensorDualEndEquiv (V : Type*) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] :
    V ⊗[K] Module.Dual K V ≃ₗ[K] Module.End K V :=
  (TensorProduct.comm K V (Module.Dual K V)).trans (dualTensorHomEquiv K V V)

@[simp, grind =] theorem tensorDualEndEquiv_tmul {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (x : V) (f : Module.Dual K V) (y : V) :
    tensorDualEndEquiv K V (x ⊗ₜ[K] f) y = f y • x := by rfl

end BasicOps

section TypeA

variable (K : Type*) [Field K] [CharZero K] (m : ℕ)

/-- Ambient cobracket on `Matrix (Fin m) (Fin m) K` (`gl_m(K)`), sending
`A ↦ (1 / (2 * m)) • ∑ i j k, A i j • (E_{i,k} ⊗ E_{k,j} - E_{k,j} ⊗ E_{i,k})`. -/
noncomputable def glCobracket :
    Matrix (Fin m) (Fin m) K →ₗ[K]
      Matrix (Fin m) (Fin m) K ⊗[K] Matrix (Fin m) (Fin m) K where
  toFun A :=
    ((2 * (m : K))⁻¹) •
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        A i j • (Matrix.single i k (1 : K) ⊗ₜ[K] Matrix.single k j (1 : K) -
          Matrix.single k j (1 : K) ⊗ₜ[K] Matrix.single i k (1 : K))
  map_add' A B := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' c A := by
    rw [RingHom.id_apply, smul_comm]; congr 1
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]

omit [CharZero K] in
theorem glCobracket_def (A : Matrix (Fin m) (Fin m) K) :
    glCobracket K m A =
      ((2 * (m : K))⁻¹) •
        ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
          A i j • (Matrix.single i k (1 : K) ⊗ₜ[K] Matrix.single k j (1 : K) -
            Matrix.single k j (1 : K) ⊗ₜ[K] Matrix.single i k (1 : K)) := by rfl

omit [CharZero K] in
/-- Evaluation of `glCobracket` on a matrix unit `E_{i,j}`. -/
@[simp, grind =] theorem glCobracket_single (i j : Fin m) :
    glCobracket K m (Matrix.single i j (1 : K)) =
      ((2 * (m : K))⁻¹) •
        ∑ k : Fin m, (Matrix.single i k (1 : K) ⊗ₜ[K] Matrix.single k j (1 : K) -
          Matrix.single k j (1 : K) ⊗ₜ[K] Matrix.single i k (1 : K)) := by
  rw [glCobracket_def]; congr 1
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; exact Finset.sum_eq_zero fun k _ ↦ by simp [hbj.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro a _ hai
    exact Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hai.symm]
  · intro h; exact absurd (Finset.mem_univ i) h

omit [CharZero K] in
/-- Basis-free matrix-product characterization of `glCobracket`:
`glCobracket K m A = (2m)⁻¹ • ∑ p q, (A E_{p,q} - E_{p,q} A) ⊗ E_{q,p}`. -/
theorem glCobracket_eq_sum_single_mul (A : Matrix (Fin m) (Fin m) K) :
    glCobracket K m A =
      ((2 * (m : K))⁻¹) •
        ∑ p : Fin m, ∑ q : Fin m,
          ((A * Matrix.single p q (1 : K) - Matrix.single p q (1 : K) * A) ⊗ₜ[K]
            Matrix.single q p (1 : K)) := by
  have h1 : ∀ i j : Fin m,
      (∑ k : Fin m, (Matrix.single i k (1 : K) ⊗ₜ[K] Matrix.single k j (1 : K) -
        Matrix.single k j (1 : K) ⊗ₜ[K] Matrix.single i k (1 : K))) =
      ∑ p : Fin m, ∑ q : Fin m,
        ((Matrix.single i j (1 : K) * Matrix.single p q (1 : K) -
          Matrix.single p q (1 : K) * Matrix.single i j (1 : K)) ⊗ₜ[K]
          Matrix.single q p (1 : K)) := by
    intro i j
    have hfirst : ∑ p : Fin m, ∑ q : Fin m,
        (Matrix.single i j (1 : K) * Matrix.single p q (1 : K)) ⊗ₜ[K] Matrix.single q p (1 : K) =
        ∑ k : Fin m, Matrix.single i k (1 : K) ⊗ₜ[K] Matrix.single k j (1 : K) := by
      rw [Finset.sum_eq_single j]
      · exact Finset.sum_congr rfl fun k _ ↦ by rw [matrix_single_mul_single]; simp
      · intro p _ hpj
        exact Finset.sum_eq_zero fun q _ ↦ by rw [matrix_single_mul_single]; simp [hpj.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hsecond : ∑ p : Fin m, ∑ q : Fin m,
        (Matrix.single p q (1 : K) * Matrix.single i j (1 : K)) ⊗ₜ[K] Matrix.single q p (1 : K) =
        ∑ k : Fin m, Matrix.single k j (1 : K) ⊗ₜ[K] Matrix.single i k (1 : K) := by
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · exact Finset.sum_congr rfl fun k _ ↦ by rw [matrix_single_mul_single]; simp
      · intro q _ hqi
        exact Finset.sum_eq_zero fun p _ ↦ by rw [matrix_single_mul_single]; simp [hqi]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp only [TensorProduct.sub_tmul, Finset.sum_sub_distrib, hfirst, hsecond]
  rw [glCobracket_def]; congr 1
  have hinner : ∀ p q : Fin m,
      ∑ i : Fin m, ∑ j : Fin m,
        A i j • ((Matrix.single i j (1 : K) * Matrix.single p q (1 : K) -
          Matrix.single p q (1 : K) * Matrix.single i j (1 : K)) ⊗ₜ[K]
          Matrix.single q p (1 : K)) =
      (A * Matrix.single p q (1 : K) - Matrix.single p q (1 : K) * A) ⊗ₜ[K]
        Matrix.single q p (1 : K) := by
    intro p q
    have hstep : ∀ i j : Fin m,
        A i j • ((Matrix.single i j (1 : K) * Matrix.single p q (1 : K) -
          Matrix.single p q (1 : K) * Matrix.single i j (1 : K)) ⊗ₜ[K]
          Matrix.single q p (1 : K)) =
        (A i j • Matrix.single i j (1 : K) * Matrix.single p q (1 : K) -
          Matrix.single p q (1 : K) * (A i j • Matrix.single i j (1 : K))) ⊗ₜ[K]
          Matrix.single q p (1 : K) := fun i j ↦ by
      rw [TensorProduct.smul_tmul', smul_sub, Matrix.smul_mul, Matrix.mul_smul]
    simp_rw [hstep, ← TensorProduct.sum_tmul, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, matrix_eq_sum_single A]
  let F : Fin m → Fin m → Fin m → Fin m →
      Matrix (Fin m) (Fin m) K ⊗[K] Matrix (Fin m) (Fin m) K :=
    fun i j p q ↦ A i j • ((Matrix.single i j (1 : K) * Matrix.single p q (1 : K) -
      Matrix.single p q (1 : K) * Matrix.single i j (1 : K)) ⊗ₜ[K] Matrix.single q p (1 : K))
  calc
    ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        A i j • (Matrix.single i k (1 : K) ⊗ₜ[K] Matrix.single k j (1 : K) -
          Matrix.single k j (1 : K) ⊗ₜ[K] Matrix.single i k (1 : K))
      = ∑ i, ∑ j, ∑ p, ∑ q, F i j p q := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.smul_sum, h1 i j, Finset.smul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ Finset.smul_sum
    _ = ∑ i, ∑ p, ∑ j, ∑ q, F i j p q := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ p, ∑ i, ∑ j, ∑ q, F i j p q := Finset.sum_comm
    _ = ∑ p, ∑ i, ∑ q, ∑ j, F i j p q :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ p, ∑ q, ∑ i, ∑ j, F i j p q := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ p : Fin m, ∑ q : Fin m,
          (A * Matrix.single p q (1 : K) - Matrix.single p q (1 : K) * A) ⊗ₜ[K]
            Matrix.single q p (1 : K) :=
        Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ hinner p q

/-- The orthogonal trace projection `gl_m(K) →ₗ[K] sl_m(K)` sending
`Z ↦ Z - (tr(Z) / m) • I` (when `m ≥ 1`, and `0` when `m = 0`). -/
noncomputable def glToSl : Matrix (Fin m) (Fin m) K →ₗ[K] sl (Fin m) K where
  toFun Z :=
    ⟨Z - ((m : K)⁻¹ * Z.trace) • (1 : Matrix (Fin m) (Fin m) K), by
      rw [mem_sl_iff]
      rcases eq_or_ne m 0 with rfl | hm
      · simp [Matrix.trace]
      · have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm
        simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
          smul_eq_mul]
        field_simp [hmK]
        ring⟩
  map_add' A B := Subtype.ext <| by
    simp only [AddMemClass.coe_add, Matrix.trace_add, mul_add, add_smul]; abel
  map_smul' c A := Subtype.ext <| by
    simp only [RingHom.id_apply, SetLike.val_smul, Matrix.trace_smul, smul_eq_mul, smul_sub,
      smul_smul]; ring_nf

@[simp, grind =] theorem val_glToSl (Z : Matrix (Fin m) (Fin m) K) :
    (glToSl K m Z : Matrix (Fin m) (Fin m) K) =
      Z - ((m : K)⁻¹ * Z.trace) • (1 : Matrix (Fin m) (Fin m) K) := by rfl

@[simp, grind =] theorem glToSl_incl (X : sl (Fin m) K) :
    glToSl K m (X : Matrix (Fin m) (Fin m) K) = X := by
  apply Subtype.ext
  rw [val_glToSl, mem_sl_iff.mp X.2, mul_zero, zero_smul, sub_zero]

theorem glToSl_one : glToSl K m (1 : Matrix (Fin m) (Fin m) K) = 0 := by
  apply Subtype.ext
  rcases eq_or_ne m 0 with rfl | hm
  · exact Subsingleton.elim _ _
  · have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm
    simp [val_glToSl, inv_mul_cancel₀ hmK]

private lemma map_incl_sl_injective :
    Function.Injective (TensorProduct.map (sl (Fin m) K).incl.toLinearMap
      (sl (Fin m) K).incl.toLinearMap) := by
  have hleft : (TensorProduct.map (glToSl K m) (glToSl K m)) ∘ₗ
      (TensorProduct.map (sl (Fin m) K).incl.toLinearMap (sl (Fin m) K).incl.toLinearMap) =
      LinearMap.id := by
    rw [← TensorProduct.map_comp]
    have hgi : glToSl K m ∘ₗ (sl (Fin m) K).incl.toLinearMap = LinearMap.id :=
      LinearMap.ext (glToSl_incl K m)
    rw [hgi, TensorProduct.map_id]
  intro x y hxy
  have := congrArg (TensorProduct.map (glToSl K m) (glToSl K m)) hxy
  simpa only [← LinearMap.comp_apply, hleft, LinearMap.id_apply] using this

/-- The linear cobracket `sl (Fin m) K →ₗ[K] sl (Fin m) K ⊗[K] sl (Fin m) K` obtained by
restricting `glCobracket` to traceless matrices. -/
noncomputable def slCobracket : sl (Fin m) K →ₗ[K] sl (Fin m) K ⊗[K] sl (Fin m) K :=
  TensorProduct.map (glToSl K m) (glToSl K m) ∘ₗ glCobracket K m ∘ₗ (sl (Fin m) K).incl.toLinearMap

theorem slCobracket_def :
    slCobracket K m =
      TensorProduct.map (glToSl K m) (glToSl K m) ∘ₗ glCobracket K m ∘ₗ
        (sl (Fin m) K).incl.toLinearMap := by rfl

/-- Pushing `slCobracket K m X` forward into `gl_m ⊗ gl_m` recovers `glCobracket K m X` verbatim,
showing that `glCobracket` maps `sl_m` into `sl_m ⊗ sl_m`. -/
theorem map_incl_slCobracket (X : sl (Fin m) K) :
    TensorProduct.map (sl (Fin m) K).incl.toLinearMap (sl (Fin m) K).incl.toLinearMap
        (slCobracket K m X) =
      glCobracket K m (X : Matrix (Fin m) (Fin m) K) := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact Subsingleton.elim _ _
  · rw [slCobracket_def, LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_map]
    change TensorProduct.map ((sl (Fin m) K).incl.toLinearMap ∘ₗ glToSl K m)
        ((sl (Fin m) K).incl.toLinearMap ∘ₗ glToSl K m)
        (glCobracket K m (X : Matrix (Fin m) (Fin m) K)) =
      glCobracket K m (X : Matrix (Fin m) (Fin m) K)
    rw [glCobracket_eq_sum_single_mul]
    simp only [map_smul, map_sum, TensorProduct.map_tmul]
    congr 1
    have htr_comm : ∀ p q : Fin m,
        ((sl (Fin m) K).incl.toLinearMap ∘ₗ glToSl K m)
          ((X : Matrix (Fin m) (Fin m) K) * Matrix.single p q (1 : K) -
            Matrix.single p q (1 : K) * (X : Matrix (Fin m) (Fin m) K)) =
        (X : Matrix (Fin m) (Fin m) K) * Matrix.single p q (1 : K) -
          Matrix.single p q (1 : K) * (X : Matrix (Fin m) (Fin m) K) := by
      intro p q
      simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl, val_glToSl,
        Matrix.trace_sub, Matrix.trace_mul_comm (X : Matrix (Fin m) (Fin m) K), sub_self, mul_zero,
        zero_smul, sub_zero]
    have hdiag_sum :
        ∑ p : Fin m,
          ((X : Matrix (Fin m) (Fin m) K) * Matrix.single p p (1 : K) -
            Matrix.single p p (1 : K) * (X : Matrix (Fin m) (Fin m) K)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Matrix.mul_sum, ← Matrix.sum_mul, sum_single_diag_eq_one,
        Matrix.mul_one, Matrix.one_mul, sub_self]
    have hstep : ∀ p q : Fin m,
        ((sl (Fin m) K).incl.toLinearMap ∘ₗ glToSl K m) (Matrix.single q p (1 : K)) =
          Matrix.single q p (1 : K) -
            (if q = p then (m : K)⁻¹ else 0) • (1 : Matrix (Fin m) (Fin m) K) := by
      intro p q
      simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl, val_glToSl]
      by_cases hqp : q = p
      · subst hqp; simp
      · simp [hqp, Matrix.trace_single_eq_of_ne _ _ _ hqp]
    have hterm :
        ∑ p : Fin m, ∑ q : Fin m,
          (((sl (Fin m) K).incl.toLinearMap ∘ₗ glToSl K m)
              ((X : Matrix (Fin m) (Fin m) K) * Matrix.single p q (1 : K) -
                Matrix.single p q (1 : K) * (X : Matrix (Fin m) (Fin m) K))) ⊗ₜ[K]
            (((sl (Fin m) K).incl.toLinearMap ∘ₗ glToSl K m) (Matrix.single q p (1 : K))) =
        ∑ p : Fin m, ∑ q : Fin m,
          ((X : Matrix (Fin m) (Fin m) K) * Matrix.single p q (1 : K) -
            Matrix.single p q (1 : K) * (X : Matrix (Fin m) (Fin m) K)) ⊗ₜ[K]
            Matrix.single q p (1 : K) -
        ∑ p : Fin m,
          ((X : Matrix (Fin m) (Fin m) K) * Matrix.single p p (1 : K) -
            Matrix.single p p (1 : K) * (X : Matrix (Fin m) (Fin m) K)) ⊗ₜ[K]
            ((m : K)⁻¹ • (1 : Matrix (Fin m) (Fin m) K)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hinner :
          ∑ q : Fin m,
            (((X : Matrix (Fin m) (Fin m) K) * Matrix.single p q (1 : K) -
                Matrix.single p q (1 : K) * (X : Matrix (Fin m) (Fin m) K)) ⊗ₜ[K]
              ((if q = p then (m : K)⁻¹ else 0) • (1 : Matrix (Fin m) (Fin m) K))) =
          ((X : Matrix (Fin m) (Fin m) K) * Matrix.single p p (1 : K) -
            Matrix.single p p (1 : K) * (X : Matrix (Fin m) (Fin m) K)) ⊗ₜ[K]
            ((m : K)⁻¹ • (1 : Matrix (Fin m) (Fin m) K)) := by
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hqp; simp [hqp]
        · intro h; exact absurd (Finset.mem_univ p) h
      rw [← hinner, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [htr_comm p q, hstep p q, TensorProduct.tmul_sub]
    rw [hterm, ← TensorProduct.sum_tmul, hdiag_sum, TensorProduct.zero_tmul, sub_zero]

/-- Explicit expansion of `slCobracket K m` on an off-diagonal matrix unit `E_{i,j}` (`i ≠ j`):
`δ(E_{i,j}) = (2m)⁻¹ (∑_{k ≠ i, j} (E_{i,k} ⊗ E_{k,j} - E_{k,j} ⊗ E_{i,k}) +
((E_{i,i} - E_{j,j}) ⊗ E_{i,j} - E_{i,j} ⊗ (E_{i,i} - E_{j,j})))`. -/
theorem slCobracket_single_ne {i j : Fin m} (hij : i ≠ j) :
    slCobracket K m (slSingle K m hij) =
      ((2 * (m : K))⁻¹) •
        ((∑ k ∈ (Finset.univ.erase i).erase j,
          (glToSl K m (Matrix.single i k (1 : K)) ⊗ₜ[K] glToSl K m (Matrix.single k j (1 : K)) -
            glToSl K m (Matrix.single k j (1 : K)) ⊗ₜ[K]
              glToSl K m (Matrix.single i k (1 : K)))) +
          (slDiagDiff K m i j ⊗ₜ[K] slSingle K m hij -
            slSingle K m hij ⊗ₜ[K] slDiagDiff K m i j)) := by
  apply map_incl_sl_injective K m
  rw [map_incl_slCobracket, val_slSingle, glCobracket_single, map_smul, map_add, map_sum,
    map_sub, TensorProduct.map_tmul, TensorProduct.map_tmul]
  congr 1
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hsplit :
      (∑ k : Fin m, (Matrix.single i k (1 : K) ⊗ₜ[K] Matrix.single k j (1 : K) -
        Matrix.single k j (1 : K) ⊗ₜ[K] Matrix.single i k (1 : K))) =
      (∑ k ∈ (Finset.univ.erase i).erase j,
        (Matrix.single i k (1 : K) ⊗ₜ[K] Matrix.single k j (1 : K) -
          Matrix.single k j (1 : K) ⊗ₜ[K] Matrix.single i k (1 : K))) +
      ((Matrix.single i i (1 : K) ⊗ₜ[K] Matrix.single i j (1 : K) -
        Matrix.single i j (1 : K) ⊗ₜ[K] Matrix.single i i (1 : K)) +
       (Matrix.single i j (1 : K) ⊗ₜ[K] Matrix.single j j (1 : K) -
        Matrix.single j j (1 : K) ⊗ₜ[K] Matrix.single i j (1 : K))) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ hj_mem]; abel
  rw [hsplit]; congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hik : (Matrix.single i k (1 : K)).trace = 0 :=
      Matrix.trace_single_eq_of_ne i k 1 hki.symm
    have hkj0 : (Matrix.single k j (1 : K)).trace = 0 := Matrix.trace_single_eq_of_ne k j 1 hkj
    simp only [map_sub, TensorProduct.map_tmul, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl,
      val_glToSl, hik, hkj0, mul_zero, zero_smul, sub_zero]
  · simp only [LieHom.coe_toLinearMap, LieSubalgebra.coe_incl, val_slDiagDiff, val_slSingle,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel

/-- Explicit expansion of `slCobracket K m` on a diagonal difference `E_{i,i} - E_{j,j}`:
`δ(E_{i,i} - E_{j,j}) = (2m)⁻¹ (∑_{k ≠ i} (E_{i,k} ⊗ E_{k,i} - E_{k,i} ⊗ E_{i,k}) -
∑_{k ≠ j} (E_{j,k} ⊗ E_{k,j} - E_{k,j} ⊗ E_{j,k}))`. -/
theorem slCobracket_singleSubSingle (i j : Fin m) :
    slCobracket K m (slDiagDiff K m i j) =
      ((2 * (m : K))⁻¹) •
        ((∑ k ∈ Finset.univ.erase i,
          (glToSl K m (Matrix.single i k (1 : K)) ⊗ₜ[K] glToSl K m (Matrix.single k i (1 : K)) -
            glToSl K m (Matrix.single k i (1 : K)) ⊗ₜ[K]
              glToSl K m (Matrix.single i k (1 : K)))) -
        (∑ k ∈ Finset.univ.erase j,
          (glToSl K m (Matrix.single j k (1 : K)) ⊗ₜ[K] glToSl K m (Matrix.single k j (1 : K)) -
            glToSl K m (Matrix.single k j (1 : K)) ⊗ₜ[K]
              glToSl K m (Matrix.single j k (1 : K))))) := by
  apply map_incl_sl_injective K m
  rw [map_incl_slCobracket, val_slDiagDiff, map_sub, glCobracket_single, glCobracket_single,
    ← smul_sub, map_smul, map_sub, map_sum, map_sum]
  congr 1
  have hdiag_erase : ∀ a : Fin m,
      (∑ k : Fin m, (Matrix.single a k (1 : K) ⊗ₜ[K] Matrix.single k a (1 : K) -
        Matrix.single k a (1 : K) ⊗ₜ[K] Matrix.single a k (1 : K))) =
      ∑ k ∈ Finset.univ.erase a,
        (TensorProduct.map (sl (Fin m) K).incl.toLinearMap (sl (Fin m) K).incl.toLinearMap)
          (glToSl K m (Matrix.single a k (1 : K)) ⊗ₜ[K] glToSl K m (Matrix.single k a (1 : K)) -
            glToSl K m (Matrix.single k a (1 : K)) ⊗ₜ[K]
              glToSl K m (Matrix.single a k (1 : K))) := by
    intro a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), sub_self, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hka : k ≠ a := (Finset.mem_erase.mp hk).1
    have hak : (Matrix.single a k (1 : K)).trace = 0 :=
      Matrix.trace_single_eq_of_ne a k 1 hka.symm
    have hka0 : (Matrix.single k a (1 : K)).trace = 0 := Matrix.trace_single_eq_of_ne k a 1 hka
    simp only [map_sub, TensorProduct.map_tmul, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl,
      val_glToSl, hak, hka0, mul_zero, zero_smul, sub_zero]
  rw [hdiag_erase i, hdiag_erase j]

omit [CharZero K] in
/-- Trace pairing of `glCobracket K m X` against two matrices `U, V`:
`(tr(U ·) ⊗ tr(V ·)) (δ(X)) = (2m)⁻¹ * tr([V, U] X)`. -/
theorem trace_pair_glCobracket (X U V : Matrix (Fin m) (Fin m) K) :
    LinearMap.mul' K K (TensorProduct.map (TauCeti.traceBilinForm K (Fin m) U)
      (TauCeti.traceBilinForm K (Fin m) V) (glCobracket K m X)) =
      ((2 * (m : K))⁻¹) * ((V * U - U * V) * X).trace := by
  have hsingle : ∀ a b : Fin m, ∀ M : Matrix (Fin m) (Fin m) K,
      TauCeti.traceBilinForm K (Fin m) M (Matrix.single a b (1 : K)) = M b a := fun a b M ↦ by
    rw [TauCeti.traceBilinForm_apply, trace_mul_single]
  rw [glCobracket_def, map_smul, map_smul, map_sum, map_sum]; congr 1
  simp only [map_sum, map_smul, map_sub, TensorProduct.map_tmul, LinearMap.mul'_apply, hsingle,
    smul_eq_mul]
  calc
    ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, X i j * (U k i * V j k - U j k * V k i)
      = ∑ i : Fin m, ∑ j : Fin m, (∑ k : Fin m, (V j k * U k i - U j k * V k i)) * X i j := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ j : Fin m, ∑ i : Fin m, (V * U - U * V) j i * X i j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.sub_apply, Matrix.mul_apply, Finset.sum_sub_distrib]
    _ = ((V * U - U * V) * X).trace := by
        rw [Matrix.trace]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.diag_apply, Matrix.mul_apply]

omit [CharZero K] in
/-- Coskewness of `glCobracket K m` on all of `gl_m(K)`. -/
theorem comm_glCobracket (X : Matrix (Fin m) (Fin m) K) :
    TensorProduct.comm K _ _ (glCobracket K m X) = -glCobracket K m X := by
  rw [glCobracket_def, map_smul, map_sum, ← smul_neg, ← Finset.sum_neg_distrib]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_smul, map_sub, TensorProduct.comm_tmul, ← smul_neg, neg_sub]

/-- Co-Jacobi identity `(1 + τ + τ²) ∘ (glCobracket ⊗ 1) ∘ glCobracket = 0` on `gl_m(K)`. -/
theorem cyclicSum_rTensor_glCobracket (X : Matrix (Fin m) (Fin m) K) :
    TensorProduct.cyclicSum K (Matrix (Fin m) (Fin m) K)
      ((glCobracket K m).rTensor (Matrix (Fin m) (Fin m) K) (glCobracket K m X)) = 0 := by
  let M := Matrix (Fin m) (Fin m) K
  let e : M ≃ₗ[K] Module.Dual K M :=
    (TauCeti.traceBilinForm K (Fin m)).toDual (TauCeti.traceBilinForm_nondegenerate K (Fin m))
  have he : ∀ U V : M, e U V = TauCeti.traceBilinForm K (Fin m) U V := fun _ _ ↦ rfl
  let p3 : M → M → M → (M ⊗[K] M) ⊗[K] M →ₗ[K] K := fun A B C ↦
    LinearMap.mul' K K ∘ₗ TensorProduct.map
      (LinearMap.mul' K K ∘ₗ TensorProduct.map (e A) (e B)) (e C)
  suffices hpair : ∀ U V W : M,
      p3 U V W (TensorProduct.cyclicSum K M
        ((glCobracket K m).rTensor M (glCobracket K m X))) = 0 by
    have h0 : ∀ t : (M ⊗[K] M) ⊗[K] M, (∀ U V W : M, p3 U V W t = 0) → t = 0 := by
      intro t ht
      let φ : (M ⊗[K] M) ⊗[K] M ≃ₗ[K] Module.Dual K ((M ⊗[K] M) ⊗[K] M) :=
        (TensorProduct.congr (TensorProduct.congr e e) e) ≪≫ₗ
          (TensorProduct.congr (TensorProduct.dualDistribEquiv K M M) (LinearEquiv.refl K _)) ≪≫ₗ
          TensorProduct.dualDistribEquiv K (M ⊗[K] M) M
      apply φ.injective; rw [map_zero]
      refine TensorProduct.ext_threefold fun U V W ↦ ?_
      have heval : ∀ s : (M ⊗[K] M) ⊗[K] M, φ s ((U ⊗ₜ[K] V) ⊗ₜ[K] W) = p3 U V W s := by
        intro s
        induction s using TensorProduct.inductionOn with
        | tmul a c =>
          induction a using TensorProduct.inductionOn with
          | tmul p q =>
            simp only [φ, p3, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
              LinearEquiv.refl_apply, TensorProduct.dualDistribEquiv_tmul_tmul,
              LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply, he,
              TauCeti.traceBilinForm_apply]
            rw [Matrix.trace_mul_comm p U, Matrix.trace_mul_comm q V, Matrix.trace_mul_comm c W]
            ring
          | add a₁ a₂ ha₁ ha₂ =>
            rw [TensorProduct.add_tmul, map_add, LinearMap.add_apply, map_add, ha₁, ha₂]
        | add s₁ s₂ hs₁ hs₂ => rw [map_add, LinearMap.add_apply, map_add, hs₁, hs₂]
      rw [heval t, ht U V W]; rfl
    exact h0 _ hpair
  intro U V W
  have hp3_perm : ∀ A B C t,
      p3 A B C (TensorProduct.cyclicPerm K M t) = p3 B C A t := by
    intro A B C t
    have hcomp : p3 A B C ∘ₗ (TensorProduct.cyclicPerm K M).toLinearMap = p3 B C A :=
      TensorProduct.ext_threefold fun x y z ↦ by
        simp only [p3, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          TensorProduct.cyclicPerm_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply]; ring
    exact congr($hcomp t)
  have hp3_rTensor : ∀ A B C : M,
      p3 A B C ((glCobracket K m).rTensor M (glCobracket K m X)) =
        ((2 * (m : K))⁻¹) * ((2 * (m : K))⁻¹) *
          ((C * (B * A - A * B) - (B * A - A * B) * C) * X).trace := by
    intro A B C
    have hcomp : p3 A B C ∘ₗ (glCobracket K m).rTensor M =
        LinearMap.mul' K K ∘ₗ
          TensorProduct.map
            (((2 * (m : K))⁻¹) • TauCeti.traceBilinForm K (Fin m) (B * A - A * B)) (e C) := by
      refine TensorProduct.ext' fun x y ↦ ?_
      simp only [p3, LinearMap.comp_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul,
        LinearMap.mul'_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [show LinearMap.mul' K K (TensorProduct.map (e A) (e B) (glCobracket K m x)) =
        ((2 * (m : K))⁻¹) * ((B * A - A * B) * x).trace from trace_pair_glCobracket K m x A B,
        TauCeti.traceBilinForm_apply]
    have h1 := congr($hcomp (glCobracket K m X))
    simp only [LinearMap.comp_apply] at h1
    rw [h1, TensorProduct.map_smul_left, LinearMap.smul_apply, map_smul, smul_eq_mul]
    have heC : e C = TauCeti.traceBilinForm K (Fin m) C := rfl
    rw [heC, trace_pair_glCobracket]; ring
  rw [TensorProduct.cyclicSum_apply, map_add, map_add, hp3_perm, hp3_perm, hp3_perm,
    hp3_rTensor, hp3_rTensor, hp3_rTensor]
  have hjac :
      (W * (V * U - U * V) - (V * U - U * V) * W) +
      (U * (W * V - V * W) - (W * V - V * W) * U) +
      (V * (U * W - W * U) - (U * W - W * U) * V) = 0 := by noncomm_ring
  calc
    ((2 * (m : K))⁻¹) * ((2 * (m : K))⁻¹) *
        ((W * (V * U - U * V) - (V * U - U * V) * W) * X).trace +
      ((2 * (m : K))⁻¹) * ((2 * (m : K))⁻¹) *
        ((U * (W * V - V * W) - (W * V - V * W) * U) * X).trace +
      ((2 * (m : K))⁻¹) * ((2 * (m : K))⁻¹) *
        ((V * (U * W - W * U) - (U * W - W * U) * V) * X).trace
      = ((2 * (m : K))⁻¹) * ((2 * (m : K))⁻¹) *
          (((W * (V * U - U * V) - (V * U - U * V) * W) +
            (U * (W * V - V * W) - (W * V - V * W) * U) +
            (V * (U * W - W * U) - (U * W - W * U) * V)) * X).trace := by
        simp only [add_mul, Matrix.trace_add]; ring
    _ = 0 := by rw [hjac, Matrix.zero_mul, Matrix.trace_zero, mul_zero]

/-- The Lie coalgebra `(sl (Fin m) K, slCobracket K m)` over any field `K` of characteristic
zero. -/
@[instance_reducible]
noncomputable def slLieCoalgebra : LieCoalgebra K (sl (Fin m) K) where
  cobracket := slCobracket K m
  coskew X := by
    have hcomm :
        (TensorProduct.comm K (sl (Fin m) K) (sl (Fin m) K)).toLinearMap ∘ₗ
            TensorProduct.map (glToSl K m) (glToSl K m) =
          TensorProduct.map (glToSl K m) (glToSl K m) ∘ₗ
            (TensorProduct.comm K (Matrix (Fin m) (Fin m) K)
              (Matrix (Fin m) (Fin m) K)).toLinearMap :=
      TensorProduct.ext' fun _ _ ↦ rfl
    rw [slCobracket_def, LinearMap.comp_apply, LinearMap.comp_apply]
    have hstep := congr($hcomm (glCobracket K m ((sl (Fin m) K).incl.toLinearMap X)))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hstep
    rw [hstep, comm_glCobracket, map_neg]
  cojacobi X := by
    let ι : sl (Fin m) K →ₗ[K] Matrix (Fin m) (Fin m) K := (sl (Fin m) K).incl.toLinearMap
    let π := glToSl K m
    have hr :
        (slCobracket K m).rTensor (sl (Fin m) K) (slCobracket K m X) =
          TensorProduct.map (TensorProduct.map π π) π
            ((glCobracket K m).rTensor (Matrix (Fin m) (Fin m) K)
              (glCobracket K m (X : Matrix (Fin m) (Fin m) K))) := by
      rw [← map_incl_slCobracket K m X]
      have heq :
          TensorProduct.map (TensorProduct.map π π) π ∘ₗ
            (glCobracket K m).rTensor (Matrix (Fin m) (Fin m) K) ∘ₗ
            TensorProduct.map ι ι =
          (slCobracket K m).rTensor (sl (Fin m) K) := by
        refine TensorProduct.ext' fun a b ↦ ?_
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul]
        have hb : π (ι b) = b := glToSl_incl K m b
        rw [hb]; rfl
      exact (congr($heq (slCobracket K m X))).symm
    change TensorProduct.cyclicSum K (sl (Fin m) K)
      ((slCobracket K m).rTensor (sl (Fin m) K) (slCobracket K m X)) = 0
    rw [hr, TensorProduct.cyclicSum_map, cyclicSum_rTensor_glCobracket, map_zero]

/-- In `slLieCoalgebra K m`, `cobracket` equals `slCobracket K m`. -/
theorem cobracket_slLieCoalgebra (X : sl (Fin m) K) :
    @LieCoalgebra.cobracket K (sl (Fin m) K) _ _ _ (slLieCoalgebra K m).toLieCoalgebraStruct X =
      slCobracket K m X := by rfl

/-- On `gl_m(K)` with `m ≠ 0`, `[·,·] ∘ glCobracket` maps `A ↦ A - (tr(A)/m) • I`. -/
theorem bracketTensor_glCobracket {m : ℕ} (hm : m ≠ 0) (A : Matrix (Fin m) (Fin m) K) :
    let _ : LieRing (Matrix (Fin m) (Fin m) K) := LieRing.ofAssociativeRing
    let _ : LieAlgebra K (Matrix (Fin m) (Fin m) K) := LieAlgebra.ofAssociativeAlgebra
    bracketTensor K (Matrix (Fin m) (Fin m) K) (glCobracket K m A) =
      A - ((m : K)⁻¹ * A.trace) • (1 : Matrix (Fin m) (Fin m) K) := by
  dsimp only
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have h2m : (2 * (m : K)) ≠ 0 := mul_ne_zero two_ne_zero hmK
  rw [glCobracket_def, map_smul, map_sum]
  have hunit : ∀ i j : Fin m,
      (∑ k : Fin m,
        (bracketTensor K (Matrix (Fin m) (Fin m) K)
          (Matrix.single i k (1 : K) ⊗ₜ[K] Matrix.single k j (1 : K) -
            Matrix.single k j (1 : K) ⊗ₜ[K] Matrix.single i k (1 : K)))) =
      (2 * (m : K)) • Matrix.single i j (1 : K) -
        (if i = j then (2 : K) • (1 : Matrix (Fin m) (Fin m) K) else 0) := by
    intro i j
    have hbr : ∀ k : Fin m,
        bracketTensor K (Matrix (Fin m) (Fin m) K)
          (Matrix.single i k (1 : K) ⊗ₜ[K] Matrix.single k j (1 : K) -
            Matrix.single k j (1 : K) ⊗ₜ[K] Matrix.single i k (1 : K)) =
        (2 : K) • (Matrix.single i j (1 : K) -
          if j = i then Matrix.single k k (1 : K) else 0) := by
      intro k
      rw [map_sub, bracketTensor_tmul, bracketTensor_tmul]
      change (Matrix.single i k (1 : K) * Matrix.single k j (1 : K) -
          Matrix.single k j (1 : K) * Matrix.single i k (1 : K)) -
        (Matrix.single k j (1 : K) * Matrix.single i k (1 : K) -
          Matrix.single i k (1 : K) * Matrix.single k j (1 : K)) = _
      rw [matrix_single_mul_single i k k j, matrix_single_mul_single k j i k]
      simp only [↓reduceIte, two_smul]; abel
    simp_rw [hbr, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, sum_single_diag_eq_one, smul_sub]
      rw [← Nat.cast_smul_eq_nsmul K m, smul_smul]
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte, Finset.sum_const_zero, sub_zero]
      rw [← Nat.cast_smul_eq_nsmul K m, smul_smul]
  have hsum :
      (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        A i j • bracketTensor K (Matrix (Fin m) (Fin m) K)
          (Matrix.single i k (1 : K) ⊗ₜ[K] Matrix.single k j (1 : K) -
            Matrix.single k j (1 : K) ⊗ₜ[K] Matrix.single i k (1 : K))) =
      (2 * (m : K)) • A - (2 * A.trace) • (1 : Matrix (Fin m) (Fin m) K) := by
    calc
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
          A i j • bracketTensor K (Matrix (Fin m) (Fin m) K)
            (Matrix.single i k (1 : K) ⊗ₜ[K] Matrix.single k j (1 : K) -
              Matrix.single k j (1 : K) ⊗ₜ[K] Matrix.single i k (1 : K))
        = ∑ i : Fin m, ∑ j : Fin m, A i j •
            ((2 * (m : K)) • Matrix.single i j (1 : K) -
              (if i = j then (2 : K) • (1 : Matrix (Fin m) (Fin m) K) else 0)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [← Finset.smul_sum, hunit i j]
      _ = (2 * (m : K)) • (∑ i : Fin m, ∑ j : Fin m, A i j • Matrix.single i j (1 : K)) -
          (2 * (∑ i : Fin m, A i i)) • (1 : Matrix (Fin m) (Fin m) K) := by
          simp only [smul_sub, Finset.sum_sub_distrib, smul_comm _ (2 * (m : K)),
            ← Finset.smul_sum]
          congr 1; rw [Finset.mul_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · simp [smul_smul, mul_comm]
          · intro j _ hji; simp [hji.symm]
          · intro h; exact absurd (Finset.mem_univ i) h
      _ = (2 * (m : K)) • A - (2 * A.trace) • (1 : Matrix (Fin m) (Fin m) K) := by
          rw [matrix_eq_sum_single A, Matrix.trace]; rfl
  simp only [map_sum, map_smul]
  rw [hsum, smul_sub, smul_smul, inv_mul_cancel₀ h2m, one_smul, smul_smul]
  congr 2; field_simp [hmK]

/-- For every `m ≠ 0` and field `K` of characteristic zero, `(sl (Fin m) K, [·,·], slCobracket K m)`
is a co-split Lie algebra (`[·,·] ∘ δ = id`). -/
theorem sl_isCoSplitLieAlgebra {m : ℕ} (hm : m ≠ 0) :
    let _ : LieCoalgebra K (sl (Fin m) K) := slLieCoalgebra K m
    IsCoSplitLieAlgebra K (sl (Fin m) K) := by
  dsimp only
  let _ : LieCoalgebra K (sl (Fin m) K) := slLieCoalgebra K m
  refine ⟨LinearMap.ext fun X ↦ Subtype.ext ?_⟩
  have hcomm :
      (sl (Fin m) K).incl.toLinearMap ∘ₗ bracketTensor K (sl (Fin m) K) =
        bracketTensor K (Matrix (Fin m) (Fin m) K) ∘ₗ
          TensorProduct.map (sl (Fin m) K).incl.toLinearMap (sl (Fin m) K).incl.toLinearMap :=
    TensorProduct.ext' fun a b ↦ by
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, bracketTensor_tmul,
        LieHom.coe_toLinearMap, LieSubalgebra.coe_incl]; rfl
  change ((sl (Fin m) K).incl.toLinearMap ∘ₗ bracketTensor K (sl (Fin m) K))
      (slCobracket K m X) = (X : Matrix (Fin m) (Fin m) K)
  rw [hcomm, LinearMap.comp_apply, map_incl_slCobracket, bracketTensor_glCobracket K hm,
    mem_sl_iff.mp X.2, mul_zero, zero_smul, sub_zero]

/-- For every `n : ℕ`, `(sl (Fin (n + 1)) ℂ, [·,·], slCobracket ℂ (n + 1))` is a co-split Lie
algebra over `ℂ`. -/
theorem slComplex_isCoSplitLieAlgebra (n : ℕ) :
    let _ : LieCoalgebra ℂ (sl (Fin (n + 1)) ℂ) := slLieCoalgebra ℂ (n + 1)
    IsCoSplitLieAlgebra ℂ (sl (Fin (n + 1)) ℂ) :=
  sl_isCoSplitLieAlgebra ℂ (Nat.succ_ne_zero n)

/-! ### Dual Lie Algebra, Killing Form, and Adjoint Representation -/

/-- The trace-duality linear isomorphism `B : (sl_m)* ≃ₗ[K] sl_m` for `m ≠ 0` in characteristic
zero, whose inverse `B⁻¹ : sl_m ≃ₗ[K] (sl_m)*` sends `X` to `Y ↦ tr(X * Y)`. -/
noncomputable def slDualEquiv {m : ℕ} (hm : m ≠ 0) :
    Module.Dual K (sl (Fin m) K) ≃ₗ[K] sl (Fin m) K :=
  ((traceBilinForm (Fin m) K).toDual
    (traceBilinForm_nondegenerate (Fin m) K
      (by
        rw [Fintype.card_fin]
        exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm)))).symm

theorem slDualEquiv_symm_apply {m : ℕ} (hm : m ≠ 0) (X Y : sl (Fin m) K) :
    (slDualEquiv K hm).symm X Y = ((X : Matrix (Fin m) (Fin m) K) * Y).trace := by
  change traceBilinForm (Fin m) K X Y = _
  exact traceBilinForm_apply (Fin m) K X Y

@[simp, grind =] theorem trace_slDualEquiv_mul {m : ℕ} (hm : m ≠ 0)
    (f : Module.Dual K (sl (Fin m) K)) (Y : sl (Fin m) K) :
    (((slDualEquiv K hm f : sl (Fin m) K) : Matrix (Fin m) (Fin m) K) * Y).trace = f Y := by
  rw [← slDualEquiv_symm_apply K hm (slDualEquiv K hm f) Y, LinearEquiv.symm_apply_apply]

private lemma slDualEquiv_symm_eq_comp_incl {m : ℕ} (hm : m ≠ 0) (Z : sl (Fin m) K) :
    (slDualEquiv K hm).symm Z =
      TauCeti.traceBilinForm K (Fin m) (Z : Matrix (Fin m) (Fin m) K) ∘ₗ
        (sl (Fin m) K).incl.toLinearMap := by
  ext W
  rw [slDualEquiv_symm_apply, LinearMap.comp_apply, LieHom.coe_toLinearMap,
    LieSubalgebra.coe_incl, TauCeti.traceBilinForm_apply]

/-- Explicit action `B(f_{i,j}) = E_{j,i}` of `slDualEquiv` on off-diagonal coordinate functionals
`f_{i,j}` (`i ≠ j`). -/
theorem slDualEquiv_slCoordFunctional_ne {m : ℕ} (hm : m ≠ 0) {i j : Fin m} (hij : i ≠ j) :
    slDualEquiv K hm (slCoordFunctional K m i j) = slSingle K m hij.symm := by
  apply (slDualEquiv K hm).symm.injective
  rw [LinearEquiv.symm_apply_apply]; ext Y
  rw [slDualEquiv_symm_apply, val_slSingle, slCoordFunctional_apply, trace_single_mul]

/-- Explicit action `B(f_{i,i} - f_{j,j}) = E_{i,i} - E_{j,j}` of `slDualEquiv` on diagonal
difference coordinate functionals. -/
theorem slDualEquiv_slCoordFunctional_diag {m : ℕ} (hm : m ≠ 0) (i j : Fin m) :
    slDualEquiv K hm (slCoordFunctional K m i i - slCoordFunctional K m j j) =
      slDiagDiff K m i j := by
  apply (slDualEquiv K hm).symm.injective
  rw [LinearEquiv.symm_apply_apply]; ext Y
  rw [slDualEquiv_symm_apply, val_slDiagDiff, LinearMap.sub_apply, slCoordFunctional_apply,
    slCoordFunctional_apply, Matrix.sub_mul, Matrix.trace_sub, trace_single_mul, trace_single_mul]

/-- For every `m ≠ 0` over a field `K` of characteristic zero, the dual Lie algebra
`((sl_m)*, -2m δ*)` is isomorphic to `sl_m` via `slDualEquiv K hm`. -/
noncomputable def slScaledDualLieEquiv {m : ℕ} (hm : m ≠ 0) :
    let _ : LieCoalgebra K (sl (Fin m) K) := slLieCoalgebra K m
    LieCoalgebra.ScaledDual K (sl (Fin m) K) (-(2 * (m : K))) ≃ₗ⁅K⁆ sl (Fin m) K :=
  let _ : LieCoalgebra K (sl (Fin m) K) := slLieCoalgebra K m
  { (LieCoalgebra.ScaledDual.toModuleDual K (sl (Fin m) K) (-(2 * (m : K)))).trans
      (slDualEquiv K hm) with
    map_lie' := by
      intro f g
      have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm
      have h2m : (2 * (m : K)) ≠ 0 := mul_ne_zero two_ne_zero hmK
      let U : sl (Fin m) K := slDualEquiv K hm f.ofDual
      let V : sl (Fin m) K := slDualEquiv K hm g.ofDual
      simp only [LinearEquiv.trans_apply, LieCoalgebra.ScaledDual.toModuleDual_apply,
        LinearEquiv.coe_toLinearMap, LinearMap.toFun_eq_coe]
      change slDualEquiv K hm ⁅f, g⁆.ofDual = ⁅U, V⁆
      apply (slDualEquiv K hm).symm.injective
      rw [LinearEquiv.symm_apply_apply]; ext X
      rw [slDualEquiv_symm_apply, LieCoalgebra.ScaledDual.ofDual_lie,
        LieCoalgebra.scaledDualBracket_apply]
      have hf : f.ofDual =
          TauCeti.traceBilinForm K (Fin m) (U : Matrix (Fin m) (Fin m) K) ∘ₗ
            (sl (Fin m) K).incl.toLinearMap := by
        rw [← slDualEquiv_symm_eq_comp_incl K hm U, LinearEquiv.symm_apply_apply]
      have hg : g.ofDual =
          TauCeti.traceBilinForm K (Fin m) (V : Matrix (Fin m) (Fin m) K) ∘ₗ
            (sl (Fin m) K).incl.toLinearMap := by
        rw [← slDualEquiv_symm_eq_comp_incl K hm V, LinearEquiv.symm_apply_apply]
      rw [hf, hg, ← TensorProduct.map_map, cobracket_slLieCoalgebra, map_incl_slCobracket,
        trace_pair_glCobracket]
      have hcancel : -(2 * (m : K)) * ((2 * (m : K))⁻¹ *
          (((V : Matrix (Fin m) (Fin m) K) * U - U * V) * X).trace) =
          -(((V : Matrix (Fin m) (Fin m) K) * U - U * V) * X).trace := by
        rw [← mul_assoc, neg_mul, mul_inv_cancel₀ h2m, neg_one_mul]
      rw [hcancel, ← Matrix.trace_neg, ← Matrix.neg_mul, neg_sub]; rfl }

@[simp, grind =] theorem slScaledDualLieEquiv_apply {m : ℕ} (hm : m ≠ 0)
    (f : LieCoalgebra.ScaledDual K (sl (Fin m) K) (-(2 * (m : K)))) :
    slScaledDualLieEquiv K hm f = slDualEquiv K hm f.ofDual := by
  change slDualEquiv K hm (LieCoalgebra.ScaledDual.toModuleDual K _ _ f) = _
  rw [LieCoalgebra.ScaledDual.toModuleDual_apply]

/-- The bilinear form `(x, y)_B = B⁻¹(x)(y) = tr(x y)` on `sl_m(K)` for `m ≠ 0`. -/
noncomputable def slFormB {m : ℕ} (hm : m ≠ 0) : LinearMap.BilinForm K (sl (Fin m) K) :=
  LinearMap.mk₂ K (fun x y ↦ (slDualEquiv K hm).symm x y)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

@[simp, grind =] theorem slFormB_apply {m : ℕ} (hm : m ≠ 0) (x y : sl (Fin m) K) :
    slFormB K hm x y = (slDualEquiv K hm).symm x y := by rfl

/-- `slFormB K hm` coincides identically with the trace bilinear form `traceBilinForm (Fin m) K`. -/
theorem slFormB_eq_traceBilinForm {m : ℕ} (hm : m ≠ 0) :
    slFormB K hm = traceBilinForm (Fin m) K :=
  LinearMap.ext₂ fun x y ↦ by rw [slFormB_apply, slDualEquiv_symm_apply, traceBilinForm_apply]

/-- The Killing form of `sl_m(K)` equals `(2 * m) • slFormB K hm` for every `m ≠ 0` in
characteristic zero. -/
theorem killingForm_eq_smul_slFormB {m : ℕ} (hm : m ≠ 0) :
    killingForm K (sl (Fin m) K) = (2 * (m : K)) • slFormB K hm := by
  rw [slFormB_eq_traceBilinForm, killingForm_eq_smul_traceBilinForm, Fintype.card_fin]

/-- For every `m ≠ 0` over a field `K` of characteristic zero, `slFormB K hm` is a nonzero scalar
multiple of `killingForm K (sl (Fin m) K)`. -/
theorem slFormB_eq_inv_smul_killingForm {m : ℕ} (hm : m ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ slFormB K hm = c • killingForm K (sl (Fin m) K) := by
  have h2m : (2 * (m : K)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hm)
  refine ⟨(2 * (m : K))⁻¹, inv_ne_zero h2m, ?_⟩
  rw [killingForm_eq_smul_slFormB K hm, smul_smul, inv_mul_cancel₀ h2m, one_smul]

/-- For every `m ≠ 0` over a field `K` of characteristic zero, the adjoint representation of
`sl_m(K)` factors as `ad = (2 * m) • η ∘ (id ⊗ B⁻¹) ∘ δ`. -/
theorem ad_eq_smul_tensorDualEndEquiv_comp_slCobracket {m : ℕ} (hm : m ≠ 0) :
    (LieAlgebra.ad K (sl (Fin m) K)).toLinearMap =
      (2 * (m : K)) •
        ((tensorDualEndEquiv K (sl (Fin m) K)).toLinearMap ∘ₗ
          ((slDualEquiv K hm).symm.toLinearMap.lTensor (sl (Fin m) K)) ∘ₗ
          slCobracket K m) := by
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have h2m : (2 * (m : K)) ≠ 0 := mul_ne_zero two_ne_zero hmK
  ext1 X; ext1 Y
  rw [← sub_eq_zero]
  refine (traceBilinForm_nondegenerate (Fin m) K
    (by rw [Fintype.card_fin]; exact isUnit_iff_ne_zero.mpr hmK)).2 _ fun Z ↦ ?_
  rw [map_sub, sub_eq_zero]
  have hlhs :
      traceBilinForm (Fin m) K Z ((LieAlgebra.ad K (sl (Fin m) K)).toLinearMap X Y) =
        ((Z : Matrix (Fin m) (Fin m) K) * ((X : Matrix (Fin m) (Fin m) K) * Y - Y * X)).trace := by
    rw [traceBilinForm_apply]; rfl
  have hpair_eta : ∀ t : sl (Fin m) K ⊗[K] sl (Fin m) K,
      traceBilinForm (Fin m) K Z
          (tensorDualEndEquiv K (sl (Fin m) K)
            (((slDualEquiv K hm).symm.toLinearMap.lTensor (sl (Fin m) K)) t) Y) =
        LinearMap.mul' K K (TensorProduct.map
          ((slDualEquiv K hm).symm Z) ((slDualEquiv K hm).symm Y) t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, tensorDualEndEquiv_tmul,
        map_smul, TensorProduct.map_tmul, LinearMap.mul'_apply, smul_eq_mul,
        slDualEquiv_symm_apply, traceBilinForm_apply]
      rw [Matrix.trace_mul_comm (b : Matrix (Fin m) (Fin m) K) (Y : Matrix (Fin m) (Fin m) K),
        mul_comm]
    | add t₁ t₂ h₁ h₂ => simp [map_add, h₁, h₂]
  rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, map_smul, smul_eq_mul, hpair_eta, hlhs,
    slDualEquiv_symm_eq_comp_incl K hm Z, slDualEquiv_symm_eq_comp_incl K hm Y,
    ← TensorProduct.map_map, map_incl_slCobracket, trace_pair_glCobracket, ← mul_assoc,
    mul_inv_cancel₀ h2m, one_mul]
  let Xm : Matrix (Fin m) (Fin m) K := X.1
  let Ym : Matrix (Fin m) (Fin m) K := Y.1
  let Zm : Matrix (Fin m) (Fin m) K := Z.1
  change (Zm * (Xm * Ym - Ym * Xm)).trace = ((Ym * Zm - Zm * Ym) * Xm).trace
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
  rw [← Matrix.mul_assoc Zm Xm Ym, Matrix.trace_mul_comm (Zm * Xm) Ym,
    ← Matrix.mul_assoc Zm Ym Xm, Matrix.mul_assoc Ym Zm Xm]

end TypeA

end LieAlgebra.SpecialLinear

end Papers.«arxiv_1008_2505»

end
