module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. De Loera, C. Hillar, P. N. Malkin, M.
   Omar, "Recognizing Graph Theoretic Properties with Polynomial Ideals", arXiv:1002.4435,
   https://arxiv.org/abs/1002.4435. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.SetPartitioning
public import PaperLib.Optimization.SumOfSquares.ThetaBody
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Papers.arxiv_1002_4435.Encodings

import PaperLib.RingTheory.Nullstellensatz.ZeroDimensional
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Graph Automorphism Polytopes, Quasi-Integrality, and Theta Exactness (Section 4, Part 1)

Formalization of `ejc.tex:795-891` from J. A. De Loera, C. Hillar, P. N. Malkin, and M. Omar,
*"Recognizing Graph Theoretic Properties with Polynomial Ideals"* (`arXiv:1002.4435v3`):

1. **Tinhofer polytope `P_G`, integer hull `IP_G`, compactness & exactness**: `tinhoferPolytope`,
   `tinhoferPolytope_bot_eq_doublyStochastic`, `tinhoferIntHull`, `IsCompactGraph`, `IsExactGraph`,
   `isCompactGraph_bot`, compactness and isomorphism transport, and
   `P_G ∩ intPoints (V × V) = zeroLocus ℝ (graphAutIdeal G)`.
2. **Set-partitioning presentation & quasi-integrality (Prop. 4.1, Eq. (30))**:
   `tinhoferSetPartitionMatrix`, `tinhoferPolytope_eq_setPartitioning`,
   `tinhoferPolytope_isQuasiIntegral` (via Trubin's theorem), and `integerSkeletonGraph`
   connectivity.
3. **Real radicality (`realradical`)**: `graphAutIdeal_comap_map_complex`,
   `vanishingIdeal_zeroLocus_graphAutIdeal`, and `graphAutIdeal_isReal`.
4. **Literal theta-body typo erratum (`ejc.tex:837`)**: `literalPaperThetaBody`,
   `literalPaperThetaBody_eq_zeroLocus`, and `literalPaperThetaBody_fails_theta_exact`.
5. **Compressed theorem & compact implies exact (`compressed`, `compactinsideexact` Part 1)**:
   `isThetaExact_one_iff_isTwoLevel_finite`, `isExactGraph_iff_isTwoLevel`,
   `isExactGraph_iff_of_iso`, `tinhoferAffineSubspace`, and `isCompactGraph_implies_isExactGraph`.

All declarations live in `namespace Papers.arxiv_1002_4435` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1002_4435

open MvPolynomial
open scoped Matrix

/-! ### 1. Tinhofer Polytope `P_G`, `IP_G`, Compact & Exact Graphs -/

section TinhoferPolytope

variable {V : Type*} [Fintype V]

/-- The Tinhofer polytope `P_G ⊆ (V × V) → ℝ` of doubly stochastic matrices commuting with the
adjacency matrix `G.adjMatrix ℝ`. -/
noncomputable def tinhoferPolytope (G : SimpleGraph V) [DecidableRel G.Adj] :
    Set ((V × V) → ℝ) :=
  {P | (Matrix.of (fun i j ↦ P (i, j)) * G.adjMatrix ℝ =
      G.adjMatrix ℝ * Matrix.of (fun i j ↦ P (i, j))) ∧
    (∀ j : V, ∑ i : V, P (i, j) = 1) ∧ (∀ i : V, ∑ j : V, P (i, j) = 1) ∧ (∀ i j : V, 0 ≤ P (i, j))}

/-- Definitional unfolding of `tinhoferPolytope`. -/
lemma tinhoferPolytope_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    tinhoferPolytope G = {P | (Matrix.of (fun i j ↦ P (i, j)) * G.adjMatrix ℝ =
        G.adjMatrix ℝ * Matrix.of (fun i j ↦ P (i, j))) ∧
      (∀ j : V, ∑ i : V, P (i, j) = 1) ∧ (∀ i : V, ∑ j : V, P (i, j) = 1) ∧
      (∀ i j : V, 0 ≤ P (i, j))} := by delta tinhoferPolytope; rfl

/-- Membership characterization for `tinhoferPolytope`. -/
@[simp, grind =]
lemma mem_tinhoferPolytope_iff {G : SimpleGraph V} [DecidableRel G.Adj] {P : (V × V) → ℝ} :
    P ∈ tinhoferPolytope G ↔ (Matrix.of (fun i j ↦ P (i, j)) * G.adjMatrix ℝ =
        G.adjMatrix ℝ * Matrix.of (fun i j ↦ P (i, j))) ∧
      (∀ j : V, ∑ i : V, P (i, j) = 1) ∧ (∀ i : V, ∑ j : V, P (i, j) = 1) ∧
      (∀ i j : V, 0 ≤ P (i, j)) := by delta tinhoferPolytope; rfl

/-- Characterization of `tinhoferPolytope G` as `doublyStochastic ℝ V` matrices commuting with
`G.adjMatrix ℝ`. -/
theorem mem_tinhoferPolytope_iff_doublyStochastic [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : (V × V) → ℝ} :
    P ∈ tinhoferPolytope G ↔
      Matrix.of (fun i j ↦ P (i, j)) ∈ doublyStochastic ℝ V ∧
        Matrix.of (fun i j ↦ P (i, j)) * G.adjMatrix ℝ =
          G.adjMatrix ℝ * Matrix.of (fun i j ↦ P (i, j)) := by
  rw [mem_tinhoferPolytope_iff, mem_doublyStochastic_iff_sum]
  exact ⟨fun ⟨hcomm, hcol, hrow, hnn⟩ ↦ ⟨⟨hnn, hrow, hcol⟩, hcomm⟩,
    fun ⟨⟨hnn, hrow, hcol⟩, hcomm⟩ ↦ ⟨hcomm, hcol, hrow, hnn⟩⟩

/-- **Birkhoff specialization (`ejc.tex:805`)**: For the edgeless graph `(⊥ : SimpleGraph V)`,
`tinhoferPolytope (⊥ : SimpleGraph V)` coincides with `doublyStochastic ℝ V`. -/
theorem tinhoferPolytope_bot_eq_doublyStochastic [DecidableEq V] (P : (V × V) → ℝ) :
    P ∈ tinhoferPolytope (⊥ : SimpleGraph V) ↔
      Matrix.of (fun i j ↦ P (i, j)) ∈ doublyStochastic ℝ V := by
  rw [mem_tinhoferPolytope_iff_doublyStochastic]
  have hadj : (⊥ : SimpleGraph V).adjMatrix ℝ = 0 := by
    ext i j; rw [SimpleGraph.adjMatrix_apply, Matrix.zero_apply]; simp
  simp [hadj]

/-- Every entry of a point in `tinhoferPolytope G` is nonnegative. -/
lemma tinhoferPolytope_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] {P : (V × V) → ℝ}
    (hP : P ∈ tinhoferPolytope G) (i j : V) : 0 ≤ P (i, j) :=
  (mem_tinhoferPolytope_iff.mp hP).2.2.2 i j

/-- Every entry of a point in `tinhoferPolytope G` is at most `1`. -/
lemma tinhoferPolytope_le_one {G : SimpleGraph V} [DecidableRel G.Adj] {P : (V × V) → ℝ}
    (hP : P ∈ tinhoferPolytope G) (i j : V) : P (i, j) ≤ 1 := by
  have hmem := mem_tinhoferPolytope_iff.mp hP
  have hle : P (i, j) ≤ ∑ k : V, P (i, k) :=
    Finset.single_le_sum (fun k _ ↦ hmem.2.2.2 i k) (Finset.mem_univ j)
  linarith [hmem.2.2.1 i]

/-- Every point of `tinhoferPolytope G` lies in the unit cube `[0, 1]^(V × V)`. -/
lemma tinhoferPolytope_subset_unitCube (G : SimpleGraph V) [DecidableRel G.Adj] :
    tinhoferPolytope G ⊆ {P : (V × V) → ℝ | ∀ p, 0 ≤ P p ∧ P p ≤ 1} := fun _ hP ⟨i, j⟩ ↦
  ⟨tinhoferPolytope_nonneg hP i j, tinhoferPolytope_le_one hP i j⟩

/-- `tinhoferPolytope G` is convex. -/
theorem convex_tinhoferPolytope (G : SimpleGraph V) [DecidableRel G.Adj] :
    Convex ℝ (tinhoferPolytope G) := by
  intro x hx y hy a b ha hb hab
  rw [mem_tinhoferPolytope_iff] at hx hy ⊢
  have hmat : Matrix.of (fun i j ↦ (a • x + b • y) (i, j)) =
      a • Matrix.of (fun i j ↦ x (i, j)) + b • Matrix.of (fun i j ↦ y (i, j)) := rfl
  refine ⟨?_, fun j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [hmat, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, hx.1, hy.1]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2.1 j, hy.2.1 j, mul_one, hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2.2.1 i, hy.2.2.1 i, mul_one, hab]
  · exact add_nonneg (mul_nonneg ha (hx.2.2.2 i j)) (mul_nonneg hb (hy.2.2.2 i j))

/-- `tinhoferPolytope G` is closed in `(V × V) → ℝ`. -/
theorem isClosed_tinhoferPolytope (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsClosed (tinhoferPolytope G) := by
  have heq : tinhoferPolytope G =
      (⋂ i : V, ⋂ j : V, {P : (V × V) → ℝ |
        (∑ k : V, P (i, k) * G.adjMatrix ℝ k j) = (∑ k : V, G.adjMatrix ℝ i k * P (k, j))}) ∩
      (⋂ j : V, {P : (V × V) → ℝ | ∑ i : V, P (i, j) = 1}) ∩
      (⋂ i : V, {P : (V × V) → ℝ | ∑ j : V, P (i, j) = 1}) ∩
      (⋂ p : V × V, {P : (V × V) → ℝ | 0 ≤ P p}) := by
    ext P; simp only [mem_tinhoferPolytope_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Prod.forall]
    refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨fun i j ↦ ?_, h2⟩, h3⟩, h4⟩,
      fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨Matrix.ext fun i j ↦ ?_, h2, h3, h4⟩⟩
    · simpa [Matrix.mul_apply] using congrArg (fun M : Matrix V V ℝ ↦ M i j) h1
    · simpa [Matrix.mul_apply] using h1 i j
  rw [heq]; refine (((IsClosed.inter ?_ ?_).inter ?_).inter ?_)
  · exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq
      (continuous_finsetSum _ fun k _ ↦ (continuous_apply (i, k)).mul continuous_const)
      (continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_apply (k, j)))
  · exact isClosed_iInter fun j ↦ isClosed_eq
      (continuous_finsetSum _ fun i _ ↦ continuous_apply (i, j)) continuous_const
  · exact isClosed_iInter fun i ↦ isClosed_eq
      (continuous_finsetSum _ fun j _ ↦ continuous_apply (i, j)) continuous_const
  · exact isClosed_iInter fun p ↦ isClosed_le continuous_const (continuous_apply p)

/-- `tinhoferPolytope G` is compact in `(V × V) → ℝ`. -/
theorem isCompact_tinhoferPolytope (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsCompact (tinhoferPolytope G) := by
  have hcube : IsCompact {P : (V × V) → ℝ | ∀ p, 0 ≤ P p ∧ P p ≤ 1} := by
    simpa [Set.pi, Set.mem_Icc] using
      isCompact_univ_pi (fun _ : V × V ↦ (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))
  exact hcube.of_isClosed_subset (isClosed_tinhoferPolytope G) (tinhoferPolytope_subset_unitCube G)

/-- The integer hull `IP_G := integerHull (tinhoferPolytope G)` of the Tinhofer polytope. -/
noncomputable def tinhoferIntHull (G : SimpleGraph V) [DecidableRel G.Adj] :
    Set ((V × V) → ℝ) :=
  integerHull (tinhoferPolytope G)

/-- Definitional unfolding of `tinhoferIntHull`. -/
lemma tinhoferIntHull_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    tinhoferIntHull G = integerHull (tinhoferPolytope G) := by
  delta tinhoferIntHull; rfl

/-- Explicit convex-hull formula for `tinhoferIntHull G`. -/
lemma tinhoferIntHull_eq_convexHull (G : SimpleGraph V) [DecidableRel G.Adj] :
    tinhoferIntHull G = convexHull ℝ (tinhoferPolytope G ∩ intPoints (V × V)) := by
  rw [tinhoferIntHull_def, integerHull_def]

/-- `tinhoferIntHull G` is contained in `tinhoferPolytope G`. -/
theorem tinhoferIntHull_subset_tinhoferPolytope (G : SimpleGraph V) [DecidableRel G.Adj] :
    tinhoferIntHull G ⊆ tinhoferPolytope G :=
  integerHull_subset_of_convex (convex_tinhoferPolytope G)

/-- `tinhoferIntHull G` is convex. -/
theorem convex_tinhoferIntHull (G : SimpleGraph V) [DecidableRel G.Adj] :
    Convex ℝ (tinhoferIntHull G) :=
  convex_integerHull (tinhoferPolytope G)

/-- The integer points of `tinhoferPolytope G` coincide with `zeroLocus ℝ (graphAutIdeal G)`. -/
theorem tinhoferPolytope_inter_intPoints_eq_zeroLocus (G : SimpleGraph V) [DecidableRel G.Adj] :
    tinhoferPolytope G ∩ intPoints (V × V) = MvPolynomial.zeroLocus ℝ (graphAutIdeal G) := by
  ext P
  rw [Set.mem_inter_iff, mem_tinhoferPolytope_iff, mem_zeroLocus_graphAutIdeal_iff,
    mem_intPoints_iff]
  constructor
  · rintro ⟨⟨hcomm, hcol, hrow, hnn⟩, hZ⟩
    refine ⟨hcomm, hcol, hrow, fun i j ↦ ?_⟩
    obtain ⟨z, hz⟩ := hZ (i, j)
    have h0 : (0 : ℤ) ≤ z := by exact_mod_cast (hz ▸ hnn i j : (0 : ℝ) ≤ (z : ℝ))
    have hle : P (i, j) ≤ 1 := tinhoferPolytope_le_one ⟨hcomm, hcol, hrow, hnn⟩ i j
    have h1 : z ≤ (1 : ℤ) := by exact_mod_cast (hz ▸ hle : (z : ℝ) ≤ 1)
    rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> [left; right] <;> simpa using hz.symm
  · rintro ⟨hcomm, hcol, hrow, hbin⟩
    refine ⟨⟨hcomm, hcol, hrow, fun i j ↦ ?_⟩, fun ⟨i, j⟩ ↦ ?_⟩
    · rcases hbin i j with h0 | h1 <;> linarith
    · rcases hbin i j with h0 | h1 <;> [exact ⟨0, by simp [h0]⟩; exact ⟨1, by simp [h1]⟩]

/-- `tinhoferIntHull G` equals the convex hull of `MvPolynomial.zeroLocus ℝ (graphAutIdeal G)`. -/
theorem tinhoferIntHull_eq_convexHull_zeroLocus (G : SimpleGraph V) [DecidableRel G.Adj] :
    tinhoferIntHull G = convexHull ℝ (MvPolynomial.zeroLocus ℝ (graphAutIdeal G)) := by
  rw [tinhoferIntHull_eq_convexHull, tinhoferPolytope_inter_intPoints_eq_zeroLocus]

/-- The real automorphism variety `MvPolynomial.zeroLocus ℝ (graphAutIdeal G)` is finite. -/
theorem finite_zeroLocus_graphAutIdeal (G : SimpleGraph V) [DecidableRel G.Adj] :
    (MvPolynomial.zeroLocus ℝ (graphAutIdeal G)).Finite := by
  classical
  have : Finite (G ≃g G) := DFunLike.finite _
  have : Finite (MvPolynomial.zeroLocus ℝ (graphAutIdeal G)) :=
    Finite.of_equiv (G ≃g G) (autG_encoding_prop G).symm
  exact Set.toFinite _

/-- A finite simple graph `G` is *compact* when its Tinhofer polytope coincides with its integer
hull (`P_G = IP_G`). -/
def IsCompactGraph (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  tinhoferPolytope G = tinhoferIntHull G

/-- Definitional unfolding of `IsCompactGraph`. -/
lemma isCompactGraph_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsCompactGraph G = (tinhoferPolytope G = tinhoferIntHull G) := by delta IsCompactGraph; rfl

/-- Characterization of `IsCompactGraph`. -/
@[simp, grind =]
lemma isCompactGraph_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsCompactGraph G ↔ tinhoferPolytope G = tinhoferIntHull G := by delta IsCompactGraph; rfl

/-- A finite simple graph `G` is *exact* when `graphAutIdeal G` is `TH_1`-exact. -/
def IsExactGraph (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  Optimization.SumOfSquares.IsThetaExact 1 (graphAutIdeal G)

/-- Definitional unfolding of `IsExactGraph`. -/
lemma isExactGraph_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsExactGraph G = Optimization.SumOfSquares.IsThetaExact 1 (graphAutIdeal G) := by
  delta IsExactGraph; rfl

/-- Characterization of `IsExactGraph`. -/
@[simp, grind =]
lemma isExactGraph_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsExactGraph G ↔ Optimization.SumOfSquares.IsThetaExact 1 (graphAutIdeal G) := by
  delta IsExactGraph; rfl

/-- An edgeless graph `(⊥ : SimpleGraph V)` is compact by Birkhoff's theorem. -/
theorem isCompactGraph_bot : IsCompactGraph (⊥ : SimpleGraph V) := by
  classical
  rw [isCompactGraph_iff]
  refine Set.Subset.antisymm ?_ (tinhoferIntHull_subset_tinhoferPolytope (⊥ : SimpleGraph V))
  intro P hP; rw [mem_tinhoferPolytope_iff_doublyStochastic] at hP
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hP.1
  rw [tinhoferIntHull_eq_convexHull_zeroLocus]
  let pt : Equiv.Perm V → ((V × V) → ℝ) := fun σ p ↦ σ.permMatrix ℝ p.1 p.2
  have hpt_mem : ∀ σ : Equiv.Perm V,
      pt σ ∈ MvPolynomial.zeroLocus ℝ (graphAutIdeal (⊥ : SimpleGraph V)) := fun σ ↦ by
    let φ : (⊥ : SimpleGraph V) ≃g (⊥ : SimpleGraph V) := ⟨σ, fun {_ _} ↦ Iff.rfl⟩
    have hmem := ((autG_encoding_prop (⊥ : SimpleGraph V)).symm φ).2
    convert hmem using 1; ext ⟨i, j⟩
    exact (autG_encoding_prop_symm_apply (⊥ : SimpleGraph V) φ i j).symm
  refine mem_convexHull_of_exists_fintype w pt hw_nn hw_sum hpt_mem ?_; ext ⟨i, j⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pt]
  have hij := congrArg (fun M : Matrix V V ℝ ↦ M i j) hw_eq
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] using hij

omit [Fintype V] in
/-- Linear/affine transport on `(V × V) → ℝ` induced by a graph isomorphism `e : G ≃g H`. -/
noncomputable def tinhoferEquivOfIso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : ((V × V) → ℝ) ≃ᵃ[ℝ] ((W × W) → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (Equiv.prodCongr e.symm.toEquiv e.symm.toEquiv)).toAffineEquiv

omit [Fintype V] in
@[simp]
lemma tinhoferEquivOfIso_apply {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (P : (V × V) → ℝ) (i j : W) :
    tinhoferEquivOfIso e P (i, j) = P (e.symm i, e.symm j) := by
  delta tinhoferEquivOfIso; rfl

omit [Fintype V] in
@[simp]
lemma tinhoferEquivOfIso_symm_apply {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (Q : (W × W) → ℝ) (i j : V) :
    (tinhoferEquivOfIso e).symm Q (i, j) = Q (e i, e j) := by
  have h := congrFun ((tinhoferEquivOfIso e).apply_symm_apply Q) (e i, e j)
  simpa [tinhoferEquivOfIso_apply] using h

/-- `tinhoferEquivOfIso e` maps `tinhoferPolytope G` onto `tinhoferPolytope H`. -/
theorem image_tinhoferPolytope_of_iso {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    tinhoferEquivOfIso e '' tinhoferPolytope G = tinhoferPolytope H := by
  have hmem_iff : ∀ P : (V × V) → ℝ,
      tinhoferEquivOfIso e P ∈ tinhoferPolytope H ↔ P ∈ tinhoferPolytope G := fun P ↦ by
    simp only [mem_tinhoferPolytope_iff, tinhoferEquivOfIso_apply]
    refine ⟨fun ⟨hcomm, hcol, hrow, hnn⟩ ↦ ⟨Matrix.ext fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_,
        fun i j ↦ ?_⟩,
      fun ⟨hcomm, hcol, hrow, hnn⟩ ↦ ⟨Matrix.ext fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_,
        fun i j ↦ ?_⟩⟩
    · have hij := congrArg (fun M : Matrix W W ℝ ↦ M (e i) (e j)) hcomm
      simp only [Matrix.mul_apply, Matrix.of_apply, SimpleGraph.adjMatrix_apply] at hij ⊢
      rw [← Equiv.sum_comp e.toEquiv, ← Equiv.sum_comp e.toEquiv] at hij
      simpa [e.map_rel_iff] using hij
    · simpa using (Equiv.sum_comp e.symm.toEquiv (fun x ↦ P (x, j))).symm.trans
        (by simpa using hcol (e j))
    · simpa using (Equiv.sum_comp e.symm.toEquiv (fun y ↦ P (i, y))).symm.trans
        (by simpa using hrow (e i))
    · simpa using hnn (e i) (e j)
    · have hij := congrArg (fun M : Matrix V V ℝ ↦ M (e.symm i) (e.symm j)) hcomm
      simp only [Matrix.mul_apply, Matrix.of_apply, SimpleGraph.adjMatrix_apply] at hij ⊢
      rw [← Equiv.sum_comp e.symm.toEquiv, ← Equiv.sum_comp e.symm.toEquiv] at hij
      simpa [e.symm.map_rel_iff] using hij
    · exact (Equiv.sum_comp e.symm.toEquiv (fun x ↦ P (x, e.symm j))).trans (hcol (e.symm j))
    · exact (Equiv.sum_comp e.symm.toEquiv (fun y ↦ P (e.symm i, y))).trans (hrow (e.symm i))
    · exact hnn (e.symm i) (e.symm j)
  ext Q
  exact ⟨fun ⟨P, hP, hPQ⟩ ↦ hPQ ▸ (hmem_iff P).mpr hP,
    fun hQ ↦ ⟨(tinhoferEquivOfIso e).symm Q, (hmem_iff _).mp (by simpa using hQ), by simp⟩⟩

/-- `tinhoferEquivOfIso e` maps `zeroLocus ℝ (graphAutIdeal G)` onto
`zeroLocus ℝ (graphAutIdeal H)`. -/
theorem image_zeroLocus_graphAutIdeal_of_iso {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    tinhoferEquivOfIso e '' MvPolynomial.zeroLocus ℝ (graphAutIdeal G) =
      MvPolynomial.zeroLocus ℝ (graphAutIdeal H) := by
  ext Q
  constructor
  · rintro ⟨P, hP, rfl⟩
    rw [← tinhoferPolytope_inter_intPoints_eq_zeroLocus] at hP ⊢
    refine ⟨(image_tinhoferPolytope_of_iso e).subset ⟨P, hP.1, rfl⟩, ?_⟩
    rw [mem_intPoints_iff]
    rintro ⟨i, j⟩
    exact (mem_intPoints_iff.mp hP.2) (e.symm i, e.symm j)
  · intro hQ
    refine ⟨(tinhoferEquivOfIso e).symm Q, ?_, by simp⟩
    rw [← tinhoferPolytope_inter_intPoints_eq_zeroLocus] at hQ ⊢
    have hmem : (tinhoferEquivOfIso e).symm Q ∈ tinhoferPolytope G := by
      obtain ⟨P, hP, hPQ⟩ := (image_tinhoferPolytope_of_iso e).symm.subset hQ.1
      have hP' : P = (tinhoferEquivOfIso e).symm Q :=
        (tinhoferEquivOfIso e).injective (by simpa using hPQ)
      exact hP' ▸ hP
    refine ⟨hmem, ?_⟩
    rw [mem_intPoints_iff]
    rintro ⟨i, j⟩
    exact (mem_intPoints_iff.mp hQ.2) (e i, e j)

/-- Graph compactness is invariant under graph isomorphism. -/
theorem isCompactGraph_iff_of_iso {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    IsCompactGraph G ↔ IsCompactGraph H := by
  rw [isCompactGraph_iff, isCompactGraph_iff, tinhoferIntHull_eq_convexHull_zeroLocus,
    tinhoferIntHull_eq_convexHull_zeroLocus, ← image_tinhoferPolytope_of_iso e,
    ← image_zeroLocus_graphAutIdeal_of_iso e]
  have himg : convexHull ℝ (tinhoferEquivOfIso e '' MvPolynomial.zeroLocus ℝ (graphAutIdeal G)) =
      tinhoferEquivOfIso e '' convexHull ℝ (MvPolynomial.zeroLocus ℝ (graphAutIdeal G)) := by
    simpa [AffineEquiv.coe_toAffineMap] using
      ((tinhoferEquivOfIso e).toAffineMap.image_convexHull
        (MvPolynomial.zeroLocus ℝ (graphAutIdeal G))).symm
  rw [himg]
  exact (tinhoferEquivOfIso e).injective.image_injective.eq_iff.symm

end TinhoferPolytope

/-! ### 2. Set-Partitioning Presentation and Quasi-Integrality of `P_G` -/

section QuasiIntegrality

variable {V : Type*} [Fintype V]

/-- The `0/1` set-partitioning constraint matrix for `tinhoferPolytope G`, indexed by Eq. (30),
column sums, and row sums. -/
noncomputable def tinhoferSetPartitionMatrix [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Matrix ((V × V) ⊕ V ⊕ V) (V × V) ℝ :=
  Matrix.of fun r c ↦
    match r with
    | Sum.inl (i, j) =>
      if (c.1 = i ∧ G.Adj j c.2) ∨ (c.2 = j ∧ ¬ G.Adj i c.1) then 1 else 0
    | Sum.inr (Sum.inl j) => if c.2 = j then 1 else 0
    | Sum.inr (Sum.inr i) => if c.1 = i then 1 else 0

omit [Fintype V] in
/-- Every entry of `tinhoferSetPartitionMatrix G` is `0` or `1`. -/
theorem tinhoferSetPartitionMatrix_zero_or_one [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : (V × V) ⊕ V ⊕ V) (c : V × V) :
    tinhoferSetPartitionMatrix G r c = 0 ∨ tinhoferSetPartitionMatrix G r c = 1 := by
  rcases r with ⟨i, j⟩ | j | i <;>
    simp only [tinhoferSetPartitionMatrix, Matrix.of_apply] <;> split_ifs <;> simp

/-- **Eq. (30) (`newProp41eqs`)**: `tinhoferPolytope G` coincides with the standard-form
`0/1` set-partitioning polyhedron `(tinhoferSetPartitionMatrix G).standardPolyhedron (fun _ ↦ 1)`.
-/
theorem tinhoferPolytope_eq_setPartitioning [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    tinhoferPolytope G =
      (tinhoferSetPartitionMatrix G).standardPolyhedron (fun _ ↦ (1 : ℝ)) := by
  ext P
  rw [mem_tinhoferPolytope_iff, Matrix.mem_standardPolyhedron_iff, funext_iff, Pi.le_def]
  have hcol_row : ∀ j : V,
      ((tinhoferSetPartitionMatrix G *ᵥ P) (Sum.inr (Sum.inl j)) = 1 ↔
        ∑ i : V, P (i, j) = 1) := fun j ↦ by
    simp only [Matrix.mulVec, dotProduct, tinhoferSetPartitionMatrix, Matrix.of_apply,
      Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  have hrow_row : ∀ i : V,
      ((tinhoferSetPartitionMatrix G *ᵥ P) (Sum.inr (Sum.inr i)) = 1 ↔
        ∑ j : V, P (i, j) = 1) := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, tinhoferSetPartitionMatrix, Matrix.of_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have heq9 (i j : V) :
      (tinhoferSetPartitionMatrix G *ᵥ P) (Sum.inl (i, j)) =
        (Matrix.of (fun r c ↦ P (r, c)) * G.adjMatrix ℝ) i j -
          (G.adjMatrix ℝ * Matrix.of (fun r c ↦ P (r, c))) i j + ∑ a : V, P (a, j) := by
    simp only [Matrix.mulVec, dotProduct, tinhoferSetPartitionMatrix, Matrix.of_apply,
      Matrix.mul_apply, SimpleGraph.adjMatrix_apply, Fintype.sum_prod_type]
    have hsplit : ∀ a b : V,
        (if (a = i ∧ G.Adj j b) ∨ (b = j ∧ ¬ G.Adj i a) then (1 : ℝ) else 0) * P (a, b) =
          (if a = i ∧ G.Adj j b then P (a, b) else 0) +
            (if b = j ∧ ¬ G.Adj i a then P (a, b) else 0) := fun a b ↦ by
      by_cases h1 : a = i ∧ G.Adj j b <;> by_cases h2 : b = j ∧ ¬ G.Adj i a
      · exfalso; exact G.irrefl (h2.1 ▸ h1.2)
      · by_cases hb : b = j
        · exfalso; exact G.irrefl (hb ▸ h1.2)
        · simp [h1, hb]
      · simp [h2]
      · simp [h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hsum1 :
        ∑ a : V, ∑ b : V, (if a = i ∧ G.Adj j b then P (a, b) else 0) =
          ∑ b : V, P (i, b) * if G.Adj b j then 1 else 0 := by
      have hterm : ∀ a b : V,
          (if a = i ∧ G.Adj j b then P (a, b) else 0) =
            if a = i then (if G.Adj j b then P (i, b) else 0) else 0 := fun a b ↦ by
        by_cases ha : a = i <;> simp [ha]
      rw [Finset.sum_comm]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [G.adj_comm]; split_ifs <;> simp
    have hsum2 :
        (∑ a : V, ∑ b : V, (if b = j ∧ ¬ G.Adj i a then P (a, b) else 0)) +
            (∑ a : V, (if G.Adj i a then (1 : ℝ) else 0) * P (a, j)) =
          ∑ a : V, P (a, j) := by
      have hterm : ∀ a b : V,
          (if b = j ∧ ¬ G.Adj i a then P (a, b) else 0) =
            if b = j then (if ¬ G.Adj i a then P (a, j) else 0) else 0 := fun a b ↦ by
        by_cases hb : b = j <;> simp [hb]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hadj : G.Adj i a <;> simp [hadj]
    linarith
  constructor
  · rintro ⟨hcomm, hcol, hrow, hnn⟩
    refine ⟨fun r ↦ ?_, fun ⟨a, b⟩ ↦ hnn a b⟩
    rcases r with ⟨i, j⟩ | j | i
    · rw [heq9 i j, hcomm, sub_self, zero_add, hcol j]
    · exact (hcol_row j).mpr (hcol j)
    · exact (hrow_row i).mpr (hrow i)
  · rintro ⟨hsys, hnn⟩
    have hcol : ∀ j : V, ∑ i : V, P (i, j) = 1 :=
      fun j ↦ (hcol_row j).mp (hsys (Sum.inr (Sum.inl j)))
    have hrow : ∀ i : V, ∑ j : V, P (i, j) = 1 :=
      fun i ↦ (hrow_row i).mp (hsys (Sum.inr (Sum.inr i)))
    refine ⟨Matrix.ext fun i j ↦ ?_, hcol, hrow, fun i j ↦ hnn (i, j)⟩
    have hij := hsys (Sum.inl (i, j))
    rw [heq9 i j, hcol j] at hij
    linarith

/-- **Proposition 4.1 (`ejc.tex:807-824`)**: For every finite simple graph `G`, the Tinhofer
polytope `tinhoferPolytope G` is quasi-integral. -/
theorem tinhoferPolytope_isQuasiIntegral (G : SimpleGraph V) [DecidableRel G.Adj] :
    Optimization.IsQuasiIntegral (tinhoferPolytope G) := by
  classical
  rw [tinhoferPolytope_eq_setPartitioning]
  exact Matrix.isQuasiIntegral_setPartitioning (tinhoferSetPartitionMatrix G)
    (tinhoferSetPartitionMatrix_zero_or_one G)

/-- For every finite simple graph `G`, the integer 1-skeleton graph of `tinhoferPolytope G` is
connected (containing the identity permutation matrix as a base vertex). -/
theorem tinhoferPolytope_integerSkeletonGraph_connected (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Optimization.integerSkeletonGraph (tinhoferPolytope G)).Connected := by
  classical
  refine (tinhoferPolytope_isQuasiIntegral G).connected ?_
  let idVec : (V × V) → ℝ := fun p ↦ if p.1 = p.2 then 1 else 0
  have hid_mem : idVec ∈ tinhoferPolytope G := by
    rw [mem_tinhoferPolytope_iff]
    have hmat : Matrix.of (fun i j ↦ idVec (i, j)) = 1 := by
      ext i j; simp [idVec, Matrix.one_apply]
    refine ⟨by rw [hmat, one_mul, mul_one], fun j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
    · simp [idVec]
    · simp [idVec]
    · dsimp only [idVec]; split_ifs <;> norm_num
  rw [tinhoferPolytope_eq_setPartitioning] at hid_mem ⊢
  refine ⟨idVec, Matrix.binary_mem_setPartitioning_mem_extremePoints
    (tinhoferSetPartitionMatrix_zero_or_one G) hid_mem
    (fun p ↦ by dsimp only [idVec]; split_ifs <;> simp) fun ⟨i, j⟩ hp ↦ ?_⟩
  have hij : i = j := by by_contra hne; simp [idVec, hne] at hp
  exact ⟨Sum.inr (Sum.inr i), by simp [tinhoferSetPartitionMatrix, hij]⟩

end QuasiIntegrality

/-! ### 3. Real Radicality of `graphAutIdeal` (`realradical`) -/

section RealRadical

variable {V : Type*} [Fintype V]

private noncomputable def complexReProjFun {σ : Type*} (q : MvPolynomial σ ℂ) :
    MvPolynomial σ ℝ :=
  ∑ e ∈ q.support, monomial e (q.coeff e).re

private lemma complexReProjFun_coeff {σ : Type*} (q : MvPolynomial σ ℂ) (e : σ →₀ ℕ) :
    (complexReProjFun q).coeff e = (q.coeff e).re := by
  classical
  simp only [complexReProjFun, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with he
  · rfl
  · simp [notMem_support_iff.mp he]

private noncomputable def complexReProj {σ : Type*} :
    MvPolynomial σ ℂ →ₗ[ℝ] MvPolynomial σ ℝ where
  toFun := complexReProjFun
  map_add' q₁ q₂ := by
    ext e
    simp only [complexReProjFun_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Complex.add_re]
  map_smul' r q := by
    ext e
    simp only [complexReProjFun_coeff, coeff_smul, Complex.real_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply]

private lemma complexReProj_coeff {σ : Type*} (q : MvPolynomial σ ℂ) (e : σ →₀ ℕ) :
    (complexReProj q).coeff e = (q.coeff e).re :=
  complexReProjFun_coeff q e

private lemma complexReProj_map {σ : Type*} (g : MvPolynomial σ ℝ) :
    complexReProj (MvPolynomial.map (algebraMap ℝ ℂ) g) = g := by
  ext e; rw [complexReProj_coeff, coeff_map]; exact Complex.ofReal_re _

private lemma complexReProj_C_mul_map {σ : Type*} (c : ℂ) (g : MvPolynomial σ ℝ) :
    complexReProj (C c * MvPolynomial.map (algebraMap ℝ ℂ) g) = C c.re * g := by
  ext e
  rw [complexReProj_coeff, coeff_C_mul, coeff_map, coeff_C_mul]
  change (c * ((g.coeff e : ℝ) : ℂ)).re = c.re * g.coeff e; simp

/-- Contraction of the complexification `J_G := (graphAutIdeal G).map (map (algebraMap ℝ ℂ))` back
to `ℝ[P_{i,j}]` recovers `graphAutIdeal G`. -/
theorem graphAutIdeal_comap_map_complex (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((graphAutIdeal G).map (MvPolynomial.map (algebraMap ℝ ℂ))).comap
        (MvPolynomial.map (algebraMap ℝ ℂ)) = graphAutIdeal G := by
  classical
  let ι : MvPolynomial (V × V) ℝ →+* MvPolynomial (V × V) ℂ := MvPolynomial.map (algebraMap ℝ ℂ)
  refine le_antisymm ?_ Ideal.le_comap_map
  have hmem : ∀ x ∈ (graphAutIdeal G).map ι,
      ∀ a : MvPolynomial (V × V) ℂ, complexReProj (a * x) ∈ graphAutIdeal G := by
    intro x hx
    refine Submodule.span_induction (M := MvPolynomial (V × V) ℂ)
      (p := fun x _ ↦ ∀ a : MvPolynomial (V × V) ℂ, complexReProj (a * x) ∈ graphAutIdeal G)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨g, hg, rfl⟩ a
      have ha : a = ∑ e ∈ a.support, C (a.coeff e) * monomial e 1 := by
        conv_lhs => rw [a.as_sum]
        exact Finset.sum_congr rfl fun e _ ↦ by rw [C_mul_monomial, mul_one]
      have hprod : a * ι g = ∑ e ∈ a.support, C (a.coeff e) * ι (monomial e 1 * g) := by
        conv_lhs => rw [ha, Finset.sum_mul]
        exact Finset.sum_congr rfl fun e _ ↦ by
          rw [mul_assoc, map_mul, map_monomial, RingHom.map_one]
      rw [hprod, map_sum]
      refine (graphAutIdeal G).sum_mem fun e _ ↦ ?_
      rw [complexReProj_C_mul_map]
      exact (graphAutIdeal G).mul_mem_left _ ((graphAutIdeal G).mul_mem_left _ hg)
    · intro a; rw [mul_zero, map_zero]; exact (graphAutIdeal G).zero_mem
    · intro x y _ _ ihx ihy a
      rw [mul_add, map_add]; exact (graphAutIdeal G).add_mem (ihx a) (ihy a)
    · intro b x _ ihx a; rw [smul_eq_mul, ← mul_assoc]; exact ihx (a * b)
  intro f hf; simpa only [one_mul, ι, complexReProj_map] using hmem _ hf 1

/-- **Lemma `realradical` (`ejc.tex:848-853`, vanishing ideal step)**: `graphAutIdeal G` equals the
vanishing ideal `MvPolynomial.vanishingIdeal ℝ (MvPolynomial.zeroLocus ℝ (graphAutIdeal G))`. -/
theorem vanishingIdeal_zeroLocus_graphAutIdeal (G : SimpleGraph V) [DecidableRel G.Adj] :
    MvPolynomial.vanishingIdeal ℝ (MvPolynomial.zeroLocus ℝ (graphAutIdeal G)) =
      graphAutIdeal G := by
  classical
  refine le_antisymm ?_ (MvPolynomial.le_vanishingIdeal_zeroLocus _)
  let ι : MvPolynomial (V × V) ℝ →+* MvPolynomial (V × V) ℂ := MvPolynomial.map (algebraMap ℝ ℂ)
  let J : Ideal (MvPolynomial (V × V) ℂ) := (graphAutIdeal G).map ι
  have hJ_split : ∀ p : V × V,
      ∃ S : Finset ℂ, (∏ c ∈ S, (X p - C c)) ∈ J := fun ⟨i, j⟩ ↦ by
    refine ⟨{0, 1}, ?_⟩
    rw [Finset.prod_pair (zero_ne_one : (0 : ℂ) ≠ 1)]
    have hbin : X (i, j) ^ 2 - X (i, j) ∈ graphAutIdeal G := by
      rw [graphAutIdeal_def]; exact Ideal.subset_span (.inr ⟨i, j, rfl⟩)
    have hmap : ι (X (i, j) ^ 2 - X (i, j)) = (X (i, j) - C (0 : ℂ)) * (X (i, j) - C 1) := by
      simp only [ι, map_sub, map_pow, map_X, map_zero, map_one, sub_zero]; ring
    exact hmap ▸ Ideal.mem_map_of_mem ι hbin
  have hJ_van : MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ J) = J :=
    Ideal.vanishingIdeal_zeroLocus_eq_self_of_forall_prod_X_sub_C_mem J hJ_split
  have hev (x : V × V → ℝ) (g : MvPolynomial (V × V) ℝ) :
      aeval (Complex.ofReal ∘ x) (ι g) = Complex.ofReal (eval x g) := by
    change eval₂ (algebraMap ℂ ℂ) (fun i ↦ algebraMap ℝ ℂ (x i))
        (MvPolynomial.map (algebraMap ℝ ℂ) g) = (algebraMap ℝ ℂ) (eval₂ (RingHom.id ℝ) x g)
    rw [eval₂_map, Algebra.algebraMap_self, RingHom.id_comp]
    exact (hom_eval₂ g (RingHom.id ℝ) (algebraMap ℝ ℂ) x).symm
  have hloc_real : ∀ z ∈ MvPolynomial.zeroLocus ℂ J,
      ∃ x ∈ MvPolynomial.zeroLocus ℝ (graphAutIdeal G), z = Complex.ofReal ∘ x := by
    intro z hz
    have hz_bin : ∀ i j : V, z (i, j) = 0 ∨ z (i, j) = 1 := fun i j ↦ by
      have hmem : ι (X (i, j) ^ 2 - X (i, j)) ∈ J :=
        Ideal.mem_map_of_mem ι <| by
          rw [graphAutIdeal_def]
          exact Ideal.subset_span (.inr ⟨i, j, rfl⟩)
      have h0 := hz _ hmem
      simp only [ι, map_sub, map_pow, map_X, aeval_X] at h0
      have hfac : z (i, j) * (z (i, j) - 1) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp hfac with hz0 | hz1
      · exact .inl hz0
      · exact .inr (sub_eq_zero.mp hz1)
    let x : V × V → ℝ := fun p ↦ (z p).re
    have hzx : z = Complex.ofReal ∘ x := funext fun ⟨i, j⟩ ↦ by
      rcases hz_bin i j with h0 | h1 <;> [simp [x, h0]; simp [x, h1]]
    refine ⟨x, fun g hg ↦ ?_, hzx⟩
    have h0 : Complex.ofReal (eval x g) = 0 := by
      rw [← hev x g, ← hzx]
      exact hz _ (Ideal.mem_map_of_mem ι hg)
    simpa [aeval_eq_eval] using Complex.ofReal_injective h0
  intro f hf
  have hif : ι f ∈ MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ J) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hloc_real z hz
    have hfx : eval x f = 0 := by simpa [aeval_eq_eval] using hf x hx
    rw [hev x f, hfx, Complex.ofReal_zero]
  rw [hJ_van] at hif; rwa [← graphAutIdeal_comap_map_complex G]

/-- **Lemma `realradical` (`ejc.tex:848-853`)**: The automorphism ideal `graphAutIdeal G` is
real radical (`(graphAutIdeal G).IsReal`). -/
theorem graphAutIdeal_isReal (G : SimpleGraph V) [DecidableRel G.Adj] :
    (graphAutIdeal G).IsReal := by
  intro a s hs has
  rw [← vanishingIdeal_zeroLocus_graphAutIdeal G]
  intro x hx
  have h0 : eval x (a ^ 2 + s) = 0 := by simpa only [aeval_eq_eval] using hx _ has
  have hs_nn : 0 ≤ eval x s := MvPolynomial.isSumSq_eval_nonneg hs x
  rw [map_add, map_pow] at h0
  have ha0 : eval x a = 0 := by nlinarith [sq_nonneg (eval x a)]
  simpa only [aeval_eq_eval] using ha0

end RealRadical

/-! ### 4. Literal Theta-Body Definition Typo Erratum (`ejc.tex:836-838`) -/

section ThetaBodyLiteralErratum

/-- Literal reading of the typo in `ejc.tex:837` ("nonnegative on each `f ∈ I` that is `k`-sos
mod `I`"), omitting the requirement `f.totalDegree ≤ 1`. -/
def literalPaperThetaBody {σ : Type*} (k : ℕ) (I : Ideal (MvPolynomial σ ℝ)) :
    Set (σ → ℝ) :=
  {x | ∀ f ∈ I, Optimization.SumOfSquares.IsKSosMod k I f → 0 ≤ MvPolynomial.eval x f}

/-- Definitional unfolding of `literalPaperThetaBody`. -/
lemma literalPaperThetaBody_def {σ : Type*} (k : ℕ) (I : Ideal (MvPolynomial σ ℝ)) :
    literalPaperThetaBody k I =
      {x | ∀ f ∈ I, Optimization.SumOfSquares.IsKSosMod k I f → 0 ≤ MvPolynomial.eval x f} := by
  delta literalPaperThetaBody; rfl

/-- Membership characterization for `literalPaperThetaBody`. -/
@[simp, grind =]
lemma mem_literalPaperThetaBody_iff {σ : Type*} {k : ℕ} {I : Ideal (MvPolynomial σ ℝ)}
    {x : σ → ℝ} :
    x ∈ literalPaperThetaBody k I ↔
      ∀ f ∈ I, Optimization.SumOfSquares.IsKSosMod k I f → 0 ≤ MvPolynomial.eval x f := by
  delta literalPaperThetaBody; rfl

/-- For every ideal `I` and relaxation order `k`, `literalPaperThetaBody k I` collapses to
`MvPolynomial.zeroLocus ℝ I`. -/
theorem literalPaperThetaBody_eq_zeroLocus {σ : Type*} (k : ℕ)
    (I : Ideal (MvPolynomial σ ℝ)) :
    literalPaperThetaBody k I = MvPolynomial.zeroLocus ℝ I := by
  ext x; rw [mem_literalPaperThetaBody_iff, MvPolynomial.mem_zeroLocus_iff]
  refine ⟨fun hx f hf ↦ ?_, fun hx f hf _ ↦ by
    have h0 := hx f hf; simp only [aeval_eq_eval] at h0; exact h0.ge⟩
  have hpos := hx f hf (Optimization.SumOfSquares.IsKSosMod.of_mem_ideal hf)
  have hneg := hx (-f) (I.neg_mem hf)
    (Optimization.SumOfSquares.IsKSosMod.of_mem_ideal (I.neg_mem hf))
  rw [map_neg] at hneg
  simpa only [aeval_eq_eval] using le_antisymm (by linarith) hpos

/-- **Erratum witness for `ejc.tex:837`**: on `I := Ideal.span {X (0 : Fin 1) ^ 2 - X 0}`,
the midpoint `1/2` lies in `convexHull ℝ (zeroLocus ℝ I)` yet outside `literalPaperThetaBody 1 I`.
-/
theorem literalPaperThetaBody_fails_theta_exact :
    let I : Ideal (MvPolynomial (Fin 1) ℝ) := Ideal.span {X 0 ^ 2 - X 0}
    let mid : Fin 1 → ℝ := fun _ ↦ (2 : ℝ)⁻¹
    mid ∈ convexHull ℝ (MvPolynomial.zeroLocus ℝ I) ∧
      mid ∉ literalPaperThetaBody 1 I ∧
      literalPaperThetaBody 1 I ≠ closure (convexHull ℝ (MvPolynomial.zeroLocus ℝ I)) := by
  intro I mid
  have h0 : (0 : Fin 1 → ℝ) ∈ MvPolynomial.zeroLocus ℝ I := by
    rw [MvPolynomial.zeroLocus_span]; rintro p rfl; simp
  have h1 : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ MvPolynomial.zeroLocus ℝ I := by
    rw [MvPolynomial.zeroLocus_span]; rintro p rfl; simp
  have hmid_conv : mid ∈ convexHull ℝ (MvPolynomial.zeroLocus ℝ I) := by
    refine mem_convexHull_of_exists_fintype ![2⁻¹, 2⁻¹]
      (![(0 : Fin 1 → ℝ), fun _ ↦ 1]) (fun i ↦ by fin_cases i <;> norm_num)
      (by simp [Fin.sum_univ_two]; norm_num)
      (fun i ↦ by fin_cases i <;> [exact h0; exact h1]) ?_
    ext i; simp [Fin.sum_univ_two, mid]
  have hmid_not : mid ∉ literalPaperThetaBody 1 I := by
    rw [literalPaperThetaBody_eq_zeroLocus, MvPolynomial.zeroLocus_span]
    intro hmem
    have hval := hmem (X (0 : Fin 1) ^ 2 - X 0) rfl
    simp only [map_sub, map_pow, aeval_X, mid] at hval; norm_num at hval
  refine ⟨hmid_conv, hmid_not, fun heq ↦ hmid_not ?_⟩
  rw [heq]; exact subset_closure hmid_conv

end ThetaBodyLiteralErratum

/-! ### 5. Compressed Characterization and Compact Implies Exact -/

section CompressedAndPartOne

/-- **Theorem `compressed` (`ejc.tex:868-870`)**: A finite real variety `zeroLocus ℝ I`
(for a real radical ideal `I`) is `TH_1`-exact if and only if it is `2`-level. -/
theorem isThetaExact_one_iff_isTwoLevel_finite {σ : Type*} [Finite σ]
    {I : Ideal (MvPolynomial σ ℝ)} (hI : I.IsReal)
    (hfin : (MvPolynomial.zeroLocus ℝ I).Finite) :
    Optimization.SumOfSquares.IsThetaExact 1 I ↔
      Optimization.SumOfSquares.IsTwoLevel (MvPolynomial.zeroLocus ℝ I) :=
  Optimization.SumOfSquares.isThetaExact_one_iff_isTwoLevel hI hfin

variable {V : Type*} [Fintype V]

/-- **Theorem `compressed` (`ejc.tex:868-870`) specialized to `graphAutIdeal G`**:
a finite simple graph `G` is exact (`IsExactGraph G`) if and only if its automorphism variety
`MvPolynomial.zeroLocus ℝ (graphAutIdeal G)` is 2-level. -/
theorem isExactGraph_iff_isTwoLevel (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsExactGraph G ↔
      Optimization.SumOfSquares.IsTwoLevel (MvPolynomial.zeroLocus ℝ (graphAutIdeal G)) :=
  Optimization.SumOfSquares.isThetaExact_one_iff_isTwoLevel
    (graphAutIdeal_isReal G) (finite_zeroLocus_graphAutIdeal G)

/-- Graph exactness is invariant under graph isomorphism. -/
theorem isExactGraph_iff_of_iso {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    IsExactGraph G ↔ IsExactGraph H := by
  rw [isExactGraph_iff_isTwoLevel, isExactGraph_iff_isTwoLevel,
    ← image_zeroLocus_graphAutIdeal_of_iso e]
  refine ⟨fun h ↦ h.of_affineEquiv (tinhoferEquivOfIso e), fun h ↦ ?_⟩
  have h' := h.of_affineEquiv (tinhoferEquivOfIso e).symm
  have himg : (tinhoferEquivOfIso e).symm ''
      (tinhoferEquivOfIso e '' MvPolynomial.zeroLocus ℝ (graphAutIdeal G)) =
      MvPolynomial.zeroLocus ℝ (graphAutIdeal G) := by
    ext P
    exact ⟨by rintro ⟨Q, ⟨R, hR, rfl⟩, rfl⟩; simpa using hR,
      fun hP ↦ ⟨tinhoferEquivOfIso e P, ⟨P, hP, rfl⟩, by simp⟩⟩
  exact himg ▸ h'

/-- The affine subspace cutting out `P A_G = A_G P`, column sums `1`, and row sums `1`. -/
noncomputable def tinhoferAffineSubspace (G : SimpleGraph V) [DecidableRel G.Adj] :
    AffineSubspace ℝ ((V × V) → ℝ) where
  carrier := {P |
    (Matrix.of (fun i j ↦ P (i, j)) * G.adjMatrix ℝ =
      G.adjMatrix ℝ * Matrix.of (fun i j ↦ P (i, j))) ∧
    (∀ j : V, ∑ i : V, P (i, j) = 1) ∧ (∀ i : V, ∑ j : V, P (i, j) = 1)}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add] at hp₁ hp₂ hp₃ ⊢
    have hmat : Matrix.of (fun i j ↦ (c • (p₁ - p₂) + p₃) (i, j)) =
        c • (Matrix.of (fun i j ↦ p₁ (i, j)) - Matrix.of (fun i j ↦ p₂ (i, j))) +
          Matrix.of (fun i j ↦ p₃ (i, j)) := rfl
    refine ⟨?_, fun j ↦ ?_, fun i ↦ ?_⟩
    · rw [hmat, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.sub_mul, Matrix.mul_sub, hp₁.1, hp₂.1, hp₃.1]
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_sub_distrib, hp₁.2.1 j, hp₂.2.1 j, hp₃.2.1 j]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_sub_distrib, hp₁.2.2 i, hp₂.2.2 i, hp₃.2.2 i]; ring

/-- Membership characterization for `tinhoferAffineSubspace`. -/
@[simp, grind =]
lemma mem_tinhoferAffineSubspace_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : (V × V) → ℝ} :
    P ∈ tinhoferAffineSubspace G ↔
      (Matrix.of (fun i j ↦ P (i, j)) * G.adjMatrix ℝ =
        G.adjMatrix ℝ * Matrix.of (fun i j ↦ P (i, j))) ∧
      (∀ j : V, ∑ i : V, P (i, j) = 1) ∧ (∀ i : V, ∑ j : V, P (i, j) = 1) := by
  change P ∈ (tinhoferAffineSubspace G : Set ((V × V) → ℝ)) ↔ _
  delta tinhoferAffineSubspace; rfl

/-- `tinhoferPolytope G` equals `tinhoferAffineSubspace G ∩ [0, 1]^(V × V)`. -/
theorem tinhoferPolytope_eq_affineSubspace_inter_unitCube (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    tinhoferPolytope G =
      (tinhoferAffineSubspace G : Set ((V × V) → ℝ)) ∩
        {x : (V × V) → ℝ | ∀ p, 0 ≤ x p ∧ x p ≤ 1} := by
  ext P
  refine ⟨fun hP ↦ ⟨⟨(mem_tinhoferPolytope_iff.mp hP).1, (mem_tinhoferPolytope_iff.mp hP).2.1,
      (mem_tinhoferPolytope_iff.mp hP).2.2.1⟩, tinhoferPolytope_subset_unitCube G hP⟩,
    fun ⟨⟨hcomm, hcol, hrow⟩, hcube⟩ ↦ ⟨hcomm, hcol, hrow, fun i j ↦ (hcube (i, j)).1⟩⟩

/-- **Theorem `compactinsideexact`, Part 1 (`ejc.tex:882, 889-891`)**: Every compact finite
simple graph is exact. -/
theorem isCompactGraph_implies_isExactGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsCompactGraph G) : IsExactGraph G := by
  rw [isExactGraph_iff_isTwoLevel]
  refine Optimization.SumOfSquares.isTwoLevel_of_eq_affineSubspace_inter_unitCube ?_ ?_
  · intro P hP ⟨i, j⟩; exact (mem_zeroLocus_graphAutIdeal_iff.mp hP).2.2.2 i j
  · refine ⟨tinhoferAffineSubspace G, ?_⟩
    rw [← tinhoferIntHull_eq_convexHull_zeroLocus, ← isCompactGraph_iff.mp hG,
      tinhoferPolytope_eq_affineSubspace_inter_unitCube]

end CompressedAndPartOne

end Papers.arxiv_1002_4435
