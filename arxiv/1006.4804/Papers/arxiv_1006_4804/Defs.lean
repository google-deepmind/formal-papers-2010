module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yimin Yan, "The General Solutions of Linear ODE and Riccati Equation by Integral Series",
arXiv:1006.4804v4 (staged 2011-08-15), https://arxiv.org/abs/1006.4804v4. Original paper
copyright (c) 2011 Yimin Yan, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.PeanoBaker.Caratheodory

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Companion Linearization of $n$-th Order Scalar Linear ODEs

This module formalizes the companion-matrix linearization of an $n$-th order scalar linear ordinary
differential equation into an $n \times n$ first-order matrix differential system from Section 1 of
Yimin Yan, *The General Solutions of Linear ODE and Riccati Equation by Integral Series*
(`arXiv:1006.4804v4`), over any real or complex scalar field (`RCLike 𝕜`):

1. **Companion matrix, forcing column, and jet column** (`ODE.companionMatrix`,
   `ODE.companionForcing`, `ODE.companionVector`): explicit $n \times n$ companion coefficient
   matrix $A(x)$ with top row $(-a_1(x), \dots, -a_n(x))$ and subdiagonal ones, inhomogeneous
   forcing column $F(x) = (f(x), 0, \dots, 0)^T$, and descending derivative column
   $U(x) = (u^{(n-1)}(x), u^{(n-2)}(x), \dots, u(x))^T$ using `iteratedDerivWithin`.
2. **Regularity transfer**: preservation of `PeanoBaker.IsBoundedIntegrableOn`, `IntegrableOn`,
   and `ContinuousOn` from the scalar coefficients $a_j$ and forcing $f$ to $A$ and $F$.
3. **Exact scalar-to-matrix ODE equivalence** (`0 < n`, `0 < b`): both classical pointwise
   `HasDerivWithinAt` equivalence (`ODE.isClassicalScalarODESolOn_iff_companion`,
   `ODE.companion_hasDerivWithinAt_extract`) and Carathéodory (`AbsolutelyContinuousOnInterval` +
   a.e. `HasDerivAt` / Volterra integral) equivalence (`ODE.isScalarLinearODESolOn_iff_companion`,
   `ODE.companion_caratheodory_extract`) between Eq. (1) and Eq. (2).
4. **Nontrivial second-order witness**: explicit verification of both `IsClassicalScalarODESolOn`
   and the $2 \times 2$ companion system on $[0, 1]$ for $u(x) = \cos x$ solving $u'' + u = 0$.

## Main declarations

* `Papers.arxiv_1006_4804.ODE.companionMatrix`,
  `Papers.arxiv_1006_4804.ODE.companionMatrix_def`,
  `Papers.arxiv_1006_4804.ODE.companionMatrix_apply`,
  `Papers.arxiv_1006_4804.ODE.companionMatrix_zero`,
  `Papers.arxiv_1006_4804.ODE.companionMatrix_succ`.
* `Papers.arxiv_1006_4804.ODE.companionForcing`,
  `Papers.arxiv_1006_4804.ODE.companionForcing_def`,
  `Papers.arxiv_1006_4804.ODE.companionForcing_apply`,
  `Papers.arxiv_1006_4804.ODE.companionForcing_zero`,
  `Papers.arxiv_1006_4804.ODE.companionForcing_succ`.
* `Papers.arxiv_1006_4804.ODE.companionVector`,
  `Papers.arxiv_1006_4804.ODE.companionVector_def`,
  `Papers.arxiv_1006_4804.ODE.companionVector_apply`,
  `Papers.arxiv_1006_4804.ODE.companionVector_zero`,
  `Papers.arxiv_1006_4804.ODE.companionVector_last`.
* `Papers.arxiv_1006_4804.ODE.isBoundedIntegrableOn_companionMatrix`,
  `Papers.arxiv_1006_4804.ODE.continuousOn_companionMatrix`,
  `Papers.arxiv_1006_4804.ODE.integrableOn_companionForcing`,
  `Papers.arxiv_1006_4804.ODE.continuousOn_companionForcing`.
* `Papers.arxiv_1006_4804.ODE.IsClassicalScalarODESolOn`,
  `Papers.arxiv_1006_4804.ODE.isClassicalScalarODESolOn_def`,
  `Papers.arxiv_1006_4804.ODE.isClassicalScalarODESolOn_iff`,
  `Papers.arxiv_1006_4804.ODE.isClassicalScalarODESolOn_iff_companion`,
  `Papers.arxiv_1006_4804.ODE.companion_hasDerivWithinAt_extract`.
* `Papers.arxiv_1006_4804.ODE.IsScalarLinearODESolOn`,
  `Papers.arxiv_1006_4804.ODE.isScalarLinearODESolOn_def`,
  `Papers.arxiv_1006_4804.ODE.isScalarLinearODESolOn_iff`,
  `Papers.arxiv_1006_4804.ODE.isScalarLinearODESolOn_iff_companion`,
  `Papers.arxiv_1006_4804.ODE.companion_caratheodory_extract`,
  `Papers.arxiv_1006_4804.ODE.IsClassicalScalarODESolOn.isScalarLinearODESolOn`.
* `Papers.arxiv_1006_4804.ODE.harmonicCompanionCoeff`,
  `Papers.arxiv_1006_4804.ODE.isClassicalScalarODESolOn_cos`,
  `Papers.arxiv_1006_4804.ODE.hasDerivWithinAt_companionVector_cos`.

## Source correspondence

* `LODE-dan.tex`, Section 1 (Eqs. (1)–(3)):
  - Eq. (1): $n$-th order scalar linear ODE
    $u^{(n)} + a_1(x) u^{(n-1)} + \cdots + a_n(x) u = f(x)$, formalized classically as
    `ODE.IsClassicalScalarODESolOn` and in Carathéodory form as `ODE.IsScalarLinearODESolOn`.
  - Eqs. (2)–(3): companion matrix $A(x)$ (`ODE.companionMatrix`), forcing
    column $F(x)$ (`ODE.companionForcing`), derivative jet column $U(x)$ (`ODE.companionVector`),
    and exact equivalences `ODE.isClassicalScalarODESolOn_iff_companion`,
    `ODE.companion_hasDerivWithinAt_extract`, `ODE.isScalarLinearODESolOn_iff_companion`, and
    `ODE.companion_caratheodory_extract`.
-/

public section

namespace Papers.arxiv_1006_4804

open Filter MeasureTheory Set
open scoped Interval Matrix Matrix.Norms.Operator Topology

noncomputable section

namespace Matrix.Norms.Operator

/-- `L∞`-operator `ENormedAddMonoid` on finite matrices aligned with `Matrix`'s product
topology. -/
@[instance_reducible]
scoped instance linftyOpENormedAddMonoid {m n E : Type*} [Fintype m] [Fintype n]
    [NormedAddCommGroup E] : ENormedAddMonoid (Matrix m n E) :=
  @NormedAddGroup.toENormedAddMonoid (Matrix m n E)
    Matrix.linftyOpNormedAddCommGroup.toNormedAddGroup

/-- `PseudoMetrizableSpace` on finite matrices over a seminormed group. -/
scoped instance linftyOpPseudoMetrizableSpace {m n E : Type*} [Finite m] [Finite n]
    [SeminormedAddCommGroup E] : TopologicalSpace.PseudoMetrizableSpace (Matrix m n E) :=
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  ⟨Matrix.linftyOpSeminormedAddCommGroup.toUniformSpace, rfl,
    let _ := Matrix.linftyOpSeminormedAddCommGroup (m := m) (n := n) (α := E)
    inferInstance⟩

end Matrix.Norms.Operator

open scoped _root_.Matrix.Norms.Operator _root_.Papers.arxiv_1006_4804.Matrix.Norms.Operator

namespace ODE

/-! ### 1. Companion matrix, forcing column, and derivative jet column -/

section CompanionDefs

/-- The $n \times n$ **companion coefficient matrix** $A(x)$ of the $n$-th order scalar linear ODE
$u^{(n)} + \sum_{j=0}^{n-1} a_j(x) u^{(n-1-j)} = f(x)$, with top row $(-a_0(x), \dots, -a_{n-1}(x))$
and unit subdiagonal entries $A_{j+1, j}(x) = 1$. -/
@[expose] def companionMatrix {n : ℕ} {𝕜 : Type*} [Ring 𝕜] (a : Fin n → ℝ → 𝕜) (x : ℝ) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun (i j : Fin n) ↦
    if (i : ℕ) = 0 then -a j x else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- Definitional unfolding of `ODE.companionMatrix`. -/
theorem companionMatrix_def {n : ℕ} {𝕜 : Type*} [Ring 𝕜] (a : Fin n → ℝ → 𝕜) (x : ℝ) :
    companionMatrix a x = Matrix.of fun (i j : Fin n) ↦
      if (i : ℕ) = 0 then -a j x else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := rfl

/-- Entrywise evaluation of `ODE.companionMatrix`. -/
theorem companionMatrix_apply {n : ℕ} {𝕜 : Type*} [Ring 𝕜] (a : Fin n → ℝ → 𝕜) (x : ℝ)
    (i j : Fin n) :
    companionMatrix a x i j =
      if (i : ℕ) = 0 then -a j x else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := rfl

@[simp, grind =]
theorem companionMatrix_zero {n : ℕ} {𝕜 : Type*} [Ring 𝕜] (a : Fin (n + 1) → ℝ → 𝕜)
    (x : ℝ) (j : Fin (n + 1)) :
    companionMatrix a x 0 j = -a j x := rfl

@[simp, grind =]
theorem companionMatrix_succ {n : ℕ} {𝕜 : Type*} [Ring 𝕜] (a : Fin (n + 1) → ℝ → 𝕜) (x : ℝ)
    (i : Fin n) (j : Fin (n + 1)) :
    companionMatrix a x i.succ j = if (i : ℕ) = (j : ℕ) then 1 else 0 := by
  simp [Fin.val_succ, companionMatrix_apply]

/-- Action of `ODE.companionMatrix` on an $n \times 1$ column vector. -/
theorem companionMatrix_mul_apply {n : ℕ} {𝕜 : Type*} [Ring 𝕜] (a : Fin n → ℝ → 𝕜) (x : ℝ)
    (U : Matrix (Fin n) (Fin 1) 𝕜) (i : Fin n) (c : Fin 1) :
    (companionMatrix a x * U) i c =
      if (i : ℕ) = 0 then -∑ j : Fin n, a j x * U j c
      else U ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le (i : ℕ) 1) i.isLt⟩ c := by
  rw [Matrix.mul_apply]
  split_ifs with h0
  · simp only [companionMatrix_apply, h0, ↓reduceIte, neg_mul, Finset.sum_neg_distrib]
  · let j₀ : Fin n := ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le (i : ℕ) 1) i.isLt⟩
    rw [Finset.sum_eq_single j₀]
    · have hij₀ : (i : ℕ) = (j₀ : ℕ) + 1 :=
        (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)).symm
      simp [companionMatrix_apply, hij₀]
    · intro j _ hj
      have hij : (i : ℕ) ≠ (j : ℕ) + 1 := fun heq ↦ hj (Fin.ext (by dsimp [j₀]; omega))
      simp [companionMatrix_apply, h0, hij]
    · intro hj₀
      exact absurd (Finset.mem_univ j₀) hj₀

/-- The $n \times 1$ **companion forcing column** $F(x) = (f(x), 0, \dots, 0)^T$ associated with a
scalar right-hand side `f : ℝ → 𝕜`. -/
@[expose] def companionForcing {n : ℕ} {𝕜 : Type*} [Zero 𝕜] (f : ℝ → 𝕜) (x : ℝ) :
    Matrix (Fin n) (Fin 1) 𝕜 :=
  Matrix.of fun (i : Fin n) (_ : Fin 1) ↦ if (i : ℕ) = 0 then f x else 0

/-- Definitional unfolding of `ODE.companionForcing`. -/
theorem companionForcing_def {n : ℕ} {𝕜 : Type*} [Zero 𝕜] (f : ℝ → 𝕜) (x : ℝ) :
    companionForcing (n := n) f x =
      Matrix.of fun (i : Fin n) (_ : Fin 1) ↦ if (i : ℕ) = 0 then f x else 0 := rfl

/-- Entrywise evaluation of `ODE.companionForcing`. -/
theorem companionForcing_apply {n : ℕ} {𝕜 : Type*} [Zero 𝕜] (f : ℝ → 𝕜) (x : ℝ)
    (i : Fin n) (c : Fin 1) :
    companionForcing f x i c = if (i : ℕ) = 0 then f x else 0 := rfl

@[simp, grind =]
theorem companionForcing_zero {n : ℕ} {𝕜 : Type*} [Zero 𝕜] (f : ℝ → 𝕜) (x : ℝ)
    (c : Fin 1) :
    companionForcing (n := n + 1) f x 0 c = f x := rfl

@[simp, grind =]
theorem companionForcing_succ {n : ℕ} {𝕜 : Type*} [Zero 𝕜] (f : ℝ → 𝕜) (x : ℝ)
    (i : Fin n) (c : Fin 1) :
    companionForcing (n := n + 1) f x i.succ c = 0 := by
  simp [Fin.val_succ, companionForcing_apply]

/-- Entrywise formula for the companion vector field $A(x) U + F(x)$. -/
theorem companionRHS_apply {n : ℕ} {𝕜 : Type*} [Ring 𝕜] (a : Fin n → ℝ → 𝕜) (f : ℝ → 𝕜)
    (x : ℝ) (U : Matrix (Fin n) (Fin 1) 𝕜) (i : Fin n) (c : Fin 1) :
    (companionMatrix a x * U + companionForcing (n := n) f x) i c =
      if (i : ℕ) = 0 then f x - ∑ j : Fin n, a j x * U j c
      else U ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le (i : ℕ) 1) i.isLt⟩ c := by
  rw [Matrix.add_apply, companionMatrix_mul_apply, companionForcing_apply]
  split_ifs with h0
  · exact (sub_eq_neg_add (f x) _).symm
  · exact add_zero _

/-- The $n \times 1$ **companion derivative jet column**
$U(x) = (u^{(n-1)}(x), u^{(n-2)}(x), \dots, u(x))^T$ of `u : ℝ → 𝕜` within a domain
`S ⊆ ℝ`. -/
@[expose] def companionVector (n : ℕ) (S : Set ℝ) {𝕜 : Type*} [RCLike 𝕜]
    (u : ℝ → 𝕜) (x : ℝ) : Matrix (Fin n) (Fin 1) 𝕜 :=
  Matrix.of fun (i : Fin n) (_ : Fin 1) ↦ iteratedDerivWithin (n - 1 - (i : ℕ)) u S x

/-- Definitional unfolding of `ODE.companionVector`. -/
theorem companionVector_def (n : ℕ) (S : Set ℝ) {𝕜 : Type*} [RCLike 𝕜]
    (u : ℝ → 𝕜) (x : ℝ) :
    companionVector n S u x =
      Matrix.of fun (i : Fin n) (_ : Fin 1) ↦ iteratedDerivWithin (n - 1 - (i : ℕ)) u S x := rfl

@[simp, grind =]
theorem companionVector_apply (n : ℕ) (S : Set ℝ) {𝕜 : Type*} [RCLike 𝕜]
    (u : ℝ → 𝕜) (x : ℝ) (i : Fin n) (c : Fin 1) :
    companionVector n S u x i c = iteratedDerivWithin (n - 1 - (i : ℕ)) u S x := rfl

/-- When `0 < n`, the top entry `⟨0, hn⟩` of `ODE.companionVector` is the $(n - 1)$-th derivative
within `S`. -/
theorem companionVector_zero {n : ℕ} (hn : 0 < n) (S : Set ℝ) {𝕜 : Type*} [RCLike 𝕜]
    (u : ℝ → 𝕜) (x : ℝ) (c : Fin 1) :
    companionVector n S u x ⟨0, hn⟩ c = iteratedDerivWithin (n - 1) u S x := by
  simp

/-- When `0 < n`, the bottom entry `⟨n - 1, _⟩` of `ODE.companionVector` recovers `u x`. -/
theorem companionVector_last {n : ℕ} (hn : 0 < n) (S : Set ℝ) {𝕜 : Type*} [RCLike 𝕜]
    (u : ℝ → 𝕜) (x : ℝ) (c : Fin 1) :
    companionVector n S u x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ c = u x := by
  simp

end CompanionDefs

/-! ### 2. Bounded-integrable, integrable, and continuous regularity transfer -/

section RegularityHelpers

private noncomputable abbrev matrixEntryCLM {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (i : Fin m) (j : Fin n) : Matrix (Fin m) (Fin n) 𝕜 →L[ℝ] 𝕜 :=
  { toFun := fun M ↦ M i j
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := continuous_apply_apply i j }

private noncomputable abbrev matrixOfCLM {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    (Fin m → Fin n → 𝕜) →L[ℝ] Matrix (Fin m) (Fin n) 𝕜 :=
  { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
    cont := continuous_id }

private lemma continuousOn_matrix_iff {m n : ℕ} {α : Type*} [TopologicalSpace α]
    {M : ℝ → Matrix (Fin m) (Fin n) α} {S : Set ℝ} :
    ContinuousOn M S ↔ ∀ i j, ContinuousOn (fun x ↦ M x i j) S := by
  simp only [continuousOn_iff_continuous_domRestrict]
  exact ⟨fun h i j ↦ h.matrix_elem i j, fun h ↦ continuous_matrix h⟩

private lemma hasDerivWithinAt_matrix_iff {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {U : ℝ → Matrix (Fin m) (Fin n) 𝕜} {U' : Matrix (Fin m) (Fin n) 𝕜}
    {S : Set ℝ} {x : ℝ} :
    HasDerivWithinAt U U' S x ↔
      ∀ (i : Fin m) (j : Fin n), HasDerivWithinAt (fun s ↦ U s i j) (U' i j) S x := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · have hd := (matrixEntryCLM (m := m) (n := n) (𝕜 := 𝕜) i j).hasFDerivAt.comp_hasDerivWithinAt x h
    exact hd
  · have hpi : HasDerivWithinAt (fun s (i : Fin m) (j : Fin n) ↦ U s i j)
        (fun (i : Fin m) (j : Fin n) ↦ U' i j) S x :=
      hasDerivWithinAt_pi.mpr fun i ↦ hasDerivWithinAt_pi.mpr fun j ↦ h i j
    exact (matrixOfCLM (m := m) (n := n) (𝕜 := 𝕜)).hasFDerivAt.comp_hasDerivWithinAt x hpi

private lemma hasDerivAt_matrix_iff {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {U : ℝ → Matrix (Fin m) (Fin n) 𝕜} {U' : Matrix (Fin m) (Fin n) 𝕜} {x : ℝ} :
    HasDerivAt U U' x ↔ ∀ (i : Fin m) (j : Fin n), HasDerivAt (fun s ↦ U s i j) (U' i j) x := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · have hd := (matrixEntryCLM (m := m) (n := n) (𝕜 := 𝕜) i j).hasFDerivAt.comp_hasDerivAt x h
    exact hd
  · have hpi : HasDerivAt (fun s (i : Fin m) (j : Fin n) ↦ U s i j)
        (fun (i : Fin m) (j : Fin n) ↦ U' i j) x :=
      hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j
    exact (matrixOfCLM (m := m) (n := n) (𝕜 := 𝕜)).hasFDerivAt.comp_hasDerivAt x hpi

private lemma absolutelyContinuousOnInterval_finsetSum {ι E : Type*} [SeminormedAddCommGroup E]
    (s : Finset ι) (g : ι → ℝ → E) {a b : ℝ}
    (hg : ∀ k ∈ s, AbsolutelyContinuousOnInterval (g k) a b) :
    AbsolutelyContinuousOnInterval (fun x ↦ ∑ k ∈ s, g k x) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (LipschitzWith.const (0 : E)).lipschitzOnWith.absolutelyContinuousOnInterval
  | insert k s hks ih =>
    have hfun : (fun x ↦ ∑ r ∈ insert k s, g r x) =
        fun x ↦ g k x + ∑ r ∈ s, g r x := by
      ext x; exact Finset.sum_insert hks
    rw [hfun]
    exact (hg k (Finset.mem_insert_self k s)).fun_add
      (ih fun r hr ↦ hg r (Finset.mem_insert_of_mem hr))

private lemma absolutelyContinuousOnInterval_matrix_iff {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {U : ℝ → Matrix (Fin m) (Fin n) 𝕜} {a b : ℝ} :
    AbsolutelyContinuousOnInterval U a b ↔
      ∀ (i : Fin m) (j : Fin n), AbsolutelyContinuousOnInterval (fun x ↦ U x i j) a b := by
  refine ⟨fun hU i j ↦ ?_, fun hentry ↦ ?_⟩
  · have hac :=
      (matrixEntryCLM (m := m) (n := n) (𝕜 := 𝕜) i j).lipschitzWith
    exact hac.comp_absolutelyContinuousOnInterval hU
  have hsum : U = fun x ↦ ∑ i : Fin m, ∑ j : Fin n, U x i j • Matrix.single i j (1 : 𝕜) := by
    ext x i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i (fun r _ hr ↦ by simp [hr]) (by simp),
      Finset.sum_eq_single j (fun c _ hc ↦ by simp [hc]) (by simp)]
    simp
  rw [hsum]
  refine absolutelyContinuousOnInterval_finsetSum Finset.univ
    (fun i x ↦ ∑ j : Fin n, U x i j • Matrix.single i j (1 : 𝕜)) fun i _ ↦ ?_
  refine absolutelyContinuousOnInterval_finsetSum Finset.univ
    (fun j x ↦ U x i j • Matrix.single i j (1 : 𝕜)) fun j _ ↦ ?_
  let smulSingle : 𝕜 →L[ℝ] Matrix (Fin m) (Fin n) 𝕜 :=
    (ContinuousLinearMap.id ℝ 𝕜).smulRight (Matrix.single i j (1 : 𝕜))
  exact smulSingle.lipschitzWith.comp_absolutelyContinuousOnInterval (hentry i j)

private lemma intervalIntegral_matrix_apply {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {M : ℝ → Matrix (Fin m) (Fin n) 𝕜} {a b : ℝ} (hM : IntervalIntegrable M volume a b)
    (i : Fin m) (j : Fin n) :
    (∫ s in a..b, M s) i j = ∫ s in a..b, M s i j :=
  ((matrixEntryCLM i j).intervalIntegral_comp_comm hM).symm

/-- If every coefficient `a j` is bounded and integrable on `[0, b]` (with `0 ≤ b`), then the
companion matrix path `companionMatrix a` is bounded and integrable on `[0, b]`. -/
theorem isBoundedIntegrableOn_companionMatrix {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {a : Fin n → ℝ → 𝕜} {b : ℝ} (hb : 0 ≤ b)
    (ha : ∀ j : Fin n, PeanoBaker.IsBoundedIntegrableOn (a j) 0 b) :
    PeanoBaker.IsBoundedIntegrableOn (companionMatrix a) 0 b := by
  rw [PeanoBaker.isBoundedIntegrableOn_matrix_iff_entrywise]
  refine ⟨hb, fun i j ↦ ?_⟩
  by_cases hi : (i : ℕ) = 0
  · have hfun : (fun t ↦ companionMatrix a t i j) = -(a j) := by
      ext t; simp [companionMatrix_apply, hi]
    rw [hfun]
    exact (ha j).neg
  · by_cases hij : (i : ℕ) = (j : ℕ) + 1
    · have hfun : (fun t ↦ companionMatrix a t i j) = fun _ ↦ (1 : 𝕜) := by
        ext t; simp [companionMatrix_apply, hij]
      rw [hfun]
      exact PeanoBaker.isBoundedIntegrableOn_of_continuousOn hb continuousOn_const
    · have hfun : (fun t ↦ companionMatrix a t i j) = fun _ ↦ (0 : 𝕜) := by
        ext t; simp [companionMatrix_apply, hi, hij]
      rw [hfun]
      exact PeanoBaker.isBoundedIntegrableOn_of_continuousOn hb continuousOn_const

/-- If every coefficient `a j` is continuous on `[0, b]`, then `companionMatrix a` is continuous on
`[0, b]`. -/
theorem continuousOn_companionMatrix {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {a : Fin n → ℝ → 𝕜} {b : ℝ} (ha : ∀ j : Fin n, ContinuousOn (a j) (Icc 0 b)) :
    ContinuousOn (companionMatrix a) (Icc 0 b) := by
  rw [continuousOn_matrix_iff]
  intro i j
  by_cases hi : (i : ℕ) = 0
  · have hfun : (fun x ↦ companionMatrix a x i j) = fun x ↦ -a j x := by
      ext x; simp [companionMatrix_apply, hi]
    rw [hfun]
    exact (ha j).neg
  · by_cases hij : (i : ℕ) = (j : ℕ) + 1
    · have hfun : (fun x ↦ companionMatrix a x i j) = fun _ ↦ (1 : 𝕜) := by
        ext x; simp [companionMatrix_apply, hij]
      rw [hfun]
      exact continuousOn_const
    · have hfun : (fun x ↦ companionMatrix a x i j) = fun _ ↦ (0 : 𝕜) := by
        ext x; simp [companionMatrix_apply, hi, hij]
      rw [hfun]
      exact continuousOn_const

/-- If `f` is Bochner integrable on `[0, b]`, then `companionForcing f` is Bochner integrable on
`[0, b]`. -/
theorem integrableOn_companionForcing {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : ℝ → 𝕜} {b : ℝ} (hf : IntegrableOn f (Icc 0 b) volume) :
    IntegrableOn (companionForcing (n := n) f) (Icc 0 b) volume := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : companionForcing (n := 0) f = fun _ ↦ (0 : Matrix (Fin 0) (Fin 1) 𝕜) := by
      ext x i; exact Fin.elim0 i
    rw [hzero]
    exact integrableOn_zero
  · have hfun : companionForcing (n := n) f =
        fun x ↦ f x • Matrix.single (⟨0, hn⟩ : Fin n) (0 : Fin 1) (1 : 𝕜) := by
      ext x i c
      have hc : c = 0 := Subsingleton.elim c 0
      subst hc
      by_cases hi : i = ⟨0, hn⟩
      · subst hi; simp [companionForcing_apply]
      · have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
        have hne : (⟨0, hn⟩ : Fin n) ≠ i := Ne.symm hi
        simp [companionForcing_apply, Matrix.single, hne, hi0]
    rw [hfun]
    exact hf.smul_const _

/-- If `f` is continuous on `[0, b]`, then `companionForcing f` is continuous on `[0, b]`. -/
theorem continuousOn_companionForcing {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : ℝ → 𝕜} {b : ℝ} (hf : ContinuousOn f (Icc 0 b)) :
    ContinuousOn (companionForcing (n := n) f) (Icc 0 b) := by
  rw [continuousOn_matrix_iff]
  intro i c
  by_cases hi : (i : ℕ) = 0
  · have hfun : (fun x ↦ companionForcing f x i c) = f := by
      ext x; simp [companionForcing_apply, hi]
    rw [hfun]
    exact hf
  · have hfun : (fun x ↦ companionForcing f x i c) = fun _ ↦ (0 : 𝕜) := by
      ext x; simp [companionForcing_apply, hi]
    rw [hfun]
    exact continuousOn_const

private lemma integrableOn_companionRHS {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {a : Fin n → ℝ → 𝕜} {f : ℝ → 𝕜} {b : ℝ}
    (ha : ∀ j : Fin n, PeanoBaker.IsBoundedIntegrableOn (a j) 0 b)
    (hf : IntegrableOn f (Icc 0 b) volume)
    {U : ℝ → Matrix (Fin n) (Fin 1) 𝕜} (hb : 0 ≤ b) (hU : ContinuousOn U (Icc 0 b)) :
    IntegrableOn (fun s ↦ companionMatrix a s * U s + companionForcing (n := n) f s)
      (Icc 0 b) volume := by
  refine IntegrableOn.add ?_ (integrableOn_companionForcing hf)
  have hA := isBoundedIntegrableOn_companionMatrix hb ha
  have hUb : PeanoBaker.IsBoundedIntegrableOn U 0 b :=
    PeanoBaker.isBoundedIntegrableOn_matrix_iff_entrywise.mpr
      ⟨hb, fun i j ↦ PeanoBaker.isBoundedIntegrableOn_of_continuousOn hb
        ((continuousOn_matrix_iff.mp hU) i j)⟩
  obtain ⟨CU, hCU0, hCU⟩ := hUb.exists_nonneg_bound
  obtain ⟨CA, hCA0, hCA⟩ := hA.exists_nonneg_bound
  have hmeas : AEStronglyMeasurable (fun s ↦ companionMatrix a s * U s)
      (volume.restrict (Icc 0 b)) := by
    let mulBilin : Matrix (Fin n) (Fin n) 𝕜 →L[ℝ]
        Matrix (Fin n) (Fin 1) 𝕜 →L[ℝ] Matrix (Fin n) (Fin 1) 𝕜 :=
      LinearMap.mkContinuous₂
        { toFun := fun M ↦
            { toFun := fun V ↦ M * V
              map_add' := Matrix.mul_add M
              map_smul' := fun r V ↦ Matrix.mul_smul M r V }
          map_add' := fun M₁ M₂ ↦ LinearMap.ext fun V ↦ Matrix.add_mul M₁ M₂ V
          map_smul' := fun r M ↦ LinearMap.ext fun V ↦ Matrix.smul_mul r M V }
        1 (fun M V ↦ by
          change ‖M * V‖ ≤ 1 * ‖M‖ * ‖V‖
          simpa only [one_mul] using Matrix.linfty_opNorm_mul M V)
    exact mulBilin.aestronglyMeasurable_comp₂ hA.integrableOn.aestronglyMeasurable
      hUb.integrableOn.aestronglyMeasurable
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ CA * CU) (Icc 0 b) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  refine hconst_int.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (Matrix.linfty_opNorm_mul _ _).trans
    (mul_le_mul (hCA s hs) (hCU s hs) (norm_nonneg _) hCA0)

/-! ### 3. Classical and Carathéodory $n$-th order scalar ODEs and companion equivalences -/

/-- `u : ℝ → 𝕜` is a **classical $n$-th order scalar linear ODE solution on `[0, b]`** of
`u^{(n)}(x) + ∑ j : Fin n, a j x * u^{(n - 1 - j)}(x) = f x` (Eq. (1)) if every iterated
derivative within `[0, b]` of order `k < n` is differentiable within `[0, b]` at every point of
`[0, b]` and the $n$-th order linear differential equation holds pointwise on `[0, b]`. -/
@[expose] def IsClassicalScalarODESolOn {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (a : Fin n → ℝ → 𝕜) (f : ℝ → 𝕜) (b : ℝ) (u : ℝ → 𝕜) : Prop :=
  (∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k u (Icc 0 b)) (Icc 0 b)) ∧
    ∀ x ∈ Icc 0 b,
      iteratedDerivWithin n u (Icc 0 b) x +
        ∑ j : Fin n, a j x * iteratedDerivWithin (n - 1 - (j : ℕ)) u (Icc 0 b) x = f x

/-- Definitional unfolding of `ODE.IsClassicalScalarODESolOn`. -/
theorem isClassicalScalarODESolOn_def {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (a : Fin n → ℝ → 𝕜) (f : ℝ → 𝕜) (b : ℝ) (u : ℝ → 𝕜) :
    IsClassicalScalarODESolOn a f b u =
      ((∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k u (Icc 0 b)) (Icc 0 b)) ∧
        ∀ x ∈ Icc 0 b,
          iteratedDerivWithin n u (Icc 0 b) x +
            ∑ j : Fin n, a j x * iteratedDerivWithin (n - 1 - (j : ℕ)) u (Icc 0 b) x = f x) := rfl

@[simp, grind =]
theorem isClassicalScalarODESolOn_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (a : Fin n → ℝ → 𝕜) (f : ℝ → 𝕜) (b : ℝ) (u : ℝ → 𝕜) :
    IsClassicalScalarODESolOn a f b u ↔
      (∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k u (Icc 0 b)) (Icc 0 b)) ∧
        ∀ x ∈ Icc 0 b,
          iteratedDerivWithin n u (Icc 0 b) x +
            ∑ j : Fin n, a j x * iteratedDerivWithin (n - 1 - (j : ℕ)) u (Icc 0 b) x = f x :=
  Iff.rfl

/-- `u : ℝ → 𝕜` is a **Carathéodory $n$-th order scalar linear ODE solution on `[0, b]`** of
`u^{(n)}(x) + ∑ j : Fin n, a j x * u^{(n - 1 - j)}(x) = f x` (Eq. (1)) if its iterated
derivatives within `[0, b]` of order `k < n - 1` are differentiable within `[0, b]` on `[0, b]`, its
`(n - 1)`-th derivative within `[0, b]` is absolutely continuous on `[0, b]`, and for a.e.
`x ∈ [0, b]` the `(n - 1)`-th derivative has derivative
`f x - ∑ j : Fin n, a j x * u^{(n - 1 - j)}(x)`. -/
@[expose] def IsScalarLinearODESolOn {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (a : Fin n → ℝ → 𝕜) (f : ℝ → 𝕜) (b : ℝ) (u : ℝ → 𝕜) : Prop :=
  (∀ k < n - 1, DifferentiableOn ℝ (iteratedDerivWithin k u (Icc 0 b)) (Icc 0 b)) ∧
    AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) u (Icc 0 b)) 0 b ∧
    ∀ᵐ x ∂volume.restrict (Icc 0 b),
      HasDerivAt (iteratedDerivWithin (n - 1) u (Icc 0 b))
        (f x - ∑ j : Fin n, a j x * iteratedDerivWithin (n - 1 - (j : ℕ)) u (Icc 0 b) x) x

/-- Definitional unfolding of `ODE.IsScalarLinearODESolOn`. -/
theorem isScalarLinearODESolOn_def {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (a : Fin n → ℝ → 𝕜) (f : ℝ → 𝕜) (b : ℝ) (u : ℝ → 𝕜) :
    IsScalarLinearODESolOn a f b u =
      ((∀ k < n - 1, DifferentiableOn ℝ (iteratedDerivWithin k u (Icc 0 b)) (Icc 0 b)) ∧
        AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) u (Icc 0 b)) 0 b ∧
        ∀ᵐ x ∂volume.restrict (Icc 0 b),
          HasDerivAt (iteratedDerivWithin (n - 1) u (Icc 0 b))
            (f x - ∑ j : Fin n, a j x * iteratedDerivWithin (n - 1 - (j : ℕ)) u (Icc 0 b) x) x) :=
  rfl

@[simp, grind =]
theorem isScalarLinearODESolOn_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (a : Fin n → ℝ → 𝕜) (f : ℝ → 𝕜) (b : ℝ) (u : ℝ → 𝕜) :
    IsScalarLinearODESolOn a f b u ↔
      (∀ k < n - 1, DifferentiableOn ℝ (iteratedDerivWithin k u (Icc 0 b)) (Icc 0 b)) ∧
        AbsolutelyContinuousOnInterval (iteratedDerivWithin (n - 1) u (Icc 0 b)) 0 b ∧
        ∀ᵐ x ∂volume.restrict (Icc 0 b),
          HasDerivAt (iteratedDerivWithin (n - 1) u (Icc 0 b))
            (f x - ∑ j : Fin n, a j x * iteratedDerivWithin (n - 1 - (j : ℕ)) u (Icc 0 b) x) x :=
  Iff.rfl

/-- **Exact classical equivalence between Eq. (1) and Eq. (2) on `[0, b]`**: for
`0 < n` and `0 < b`, `u` satisfies `IsClassicalScalarODESolOn a f b u` if and only if its companion
jet column `companionVector n (Icc 0 b) u` satisfies
`HasDerivWithinAt U (companionMatrix a x * U x + companionForcing f x) (Icc 0 b) x` at every
`x ∈ [0, b]`. -/
theorem isClassicalScalarODESolOn_iff_companion {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {a : Fin n → ℝ → 𝕜} {f : ℝ → 𝕜} {b : ℝ} {u : ℝ → 𝕜} (hn : 0 < n) (hb : 0 < b) :
    IsClassicalScalarODESolOn a f b u ↔
      ∀ x ∈ Icc 0 b,
        HasDerivWithinAt (companionVector n (Icc 0 b) u)
          (companionMatrix a x * companionVector n (Icc 0 b) u x + companionForcing f x)
          (Icc 0 b) x := by
  have hud : UniqueDiffOn ℝ (Icc 0 b) := uniqueDiffOn_Icc hb
  have hn_sub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  constructor
  · rintro ⟨hdiff, heq⟩ x hx
    rw [hasDerivWithinAt_matrix_iff]
    intro i c
    have hc : c = 0 := Subsingleton.elim c 0
    subst hc
    rw [companionRHS_apply (a := a) (f := f)]
    split_ifs with h0
    · have hi : n - 1 - (i : ℕ) = n - 1 := by omega
      have htop : (fun s ↦ companionVector n (Icc 0 b) u s i 0) =
          iteratedDerivWithin (n - 1) u (Icc 0 b) := by
        ext s; simp [hi]
      rw [htop]
      have hd := (hdiff (n - 1) (Nat.sub_lt hn zero_lt_one) x hx).hasDerivWithinAt
      have hsucc : derivWithin (iteratedDerivWithin (n - 1) u (Icc 0 b)) (Icc 0 b) x =
          iteratedDerivWithin n u (Icc 0 b) x := by
        rw [← iteratedDerivWithin_succ, hn_sub]
      rw [hsucc] at hd
      exact hd.congr_deriv (eq_sub_of_add_eq (heq x hx))
    · set k := n - 1 - (i : ℕ)
      have hk_lt : k < n := by omega
      have htop : (fun s ↦ companionVector n (Icc 0 b) u s i 0) =
          iteratedDerivWithin k u (Icc 0 b) := rfl
      rw [htop]
      have hd := (hdiff k hk_lt x hx).hasDerivWithinAt
      have hsucc : derivWithin (iteratedDerivWithin k u (Icc 0 b)) (Icc 0 b) x =
          iteratedDerivWithin (k + 1) u (Icc 0 b) x := by
        rw [← iteratedDerivWithin_succ]
      rw [hsucc] at hd
      have hk1 : k + 1 = n - 1 - ((i : ℕ) - 1) := by
        have hi_lt : (i : ℕ) < n := i.isLt
        omega
      simpa only [companionVector_apply, Fin.val_mk, hk1] using hd
  · intro hU
    refine ⟨fun k hk x hx ↦ ?_, fun x hx ↦ ?_⟩
    · let i : Fin n := ⟨n - 1 - k, by omega⟩
      have hi : n - 1 - (i : ℕ) = k := by dsimp [i]; omega
      have hrow := (hasDerivWithinAt_matrix_iff.mp (hU x hx)) i 0
      have hfun : (fun s ↦ companionVector n (Icc 0 b) u s i 0) =
          iteratedDerivWithin k u (Icc 0 b) := by
        ext s; simp [hi]
      rw [hfun] at hrow
      exact hrow.differentiableWithinAt
    · let i₀ : Fin n := ⟨0, hn⟩
      have hrow := (hasDerivWithinAt_matrix_iff.mp (hU x hx)) i₀ 0
      rw [companionRHS_apply (a := a) (f := f)] at hrow
      simp only [i₀, ↓reduceIte, companionVector_apply, Nat.sub_zero] at hrow
      have hderiv := hrow.derivWithin (hud x hx)
      have hsucc : derivWithin (iteratedDerivWithin (n - 1) u (Icc 0 b)) (Icc 0 b) x =
          iteratedDerivWithin n u (Icc 0 b) x := by
        rw [← iteratedDerivWithin_succ, hn_sub]
      rw [hsucc] at hderiv
      exact add_eq_of_eq_sub hderiv

/-- **Classical solution extraction from Eq. (2) to Eq. (1) on `[0, b]`**: for
`0 < n` and `0 < b`, if `U : ℝ → Matrix (Fin n) (Fin 1) 𝕜` satisfies the companion ODE
`HasDerivWithinAt U (companionMatrix a x * U x + companionForcing f x) (Icc 0 b) x` on `[0, b]`,
then its bottom entry `u x := U x ⟨n - 1, _⟩ 0` reconstructs the full column
`EqOn U (companionVector n (Icc 0 b) u) (Icc 0 b)` and solves `IsClassicalScalarODESolOn a f b u`.
-/
theorem companion_hasDerivWithinAt_extract {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {a : Fin n → ℝ → 𝕜} {f : ℝ → 𝕜} {b : ℝ} {U : ℝ → Matrix (Fin n) (Fin 1) 𝕜}
    (hn : 0 < n) (hb : 0 < b)
    (hU : ∀ x ∈ Icc 0 b,
      HasDerivWithinAt U (companionMatrix a x * U x + companionForcing f x) (Icc 0 b) x) :
    let u : ℝ → 𝕜 := fun x ↦ U x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 0
    EqOn U (companionVector n (Icc 0 b) u) (Icc 0 b) ∧ IsClassicalScalarODESolOn a f b u := by
  intro u
  have hud : UniqueDiffOn ℝ (Icc 0 b) := uniqueDiffOn_Icc hb
  have hjet : ∀ k : ℕ, ∀ hk : k < n,
      EqOn (fun x ↦ U x ⟨n - 1 - k, by omega⟩ 0)
        (iteratedDerivWithin k u (Icc 0 b)) (Icc 0 b) := by
    intro k
    induction k with
    | zero =>
      intro _ _ _
      simp [u]
    | succ k ih =>
      intro hk
      have hk0 : k < n := Nat.lt_of_succ_lt hk
      have ihk := ih hk0
      intro x hx
      let idx : Fin n := ⟨n - 1 - k, by omega⟩
      have hidx_pos : (idx : ℕ) ≠ 0 := by dsimp [idx]; omega
      have hrow := (hasDerivWithinAt_matrix_iff.mp (hU x hx)) idx 0
      rw [companionRHS_apply (a := a) (f := f)] at hrow
      simp only [hidx_pos, ↓reduceIte] at hrow
      have hsub_idx : (⟨(idx : ℕ) - 1,
          Nat.lt_of_le_of_lt (Nat.sub_le (idx : ℕ) 1) idx.isLt⟩ : Fin n) =
          ⟨n - 1 - (k + 1), by omega⟩ := by
        ext; dsimp [idx]; omega
      rw [hsub_idx] at hrow
      have hd_eq := hrow.derivWithin (hud x hx)
      rw [iteratedDerivWithin_succ, ← derivWithin_congr ihk (ihk hx)]
      exact hd_eq.symm
  have heqOn : EqOn U (companionVector n (Icc 0 b) u) (Icc 0 b) := by
    intro x hx
    ext i c
    have hc : c = 0 := Subsingleton.elim c 0
    subst hc
    have hi_lt : (i : ℕ) < n := i.isLt
    have hk_lt : n - 1 - (i : ℕ) < n := by omega
    have hi_eq : (⟨n - 1 - (n - 1 - (i : ℕ)), by omega⟩ : Fin n) = i := by
      apply Fin.ext
      dsimp only
      omega
    have hval := hjet (n - 1 - (i : ℕ)) hk_lt hx
    dsimp only at hval
    rw [hi_eq] at hval
    simpa only [companionVector_apply] using hval
  refine ⟨heqOn, (isClassicalScalarODESolOn_iff_companion hn hb).mpr fun x hx ↦ ?_⟩
  have hdU := hU x hx
  rw [heqOn hx] at hdU
  exact hdU.congr heqOn.symm (heqOn hx).symm

/-- Every classical solution of Eq. (1) on `[0, b]` with bounded integrable coefficients
and integrable forcing is also a Carathéodory solution on `[0, b]`. -/
theorem IsClassicalScalarODESolOn.isScalarLinearODESolOn {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {a : Fin n → ℝ → 𝕜} {f : ℝ → 𝕜} {b : ℝ} {u : ℝ → 𝕜}
    (hn : 0 < n) (hb : 0 < b)
    (ha : ∀ j : Fin n, PeanoBaker.IsBoundedIntegrableOn (a j) 0 b)
    (hf : IntegrableOn f (Icc 0 b) volume)
    (hu : IsClassicalScalarODESolOn a f b u) :
    IsScalarLinearODESolOn a f b u := by
  have hn_sub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hsucc : derivWithin (iteratedDerivWithin (n - 1) u (Icc 0 b)) (Icc 0 b) =
      iteratedDerivWithin n u (Icc 0 b) := by
    rw [← iteratedDerivWithin_succ, hn_sub]
  refine ⟨fun k hk ↦ hu.1 k (lt_of_lt_of_le hk (Nat.sub_le n 1)), ?_, ?_⟩
  · let g : ℝ → 𝕜 := fun x ↦
      f x - ∑ j : Fin n, a j x * iteratedDerivWithin (n - 1 - (j : ℕ)) u (Icc 0 b) x
    have hcont_top : ContinuousOn (iteratedDerivWithin (n - 1) u (Icc 0 b)) (uIcc 0 b) := by
      rw [uIcc_of_le hb.le]
      exact (hu.1 (n - 1) (Nat.sub_lt hn zero_lt_one)).continuousOn
    have hg_int : IntervalIntegrable g volume 0 b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hb.le]
      refine hf.sub (integrable_finsetSum Finset.univ fun j _ ↦ ?_)
      have hcont_j : ContinuousOn (iteratedDerivWithin (n - 1 - (j : ℕ)) u (Icc 0 b)) (Icc 0 b) :=
        (hu.1 (n - 1 - (j : ℕ)) (by omega)).continuousOn
      exact ((ha j).mul
        (PeanoBaker.isBoundedIntegrableOn_of_continuousOn hb.le hcont_j)).integrableOn
    have hd_Ioo : ∀ t ∈ Ioo (min 0 b) (max 0 b) \ (∅ : Set ℝ),
        HasDerivAt (iteratedDerivWithin (n - 1) u (Icc 0 b)) (g t) t := by
      intro t ht
      have ht_Ioo : t ∈ Ioo 0 b := by
        simpa only [min_eq_left hb.le, max_eq_right hb.le, sdiff_empty] using ht
      have ht_Icc : t ∈ Icc 0 b := Ioo_subset_Icc_self ht_Ioo
      have hdw := (hu.1 (n - 1) (Nat.sub_lt hn zero_lt_one) t ht_Icc).hasDerivWithinAt
      rw [hsucc] at hdw
      exact (hdw.hasDerivAt (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)).congr_deriv
        (eq_sub_of_add_eq (hu.2 t ht_Icc))
    exact hcont_top.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      countable_empty hd_Ioo hg_int
  · rw [ae_restrict_iff' measurableSet_Icc]
    have hne0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
    have hneb : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [hne0, hneb] with x hx0 hxb hx
    have hx_Ioo : x ∈ Ioo 0 b := ⟨hx.1.lt_of_ne' hx0, hx.2.lt_of_ne hxb⟩
    have hdw := (hu.1 (n - 1) (Nat.sub_lt hn zero_lt_one) x hx).hasDerivWithinAt
    rw [hsucc] at hdw
    exact (hdw.hasDerivAt (Icc_mem_nhds hx_Ioo.1 hx_Ioo.2)).congr_deriv
      (eq_sub_of_add_eq (hu.2 x hx))

private lemma ac_and_ae_hasDerivAt_of_differentiableOn_hasDerivWithinAt {𝕜 : Type*} [RCLike 𝕜]
    {v w : ℝ → 𝕜} {b : ℝ} (hb : 0 < b) (hw : ContinuousOn w (Icc 0 b))
    (hd : ∀ x ∈ Icc 0 b, HasDerivWithinAt v (w x) (Icc 0 b) x) :
    AbsolutelyContinuousOnInterval v 0 b ∧
      ∀ᵐ x ∂volume.restrict (Icc 0 b), HasDerivAt v (w x) x := by
  have hv_cont : ContinuousOn v (uIcc 0 b) := by
    rw [uIcc_of_le hb.le]
    exact fun x hx ↦ (hd x hx).continuousWithinAt
  have hw_int : IntervalIntegrable w volume 0 b :=
    hw.intervalIntegrable_of_Icc hb.le
  have hd_Ioo : ∀ x ∈ Ioo 0 b, HasDerivAt v (w x) x := fun x hx ↦
    (hd x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  refine ⟨hv_cont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
    (fun x hx ↦ hd_Ioo x (by simpa only [min_eq_left hb.le, max_eq_right hb.le, sdiff_empty]
      using hx)) hw_int, ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  have hne0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
  have hneb : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [hne0, hneb] with x hx0 hxb hx
  exact hd_Ioo x ⟨hx.1.lt_of_ne' hx0, hx.2.lt_of_ne hxb⟩

/-- **Exact Carathéodory equivalence between Eq. (1) and Eq. (2) on `[0, b]`**:
for `0 < n`, `0 < b`, bounded integrable coefficients `a j`, and Bochner integrable forcing `f` on
`[0, b]`, `u` satisfies `IsScalarLinearODESolOn a f b u` if and only if its companion jet column
`companionVector n (Icc 0 b) u` is absolutely continuous on `[0, b]` and satisfies the matrix ODE
`HasDerivAt U (companionMatrix a x * U x + companionForcing f x) x` for a.e. `x ∈ [0, b]`. -/
theorem isScalarLinearODESolOn_iff_companion {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {a : Fin n → ℝ → 𝕜} {f : ℝ → 𝕜} {b : ℝ} {u : ℝ → 𝕜}
    (hn : 0 < n) (hb : 0 < b)
    (ha : ∀ j : Fin n, PeanoBaker.IsBoundedIntegrableOn (a j) 0 b)
    (hf : IntegrableOn f (Icc 0 b) volume) :
    IsScalarLinearODESolOn a f b u ↔
      (AbsolutelyContinuousOnInterval (companionVector n (Icc 0 b) u) 0 b ∧
        ∀ᵐ x ∂volume.restrict (Icc 0 b),
          HasDerivAt (companionVector n (Icc 0 b) u)
            (companionMatrix a x * companionVector n (Icc 0 b) u x + companionForcing f x) x) := by
  constructor
  · rintro ⟨hdiff, hac_top, hae_top⟩
    have hcont_all : ∀ m < n, ContinuousOn (iteratedDerivWithin m u (Icc 0 b)) (Icc 0 b) := by
      intro m hm
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hm) with hlt | rfl
      · exact (hdiff m hlt).continuousOn
      · exact hac_top.continuousOn.mono (uIcc_of_le hb.le).symm.subset
    have hac_entry : ∀ i : Fin n, ∀ c : Fin 1,
        AbsolutelyContinuousOnInterval (fun x ↦ companionVector n (Icc 0 b) u x i c) 0 b ∧
          ∀ᵐ x ∂volume.restrict (Icc 0 b),
            HasDerivAt (fun s ↦ companionVector n (Icc 0 b) u s i c)
              ((companionMatrix a x * companionVector n (Icc 0 b) u x +
                companionForcing (n := n) f x) i c) x := by
      intro i c
      have hc : c = 0 := Subsingleton.elim c 0
      subst hc
      by_cases h0 : (i : ℕ) = 0
      · have hi : n - 1 - (i : ℕ) = n - 1 := by omega
        have hfun : (fun s ↦ companionVector n (Icc 0 b) u s i 0) =
            iteratedDerivWithin (n - 1) u (Icc 0 b) := by ext s; simp [hi]
        rw [hfun]
        refine ⟨hac_top, ?_⟩
        filter_upwards [hae_top] with x hx
        rw [companionRHS_apply (a := a) (f := f)]
        simpa only [h0, ↓reduceIte, companionVector_apply] using hx
      · set k := n - 1 - (i : ℕ)
        have hi_lt : (i : ℕ) < n := i.isLt
        have hk_lt : k < n - 1 := by omega
        have hk1_lt : k + 1 < n := by omega
        have hfun : (fun s ↦ companionVector n (Icc 0 b) u s i 0) =
            iteratedDerivWithin k u (Icc 0 b) := rfl
        rw [hfun]
        have hd_k : ∀ x ∈ Icc 0 b,
            HasDerivWithinAt (iteratedDerivWithin k u (Icc 0 b))
              (iteratedDerivWithin (k + 1) u (Icc 0 b) x) (Icc 0 b) x := fun x hx ↦ by
          have hd := (hdiff k hk_lt x hx).hasDerivWithinAt
          rwa [← iteratedDerivWithin_succ] at hd
        obtain ⟨hac_k, hae_k⟩ := ac_and_ae_hasDerivAt_of_differentiableOn_hasDerivWithinAt hb
          (hcont_all (k + 1) hk1_lt) hd_k
        refine ⟨hac_k, ?_⟩
        filter_upwards [hae_k] with x hx
        rw [companionRHS_apply (a := a) (f := f)]
        have hk1_eq : k + 1 = n - 1 - ((i : ℕ) - 1) := by omega
        simpa only [h0, ↓reduceIte, companionVector_apply, Fin.val_mk, ← hk1_eq] using hx
    refine ⟨absolutelyContinuousOnInterval_matrix_iff.mpr fun i c ↦ (hac_entry i c).1, ?_⟩
    have hae_all : ∀ᵐ x ∂volume.restrict (Icc 0 b), ∀ i : Fin n, ∀ c : Fin 1,
        HasDerivAt (fun s ↦ companionVector n (Icc 0 b) u s i c)
          ((companionMatrix a x * companionVector n (Icc 0 b) u x +
            companionForcing (n := n) f x) i c) x :=
      eventually_all.mpr fun i ↦ eventually_all.mpr fun c ↦ (hac_entry i c).2
    filter_upwards [hae_all] with x hx
    exact hasDerivAt_matrix_iff.mpr hx
  · rintro ⟨hac, hae⟩
    have hU_cont : ContinuousOn (companionVector n (Icc 0 b) u) (Icc 0 b) :=
      hac.continuousOn.mono (uIcc_of_le hb.le).symm.subset
    have hint_rhs := integrableOn_companionRHS ha hf hb.le hU_cont
    have hvolterra :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hb.le hint_rhs).mp ⟨hac, hae⟩
    refine ⟨fun k hk x hx ↦ ?_, ?_, ?_⟩
    · let i : Fin n := ⟨n - 1 - k, by omega⟩
      have hi0 : (i : ℕ) ≠ 0 := by dsimp [i]; omega
      have h_iv : IntervalIntegrable
          (fun s ↦ companionMatrix a s * companionVector n (Icc 0 b) u s +
            companionForcing (n := n) f s) volume 0 b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).mpr hint_rhs
      have hentry_eq : ∀ y ∈ Icc 0 b,
          iteratedDerivWithin k u (Icc 0 b) y =
            iteratedDerivWithin k u (Icc 0 b) 0 +
              ∫ s in (0 : ℝ)..y, iteratedDerivWithin (k + 1) u (Icc 0 b) s := by
        intro y hy
        have hmat := congrArg (fun M : Matrix (Fin n) (Fin 1) 𝕜 ↦ M i 0) (hvolterra y hy)
        have hsub_iv := h_iv.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hb.le ▸ hy))
        rw [Matrix.add_apply, intervalIntegral_matrix_apply hsub_iv i 0,
          companionVector_apply, companionVector_apply] at hmat
        have hi_k : n - 1 - (i : ℕ) = k := by dsimp [i]; omega
        have hi_k1 : n - 1 - ((i : ℕ) - 1) = k + 1 := by dsimp [i]; omega
        rw [hi_k] at hmat
        rw [hmat]
        congr 1
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [companionRHS_apply (a := a) (f := f)]
        simp only [hi0, ↓reduceIte, companionVector_apply, hi_k1]
      have hcont_k1 : ContinuousOn (iteratedDerivWithin (k + 1) u (Icc 0 b)) (Icc 0 b) := by
        let i' : Fin n := ⟨n - 1 - (k + 1), by omega⟩
        have hi' : n - 1 - (i' : ℕ) = k + 1 := by dsimp [i']; omega
        have hc_i' : ContinuousOn (fun s ↦ companionVector n (Icc 0 b) u s i' 0) (Icc 0 b) :=
          (continuousOn_matrix_iff.mp hU_cont) i' 0
        simpa only [companionVector_apply, hi'] using hc_i'
      have hfact : Fact (x ∈ Icc 0 b) := ⟨hx⟩
      have hint_d := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 b) (t := Icc 0 b)
        (hcont_k1.intervalIntegrable_of_Icc hb.le |>.mono_set
          (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hb.le ▸ hx)))
        (hcont_k1.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hcont_k1 x hx)
      have hdw := (hint_d.const_add (iteratedDerivWithin k u (Icc 0 b) 0)).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall hentry_eq) (hentry_eq x hx)
      exact hdw.differentiableWithinAt
    · have hac0 := (absolutelyContinuousOnInterval_matrix_iff.mp hac) ⟨0, hn⟩ 0
      simpa only [companionVector_apply, Fin.val_mk, Nat.sub_zero] using hac0
    · filter_upwards [hae] with x hx
      have hx0 := (hasDerivAt_matrix_iff.mp hx) ⟨0, hn⟩ 0
      rw [companionRHS_apply (a := a) (f := f)] at hx0
      simpa only [Fin.val_mk, ↓reduceIte, companionVector_apply, Nat.sub_zero] using hx0

/-- **Carathéodory solution extraction from Eq. (2) to Eq. (1) on `[0, b]`**: for
`0 < n`, `0 < b`, bounded integrable coefficients `a j`, and Bochner integrable forcing `f` on
`[0, b]`, if `U` is continuous on `[0, b]` and satisfies the Volterra integral equation
`U x = U 0 + ∫ s in 0..x, (companionMatrix a s * U s + companionForcing f s)` on `[0, b]`, then
its bottom entry `u x := U x ⟨n - 1, _⟩ 0` satisfies `EqOn U (companionVector n (Icc 0 b) u)
(Icc 0 b)` and `IsScalarLinearODESolOn a f b u`. -/
theorem companion_caratheodory_extract {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {a : Fin n → ℝ → 𝕜} {f : ℝ → 𝕜} {b : ℝ} {U : ℝ → Matrix (Fin n) (Fin 1) 𝕜}
    (hn : 0 < n) (hb : 0 < b)
    (ha : ∀ j : Fin n, PeanoBaker.IsBoundedIntegrableOn (a j) 0 b)
    (hf : IntegrableOn f (Icc 0 b) volume)
    (hU_cont : ContinuousOn U (Icc 0 b))
    (hU_int : ∀ x ∈ Icc 0 b,
      U x = U 0 + ∫ s in (0 : ℝ)..x, (companionMatrix a s * U s + companionForcing f s)) :
    let u : ℝ → 𝕜 := fun x ↦ U x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 0
    EqOn U (companionVector n (Icc 0 b) u) (Icc 0 b) ∧ IsScalarLinearODESolOn a f b u := by
  intro u
  have hud : UniqueDiffOn ℝ (Icc 0 b) := uniqueDiffOn_Icc hb
  have hint_rhs := integrableOn_companionRHS ha hf hb.le hU_cont
  have h_iv : IntervalIntegrable
      (fun s ↦ companionMatrix a s * U s + companionForcing (n := n) f s) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).mpr hint_rhs
  have hU_ac_ae :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hb.le hint_rhs).mpr hU_int
  have hjet : ∀ k : ℕ, ∀ hk : k < n,
      EqOn (fun x ↦ U x ⟨n - 1 - k, by omega⟩ 0)
        (iteratedDerivWithin k u (Icc 0 b)) (Icc 0 b) := by
    intro k
    induction k with
    | zero =>
      intro _ _ _
      simp [u]
    | succ k ih =>
      intro hk
      have hk0 : k < n := Nat.lt_of_succ_lt hk
      have ihk := ih hk0
      let idx : Fin n := ⟨n - 1 - k, by omega⟩
      let idx' : Fin n := ⟨n - 1 - (k + 1), by omega⟩
      have hidx_ne : (idx : ℕ) ≠ 0 := by dsimp [idx]; omega
      have hsub_idx : (⟨(idx : ℕ) - 1,
          Nat.lt_of_le_of_lt (Nat.sub_le (idx : ℕ) 1) idx.isLt⟩ : Fin n) =
          idx' := by ext; dsimp [idx, idx']; omega
      have hentry_volterra : ∀ y ∈ Icc 0 b,
          U y idx 0 = U 0 idx 0 + ∫ s in (0 : ℝ)..y, U s idx' 0 := by
        intro y hy
        have hmat := congrArg (fun M : Matrix (Fin n) (Fin 1) 𝕜 ↦ M idx 0) (hU_int y hy)
        have hsub_iv := h_iv.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hb.le ▸ hy))
        rw [Matrix.add_apply, intervalIntegral_matrix_apply hsub_iv idx 0] at hmat
        rw [hmat]
        congr 1
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [companionRHS_apply (a := a) (f := f)]
        simp only [hidx_ne, ↓reduceIte, hsub_idx]
      have hcont_idx' : ContinuousOn (fun s ↦ U s idx' 0) (Icc 0 b) :=
        (continuousOn_matrix_iff.mp hU_cont) idx' 0
      intro x hx
      have hfact : Fact (x ∈ Icc 0 b) := ⟨hx⟩
      have hint_d := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 b) (t := Icc 0 b)
        (hcont_idx'.intervalIntegrable_of_Icc hb.le |>.mono_set
          (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hb.le ▸ hx)))
        (hcont_idx'.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hcont_idx' x hx)
      have hdw := (hint_d.const_add (U 0 idx 0)).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall hentry_volterra) (hentry_volterra x hx)
      have hd_eq : derivWithin (fun y ↦ U y idx 0) (Icc 0 b) x = U x idx' 0 :=
        hdw.derivWithin (hud x hx)
      rw [iteratedDerivWithin_succ, ← derivWithin_congr ihk (ihk hx)]
      exact hd_eq.symm
  have heqOn : EqOn U (companionVector n (Icc 0 b) u) (Icc 0 b) := by
    intro x hx
    ext i c
    have hc : c = 0 := Subsingleton.elim c 0
    subst hc
    have hi_lt : (i : ℕ) < n := i.isLt
    have hk_lt : n - 1 - (i : ℕ) < n := by omega
    have hi_eq : (⟨n - 1 - (n - 1 - (i : ℕ)), by omega⟩ : Fin n) = i := by
      apply Fin.ext
      dsimp only
      omega
    have hval := hjet (n - 1 - (i : ℕ)) hk_lt hx
    dsimp only at hval
    rw [hi_eq] at hval
    simpa only [companionVector_apply] using hval
  refine ⟨heqOn, (isScalarLinearODESolOn_iff_companion hn hb ha hf).mpr ?_⟩
  have hcomp_ac : AbsolutelyContinuousOnInterval (companionVector n (Icc 0 b) u) 0 b :=
    hU_ac_ae.1.congr (by rwa [uIcc_of_le hb.le])
  refine ⟨hcomp_ac, ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  have hne0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
  have hneb : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hU_ac_ae.2, hne0, hneb]
    with x hxU hx0 hxb hx
  have hx_Ioo : x ∈ Ioo 0 b := ⟨hx.1.lt_of_ne' hx0, hx.2.lt_of_ne hxb⟩
  have hev : U =ᶠ[𝓝 x] companionVector n (Icc 0 b) u := by
    filter_upwards [Ioo_mem_nhds hx_Ioo.1 hx_Ioo.2] with y hy
    exact heqOn (Ioo_subset_Icc_self hy)
  have hd_comp := hxU hx
  rw [heqOn hx] at hd_comp
  exact hd_comp.congr_of_eventuallyEq hev.symm

end RegularityHelpers

/-! ### 4. Nontrivial $n = 2$ non-constant witness on $[0, 1]$ -/

section Witness

/-- Coefficient family `(a_0(x), a_1(x)) = (0, 1)` for the second-order harmonic oscillator
`u'' + u = 0`. -/
@[expose] def harmonicCompanionCoeff : Fin 2 → ℝ → ℝ :=
  fun j _ ↦ if (j : ℕ) = 0 then 0 else 1

@[simp, grind =]
theorem harmonicCompanionCoeff_apply (j : Fin 2) (x : ℝ) :
    harmonicCompanionCoeff j x = if (j : ℕ) = 0 then 0 else 1 := rfl

/-- Non-constant $n = 2$ classical witness: `Real.cos` solves `u'' + u = 0` on `[0, 1]` in the
sense of `ODE.IsClassicalScalarODESolOn`. -/
theorem isClassicalScalarODESolOn_cos :
    IsClassicalScalarODESolOn harmonicCompanionCoeff (fun _ ↦ 0) 1 Real.cos := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h0 : EqOn (iteratedDerivWithin 0 Real.cos (Icc 0 1)) Real.cos (Icc 0 1) := by
    intro x _; simp
  have h1 : EqOn (iteratedDerivWithin 1 Real.cos (Icc 0 1)) (-Real.sin) (Icc 0 1) := by
    intro x hx
    rw [iteratedDerivWithin_one]
    exact ((Real.hasDerivAt_cos x).hasDerivWithinAt).derivWithin (hud x hx)
  have h2 : EqOn (iteratedDerivWithin 2 Real.cos (Icc 0 1)) (-Real.cos) (Icc 0 1) := by
    intro x hx
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ,
      derivWithin_congr h1 (h1 hx)]
    exact (((Real.hasDerivAt_sin x).neg).hasDerivWithinAt).derivWithin (hud x hx)
  refine ⟨fun k hk ↦ ?_, fun x hx ↦ ?_⟩
  · interval_cases k
    · exact Real.differentiable_cos.differentiableOn.congr h0
    · exact Real.differentiable_sin.neg.differentiableOn.congr h1
  · rw [h2 hx, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, harmonicCompanionCoeff_apply, ↓reduceIte, one_ne_zero,
      Nat.sub_self, zero_mul, one_mul, zero_add, iteratedDerivWithin_zero, Pi.neg_apply]
    ring

/-- The companion derivative jet `companionVector 2 (Icc 0 1) Real.cos` satisfies the $2 \times 2$
matrix ODE `U' = A U + F` pointwise within `[0, 1]`, and is non-constant (`cos 1 ≠ cos 0`). -/
theorem hasDerivWithinAt_companionVector_cos :
    (∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (companionVector 2 (Icc 0 1) Real.cos)
        (companionMatrix harmonicCompanionCoeff x * companionVector 2 (Icc 0 1) Real.cos x +
          companionForcing (fun _ ↦ (0 : ℝ)) x)
        (Icc 0 1) x) ∧
      Real.cos 1 ≠ Real.cos 0 := by
  refine ⟨(isClassicalScalarODESolOn_iff_companion (by decide) zero_lt_one).mp
    isClassicalScalarODESolOn_cos, ?_⟩
  rw [Real.cos_zero]
  have hle : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hlt : Real.cos 1 < Real.cos 0 :=
    Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hle zero_lt_one
  rw [Real.cos_zero] at hlt
  exact ne_of_lt hlt

end Witness

end ODE

end

end Papers.arxiv_1006_4804

end
