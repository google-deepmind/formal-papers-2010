module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian Dong, Xiaoying Wang, Shugong Zhang,
   Peng Li, "Bivariate Quasi-Tower Sets and Their Associated Lagrange Interpolation Bases",
   arXiv:1003.2493 (v2), https://arxiv.org/abs/1003.2493v2. Original paper copyright (c) 2010 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.Data.Finsupp.MonomialOrder.DegRevLex
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

/-!
# Bivariate Interpolation Bases, Lower Sets, and Monomial Orders

This module formalizes the bivariate polynomial interpolation framework (Section 1), finite lower
subsets of `ℕ × ℕ` (Section 2), and the monomial order characterizations from Tian Dong, Xiaoying
Wang, Shugong Zhang, and Peng Li, *Bivariate Quasi-Tower Sets and Their Associated Lagrange
Interpolation Bases* (`arXiv:1003.2493v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1003_2493.mkPt`, `Papers.arxiv_1003_2493.bivariateExp`,
  `Papers.arxiv_1003_2493.bivariateMonomial`, `Papers.arxiv_1003_2493.invLex`,
  `Papers.arxiv_1003_2493.leadingMonomial`, `Papers.arxiv_1003_2493.polyLT`:
  bivariate points, exponent pairs, monomials, inverse lexicographic order, and leading-bidegree
  comparison.
* `Papers.arxiv_1003_2493.IsLagrangeInterpolant`,
  `Papers.arxiv_1003_2493.groebnerEscalierExp`, `Papers.arxiv_1003_2493.groebnerEscalier`,
  `Papers.arxiv_1003_2493.interpSpace`, `Papers.arxiv_1003_2493.IsDRIMB`,
  `Papers.arxiv_1003_2493.IsNewtonBasisOn`, `Papers.arxiv_1003_2493.IsDRINB`,
  `Papers.arxiv_1003_2493.IsStrictlyOrderedDRINB`:
  degree-reducing interpolation spaces, monomial bases, Newton bases, and the evaluation
  isomorphism `quotientVanishingIdealEquiv` / `interpSpaceEquiv`.
* `Papers.arxiv_1003_2493.rectExp`, `Papers.arxiv_1003_2493.IsLowerFinset`,
  `Papers.arxiv_1003_2493.lowerSetLx`, `Papers.arxiv_1003_2493.lowerSetLy`:
  finite lower subsets of `ℕ × ℕ` and their unique row/column profile representations.

## Source correspondence

* Section 1 (Equation (1), lines 152–180): `IsLagrangeInterpolant`,
  `groebnerEscalier`, `interpSpace`, `IsDRIMB`, `IsNewtonBasisOn`, `IsDRINB`,
  `IsStrictlyOrderedDRINB`, `quotientVanishingIdealEquiv`, `interpSpaceEquiv`,
  `existsUnique_mem_interpSpace_isLagrangeInterpolant`.
* Section 2 (lines 215–290): `bivariateExp`, `bivariateMonomial`, `invLex`,
  `leadingMonomial`, `polyLT`, `rectExp`, `IsLowerFinset`, `lowerSetLx`, `lowerSetLy`,
  `existsUnique_lowerSetLx_of_isLowerFinset`, `existsUnique_lowerSetLy_of_isLowerFinset`.

## Formalization notes

* None in this foundational module; see `Papers/arxiv_1003_2493/README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1003_2493

open scoped MonomialOrder

/-! ### Bivariate Points, Exponents, Monomials, and Monomial Orders -/

section PointsAndMonomials

/-- Construct a point `(x, y)` in the affine plane `Fin 2 → F`. -/
def mkPt {F : Type*} (x y : F) : Fin 2 → F := ![x, y]

theorem mkPt_def {F : Type*} (x y : F) : mkPt x y = ![x, y] := rfl

@[simp, grind =]
theorem mkPt_zero {F : Type*} (x y : F) : mkPt x y 0 = x := rfl

@[simp, grind =]
theorem mkPt_one {F : Type*} (x y : F) : mkPt x y 1 = y := rfl

@[simp]
theorem mkPt_inj {F : Type*} {x₁ y₁ x₂ y₂ : F} :
    mkPt x₁ y₁ = mkPt x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨hx, hy⟩ ↦ by subst hx hy; rfl⟩

@[simp]
theorem mkPt_eta {F : Type*} (p : Fin 2 → F) : mkPt (p 0) (p 1) = p := by
  funext k; fin_cases k <;> rfl

/-- Coordinate swap `(x, y) ↦ (y, x)` on `Fin 2 → F`. -/
def swapPt {F : Type*} (p : Fin 2 → F) : Fin 2 → F := mkPt (p 1) (p 0)

@[simp] theorem swapPt_zero {F : Type*} (p : Fin 2 → F) : swapPt p 0 = p 1 := rfl
@[simp] theorem swapPt_one {F : Type*} (p : Fin 2 → F) : swapPt p 1 = p 0 := rfl
@[simp] theorem swapPt_swapPt {F : Type*} (p : Fin 2 → F) : swapPt (swapPt p) = p := mkPt_eta p
theorem swapPt_injective {F : Type*} : Function.Injective (swapPt (F := F)) :=
  Function.Involutive.injective swapPt_swapPt

/-- Coordinate-swapped point set `{(y, x) : (x, y) ∈ Ξ}`. -/
def swapFinset {F : Type*} (Ξ : Finset (Fin 2 → F)) : Finset (Fin 2 → F) :=
  Ξ.map ⟨swapPt, swapPt_injective⟩

@[simp]
theorem mem_swapFinset {F : Type*} {Ξ : Finset (Fin 2 → F)} {p : Fin 2 → F} :
    p ∈ swapFinset Ξ ↔ swapPt p ∈ Ξ := by
  simp only [swapFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨q, hq, hqp⟩ ↦ by simpa [← hqp] using hq, fun hp ↦ ⟨swapPt p, hp, swapPt_swapPt p⟩⟩

@[simp]
theorem swapFinset_swapFinset {F : Type*} (Ξ : Finset (Fin 2 → F)) :
    swapFinset (swapFinset Ξ) = Ξ := by ext p; simp

@[simp]
theorem card_swapFinset {F : Type*} (Ξ : Finset (Fin 2 → F)) :
    (swapFinset Ξ).card = Ξ.card := Finset.card_map _

@[simp]
theorem swapFinset_nonempty {F : Type*} {Ξ : Finset (Fin 2 → F)} :
    (swapFinset Ξ).Nonempty ↔ Ξ.Nonempty := Finset.map_nonempty

/-- The bivariate exponent `(i, j)` in `Fin 2 →₀ ℕ` representing `x^i y^j`. -/
noncomputable def bivariateExp (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

theorem bivariateExp_def (i j : ℕ) :
    bivariateExp i j = Finsupp.single 0 i + Finsupp.single 1 j := rfl

@[simp, grind =] theorem bivariateExp_zero_apply (i j : ℕ) : bivariateExp i j 0 = i := by
  simp [bivariateExp]
@[simp, grind =] theorem bivariateExp_one_apply (i j : ℕ) : bivariateExp i j 1 = j := by
  simp [bivariateExp]
@[simp, grind =] theorem bivariateExp_zero_zero : bivariateExp 0 0 = 0 := by simp [bivariateExp]

@[simp]
theorem bivariateExp_add (i₁ j₁ i₂ j₂ : ℕ) :
    bivariateExp i₁ j₁ + bivariateExp i₂ j₂ = bivariateExp (i₁ + i₂) (j₁ + j₂) := by
  ext k; fin_cases k <;> simp

@[simp]
theorem bivariateExp_le_iff {i₁ j₁ i₂ j₂ : ℕ} :
    bivariateExp i₁ j₁ ≤ bivariateExp i₂ j₂ ↔ i₁ ≤ i₂ ∧ j₁ ≤ j₂ := by
  rw [Finsupp.le_def]; simp [Fin.forall_fin_two]

@[simp]
theorem bivariateExp_inj {i₁ j₁ i₂ j₂ : ℕ} :
    bivariateExp i₁ j₁ = bivariateExp i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hi, hj⟩ ↦ by subst hi hj; rfl⟩
  · simpa using DFunLike.congr_fun h 0
  · simpa using DFunLike.congr_fun h 1

@[simp]
theorem bivariateExp_apply_zero_one (α : Fin 2 →₀ ℕ) : bivariateExp (α 0) (α 1) = α := by
  ext k; fin_cases k <;> simp

@[simp]
theorem degree_bivariateExp (i j : ℕ) : (bivariateExp i j).degree = i + j := by
  simp [bivariateExp]

/-- Equivalence between exponent pairs `ℕ × ℕ` and `Fin 2 →₀ ℕ`. -/
noncomputable def bivariateExpEquiv : ℕ × ℕ ≃ (Fin 2 →₀ ℕ) where
  toFun p := bivariateExp p.1 p.2
  invFun α := (α 0, α 1)
  left_inv p := by simp
  right_inv α := by simp

@[simp] theorem bivariateExpEquiv_apply (p : ℕ × ℕ) :
    bivariateExpEquiv p = bivariateExp p.1 p.2 := rfl
@[simp] theorem bivariateExpEquiv_symm_apply (α : Fin 2 →₀ ℕ) :
    bivariateExpEquiv.symm α = (α 0, α 1) := rfl

/-- The bivariate monomial `x^i y^j` in `MvPolynomial (Fin 2) R`. -/
noncomputable def bivariateMonomial {R : Type*} [CommSemiring R] (i j : ℕ) :
    MvPolynomial (Fin 2) R :=
  MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j

theorem bivariateMonomial_def {R : Type*} [CommSemiring R] (i j : ℕ) :
    bivariateMonomial (R := R) i j = MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j := rfl

theorem bivariateMonomial_eq_monomial {R : Type*} [CommSemiring R] (i j : ℕ) :
    bivariateMonomial (R := R) i j = MvPolynomial.monomial (bivariateExp i j) 1 := by
  rw [bivariateMonomial_def, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, bivariateExp_def]

@[simp, grind =]
theorem eval_bivariateMonomial {R : Type*} [CommSemiring R] (p : Fin 2 → R) (i j : ℕ) :
    MvPolynomial.eval p (bivariateMonomial i j) = p 0 ^ i * p 1 ^ j := by
  simp [bivariateMonomial]

@[simp]
theorem degree_bivariateMonomial {R : Type*} [CommSemiring R] [Nontrivial R]
    (m : MonomialOrder (Fin 2)) (i j : ℕ) :
    m.degree (bivariateMonomial (R := R) i j) = bivariateExp i j := by
  classical
  rw [bivariateMonomial_eq_monomial, m.degree_monomial, ite_eq_right_iff.2 (by simp)]

/-- Inverse lexicographic monomial order on `Fin 2 →₀ ℕ`, comparing `α 1` first and `α 0`
second. -/
noncomputable def invLex : MonomialOrder (Fin 2) where
  syn := (MonomialOrder.lex (σ := Fin 2)).syn
  toSyn := (Finsupp.domCongr (Equiv.swap (0 : Fin 2) 1)).trans MonomialOrder.lex.toSyn
  toSyn_monotone a b hab := by
    apply MonomialOrder.lex.toSyn_monotone
    intro k
    exact hab (Equiv.swap (0 : Fin 2) 1 k)

theorem lex_lt_iff_fin2 {α β : Fin 2 →₀ ℕ} :
    α ≺[MonomialOrder.lex] β ↔ α 0 < β 0 ∨ (α 0 = β 0 ∧ α 1 < β 1) := by
  rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
  simp only [ofLex_toLex]
  constructor
  · rintro ⟨k, hk_eq, hk_lt⟩
    fin_cases k
    · exact Or.inl hk_lt
    · exact Or.inr ⟨hk_eq 0 Fin.zero_lt_one, hk_lt⟩
  · rintro (h0 | ⟨h0, h1⟩)
    · exact ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), h0⟩
    · refine ⟨1, fun j hj ↦ ?_, h1⟩
      have hj0 : j = 0 := by omega
      subst hj0; exact h0

theorem lex_le_iff_fin2 {α β : Fin 2 →₀ ℕ} :
    α ≼[MonomialOrder.lex] β ↔ α 0 < β 0 ∨ (α 0 = β 0 ∧ α 1 ≤ β 1) := by
  rw [le_iff_lt_or_eq, (MonomialOrder.lex (σ := Fin 2)).toSyn.injective.eq_iff, lex_lt_iff_fin2]
  have heq : α = β ↔ α 0 = β 0 ∧ α 1 = β 1 := by
    rw [← bivariateExp_apply_zero_one α, ← bivariateExp_apply_zero_one β, bivariateExp_inj]
    simp
  rw [heq]; omega

theorem invLex_lt_iff {α β : Fin 2 →₀ ℕ} :
    α ≺[invLex] β ↔ α 1 < β 1 ∨ (α 1 = β 1 ∧ α 0 < β 0) := by
  have hlt : α ≺[invLex] β ↔
      (Finsupp.domCongr (Equiv.swap (0 : Fin 2) 1) α) ≺[MonomialOrder.lex]
        (Finsupp.domCongr (Equiv.swap (0 : Fin 2) 1) β) :=
    Iff.rfl
  rw [hlt, lex_lt_iff_fin2]
  simp [Finsupp.domCongr_apply]

theorem invLex_le_iff {α β : Fin 2 →₀ ℕ} :
    α ≼[invLex] β ↔ α 1 < β 1 ∨ (α 1 = β 1 ∧ α 0 ≤ β 0) := by
  rw [le_iff_lt_or_eq, invLex.toSyn.injective.eq_iff, invLex_lt_iff]
  have heq : α = β ↔ α 0 = β 0 ∧ α 1 = β 1 := by
    rw [← bivariateExp_apply_zero_one α, ← bivariateExp_apply_zero_one β, bivariateExp_inj]
    simp
  rw [heq]; omega

@[simp] theorem bivariateExp_lt_lex_iff {m n i j : ℕ} :
    bivariateExp m n ≺[MonomialOrder.lex] bivariateExp i j ↔ m < i ∨ (m = i ∧ n < j) := by
  simp [lex_lt_iff_fin2]
@[simp] theorem bivariateExp_le_lex_iff {m n i j : ℕ} :
    bivariateExp m n ≼[MonomialOrder.lex] bivariateExp i j ↔ m < i ∨ (m = i ∧ n ≤ j) := by
  simp [lex_le_iff_fin2]
@[simp] theorem bivariateExp_lt_invLex_iff {m n i j : ℕ} :
    bivariateExp m n ≺[invLex] bivariateExp i j ↔ n < j ∨ (n = j ∧ m < i) := by
  simp [invLex_lt_iff]
@[simp] theorem bivariateExp_le_invLex_iff {m n i j : ℕ} :
    bivariateExp m n ≼[invLex] bivariateExp i j ↔ n < j ∨ (n = j ∧ m ≤ i) := by
  simp [invLex_le_iff]

@[simp]
theorem bivariateExp_lt_degLex_iff {m n i j : ℕ} :
    bivariateExp m n ≺[MonomialOrder.degLex] bivariateExp i j ↔
      m + n < i + j ∨ (m + n = i + j ∧ m < i) := by
  rw [MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]
  simp only [ofDegLex_toDegLex, degree_bivariateExp]
  rw [← MonomialOrder.lex_lt_iff, bivariateExp_lt_lex_iff]; omega

@[simp]
theorem bivariateExp_le_degLex_iff {m n i j : ℕ} :
    bivariateExp m n ≼[MonomialOrder.degLex] bivariateExp i j ↔
      m + n < i + j ∨ (m + n = i + j ∧ m ≤ i) := by
  rw [le_iff_lt_or_eq, (MonomialOrder.degLex (σ := Fin 2)).toSyn.injective.eq_iff,
    bivariateExp_lt_degLex_iff, bivariateExp_inj]
  omega

@[simp]
theorem bivariateExp_lt_degRevLex_iff {m n i j : ℕ} :
    bivariateExp m n ≺[TauCeti.MonomialOrder.degRevLex] bivariateExp i j ↔
      m + n < i + j ∨ (m + n = i + j ∧ j < n) := by
  rw [TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff_exists]
  simp only [TauCeti.ofDegRevLex_toDegRevLex, degree_bivariateExp]
  refine or_congr_right (and_congr_right fun hdeg ↦ ⟨?_, fun hjn ↦ ?_⟩)
  · rintro ⟨k, hk_eq, hk_lt⟩
    fin_cases k
    · have h1 : n = j := by simpa using hk_eq 1 Fin.zero_lt_one
      have h0 : i < m := by simpa using hk_lt
      omega
    · simpa using hk_lt
  · refine ⟨1, fun l hl ↦ absurd hl (by omega), ?_⟩
    simpa using hjn

@[simp]
theorem bivariateExp_le_degRevLex_iff {m n i j : ℕ} :
    bivariateExp m n ≼[TauCeti.MonomialOrder.degRevLex] bivariateExp i j ↔
      m + n < i + j ∨ (m + n = i + j ∧ j ≤ n) := by
  rw [le_iff_lt_or_eq, (TauCeti.MonomialOrder.degRevLex (σ := Fin 2)).toSyn.injective.eq_iff,
    bivariateExp_lt_degRevLex_iff, bivariateExp_inj]
  omega

/-- Variable ordering `y ≺ x` under lexicographic order. -/
theorem y_lt_x_lex : bivariateExp 0 1 ≺[MonomialOrder.lex] bivariateExp 1 0 := by simp
/-- Variable ordering `y ≺ x` under graded lexicographic order. -/
theorem y_lt_x_degLex : bivariateExp 0 1 ≺[MonomialOrder.degLex] bivariateExp 1 0 := by simp
/-- Variable ordering `y ≺ x` under graded reverse lexicographic order. -/
theorem y_lt_x_degRevLex :
    bivariateExp 0 1 ≺[TauCeti.MonomialOrder.degRevLex] bivariateExp 1 0 := by simp
/-- Under inverse lexicographic order on `(x, y)`, `x ≺ y`. -/
theorem x_lt_y_invLex : bivariateExp 1 0 ≺[invLex] bivariateExp 0 1 := by simp

/-- Monic leading monomial `X^{\delta_\prec(f)}` of a multivariate polynomial `f` with respect to
the monomial order `m`. -/
noncomputable def leadingMonomial {σ R : Type*} [CommSemiring R] (m : MonomialOrder σ)
    (f : MvPolynomial σ R) : MvPolynomial σ R :=
  MvPolynomial.monomial (m.degree f) 1

theorem leadingMonomial_def {σ R : Type*} [CommSemiring R] (m : MonomialOrder σ)
    (f : MvPolynomial σ R) : leadingMonomial m f = MvPolynomial.monomial (m.degree f) 1 := rfl

@[simp]
theorem C_leadingCoeff_mul_leadingMonomial {σ R : Type*} [CommSemiring R] (m : MonomialOrder σ)
    (f : MvPolynomial σ R) :
    MvPolynomial.C (m.leadingCoeff f) * leadingMonomial m f = m.leadingTerm f :=
  m.C_mul_leadingCoeff_monomial_degree f

/-- Strict polynomial comparison by leading exponent: `polyLT m f g` means
`m.degree f ≺[m] m.degree g`. -/
def polyLT {σ R : Type*} [CommSemiring R] (m : MonomialOrder σ)
    (f g : MvPolynomial σ R) : Prop :=
  m.degree f ≺[m] m.degree g

@[simp, grind =]
theorem polyLT_iff {σ R : Type*} [CommSemiring R] {m : MonomialOrder σ}
    {f g : MvPolynomial σ R} : polyLT m f g ↔ m.degree f ≺[m] m.degree g := Iff.rfl

end PointsAndMonomials

/-! ### Bivariate Lagrange Interpolation, Gröbner Escalier, DRIMB, and DRINB -/

section Interpolation

variable {F : Type*} [Field F]

/-- `p` interpolates the prescribed values `val` at every point of `Ξ`. -/
def IsLagrangeInterpolant (Ξ : Finset (Fin 2 → F)) (val : (Fin 2 → F) → F)
    (p : MvPolynomial (Fin 2) F) : Prop :=
  ∀ ξ ∈ Ξ, MvPolynomial.eval ξ p = val ξ

@[simp, grind =]
theorem isLagrangeInterpolant_iff {Ξ : Finset (Fin 2 → F)} {val : (Fin 2 → F) → F}
    {p : MvPolynomial (Fin 2) F} :
    IsLagrangeInterpolant Ξ val p ↔ ∀ ξ ∈ Ξ, MvPolynomial.eval ξ p = val ξ := Iff.rfl

/-- Exponent set of the Gröbner escalier of the vanishing ideal of `Ξ` with respect to `m`. -/
def groebnerEscalierExp (m : MonomialOrder (Fin 2)) (Ξ : Finset (Fin 2 → F)) :
    Set (Fin 2 →₀ ℕ) :=
  m.standardMonomials (MvPolynomial.vanishingIdeal F (Ξ : Set (Fin 2 → F)))

theorem groebnerEscalierExp_def (m : MonomialOrder (Fin 2)) (Ξ : Finset (Fin 2 → F)) :
    groebnerEscalierExp m Ξ =
      m.standardMonomials (MvPolynomial.vanishingIdeal F (Ξ : Set (Fin 2 → F))) := rfl

@[simp]
theorem mem_groebnerEscalierExp_iff {m : MonomialOrder (Fin 2)} {Ξ : Finset (Fin 2 → F)}
    {α : Fin 2 →₀ ℕ} :
    α ∈ groebnerEscalierExp m Ξ ↔
      ∀ p ∈ MvPolynomial.vanishingIdeal F (Ξ : Set (Fin 2 → F)), p ≠ 0 → ¬ m.degree p ≤ α := by
  rw [groebnerEscalierExp_def, MonomialOrder.mem_standardMonomials_iff]

/-- The Gröbner escalier `N_≺(Ξ)` consisting of monic monomials `X^α` for standard exponents `α`
of the vanishing ideal of `Ξ`. -/
noncomputable def groebnerEscalier (m : MonomialOrder (Fin 2)) (Ξ : Finset (Fin 2 → F)) :
    Set (MvPolynomial (Fin 2) F) :=
  (fun α ↦ MvPolynomial.monomial α (1 : F)) '' groebnerEscalierExp m Ξ

theorem groebnerEscalier_def (m : MonomialOrder (Fin 2)) (Ξ : Finset (Fin 2 → F)) :
    groebnerEscalier m Ξ =
      (fun α ↦ MvPolynomial.monomial α (1 : F)) '' groebnerEscalierExp m Ξ := rfl

/-- The degree-reducing interpolation space `P ⊂ F[x, y]` spanned by `groebnerEscalier m Ξ`. -/
noncomputable def interpSpace (m : MonomialOrder (Fin 2)) (Ξ : Finset (Fin 2 → F)) :
    Submodule F (MvPolynomial (Fin 2) F) :=
  MvPolynomial.restrictSupport F (groebnerEscalierExp m Ξ)

theorem interpSpace_def (m : MonomialOrder (Fin 2)) (Ξ : Finset (Fin 2 → F)) :
    interpSpace m Ξ = MvPolynomial.restrictSupport F (groebnerEscalierExp m Ξ) := rfl

@[simp]
theorem mem_interpSpace_iff {m : MonomialOrder (Fin 2)} {Ξ : Finset (Fin 2 → F)}
    {p : MvPolynomial (Fin 2) F} :
    p ∈ interpSpace m Ξ ↔ ↑p.support ⊆ groebnerEscalierExp m Ξ :=
  MvPolynomial.mem_restrictSupport_iff F

/-- `M` is the degree-reducing interpolation monomial basis (DRIMB) on `Ξ` with respect to `m`. -/
def IsDRIMB (m : MonomialOrder (Fin 2)) (Ξ : Finset (Fin 2 → F))
    (M : Set (MvPolynomial (Fin 2) F)) : Prop :=
  M = groebnerEscalier m Ξ

@[simp, grind =]
theorem isDRIMB_iff {m : MonomialOrder (Fin 2)} {Ξ : Finset (Fin 2 → F)}
    {M : Set (MvPolynomial (Fin 2) F)} :
    IsDRIMB m Ξ M ↔ M = groebnerEscalier m Ξ := Iff.rfl

private noncomputable def sepFactor (ξ η : Fin 2 → F) : MvPolynomial (Fin 2) F := by
  classical
  exact if ξ 0 = η 0 then
    MvPolynomial.C ((ξ 1 - η 1)⁻¹) * (MvPolynomial.X 1 - MvPolynomial.C (η 1))
  else
    MvPolynomial.C ((ξ 0 - η 0)⁻¹) * (MvPolynomial.X 0 - MvPolynomial.C (η 0))

private theorem eval_sepFactor_self {ξ η : Fin 2 → F} (hne : ξ ≠ η) :
    MvPolynomial.eval ξ (sepFactor ξ η) = 1 := by
  classical
  unfold sepFactor
  split_ifs with h0
  · have h1 : ξ 1 ≠ η 1 := fun h1 ↦ hne (by rw [← mkPt_eta ξ, ← mkPt_eta η, h0, h1])
    simp [sub_ne_zero.mpr h1]
  · simp [sub_ne_zero.mpr h0]

private theorem eval_sepFactor_other (ξ η : Fin 2 → F) :
    MvPolynomial.eval η (sepFactor ξ η) = 0 := by
  classical
  unfold sepFactor
  split_ifs <;> simp

private noncomputable def lagrangeIndicator (Ξ : Finset (Fin 2 → F)) (ξ : Fin 2 → F) :
    MvPolynomial (Fin 2) F := by
  classical
  exact (Ξ.erase ξ).prod (fun η ↦ sepFactor ξ η)

private theorem eval_lagrangeIndicator {Ξ : Finset (Fin 2 → F)} {ξ η : Fin 2 → F}
    (hη : η ∈ Ξ) :
    MvPolynomial.eval η (lagrangeIndicator Ξ ξ) =
      @ite F (η = ξ) (Classical.propDecidable _) 1 0 := by
  classical
  unfold lagrangeIndicator
  rw [map_prod]
  split_ifs with h
  · subst h
    refine Finset.prod_eq_one fun ζ hζ ↦ eval_sepFactor_self (Finset.ne_of_mem_erase hζ).symm
  · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, hη⟩) (eval_sepFactor_other ξ η)

/-- Evaluation on `Ξ` induces an `F`-linear isomorphism from the coordinate ring quotient
`F[x, y] ⧸ I(Ξ)` onto `Ξ → F`. -/
noncomputable def quotientVanishingIdealEquiv (Ξ : Finset (Fin 2 → F)) :
    (MvPolynomial (Fin 2) F ⧸ MvPolynomial.vanishingIdeal F (Ξ : Set (Fin 2 → F))) ≃ₗ[F]
      (Ξ → F) := by
  let I := MvPolynomial.vanishingIdeal F (Ξ : Set (Fin 2 → F))
  let evAlg : MvPolynomial (Fin 2) F →ₐ[F] (Ξ → F) :=
    AlgHom.pi (fun ξ : Ξ ↦ MvPolynomial.aeval (R := F) ξ.1)
  have hker : ∀ p ∈ I, evAlg p = 0 := by
    intro p hp; ext ξ; exact MvPolynomial.mem_vanishingIdeal_iff.mp hp ξ.1 ξ.2
  let qAlg := Ideal.Quotient.liftₐ I evAlg hker
  refine LinearEquiv.ofBijective qAlg.toLinearMap ⟨?_, ?_⟩
  · intro a b hab
    obtain ⟨pa, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨pb, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.eq, MvPolynomial.mem_vanishingIdeal_iff]
    intro ξ hξ
    have hpt := congrFun hab ⟨ξ, hξ⟩
    change MvPolynomial.aeval ξ pa = MvPolynomial.aeval ξ pb at hpt
    rw [map_sub, sub_eq_zero]
    exact hpt
  · intro v
    classical
    let interpPoly : MvPolynomial (Fin 2) F :=
      ∑ ξ ∈ Ξ.attach, MvPolynomial.C (v ξ) *
        ((Ξ.erase ξ.1).prod fun η ↦
          if ξ.1 0 = η 0 then
            MvPolynomial.C ((ξ.1 1 - η 1)⁻¹) * (MvPolynomial.X 1 - MvPolynomial.C (η 1))
          else
            MvPolynomial.C ((ξ.1 0 - η 0)⁻¹) * (MvPolynomial.X 0 - MvPolynomial.C (η 0)))
    refine ⟨Ideal.Quotient.mk I interpPoly, funext fun η ↦ ?_⟩
    change MvPolynomial.eval η.1 interpPoly = v η
    have heval_sum :
        (∑ ξ ∈ Ξ.attach,
          v ξ * ∏ x ∈ Ξ.erase ξ.1,
            MvPolynomial.eval η.1
              (if ξ.1 0 = x 0 then
                MvPolynomial.C ((ξ.1 1 - x 1)⁻¹) * (MvPolynomial.X 1 - MvPolynomial.C (x 1))
              else
                MvPolynomial.C ((ξ.1 0 - x 0)⁻¹) * (MvPolynomial.X 0 - MvPolynomial.C (x 0)))) =
          v η := by
      rw [Finset.sum_eq_single η]
      · have hprod : ∏ x ∈ Ξ.erase η.1, MvPolynomial.eval η.1
            (if η.1 0 = x 0 then
              MvPolynomial.C ((η.1 1 - x 1)⁻¹) * (MvPolynomial.X 1 - MvPolynomial.C (x 1))
            else
              MvPolynomial.C ((η.1 0 - x 0)⁻¹) *
                (MvPolynomial.X 0 - MvPolynomial.C (x 0))) = 1 := by
          refine Finset.prod_eq_one fun ζ hζ ↦ ?_
          have hne : η.1 ≠ ζ := (Finset.ne_of_mem_erase hζ).symm
          by_cases h0 : η.1 0 = ζ 0
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
            have h1 : η.1 1 ≠ ζ 1 := fun h1 ↦ hne (by rw [← mkPt_eta η.1, ← mkPt_eta ζ, h0, h1])
            rw [map_mul, MvPolynomial.eval_C, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
              inv_mul_cancel₀ (sub_ne_zero.mpr h1)]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
            rw [map_mul, MvPolynomial.eval_C, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
              inv_mul_cancel₀ (sub_ne_zero.mpr h0)]
        rw [hprod, mul_one]
      · intro ξ _ hξη
        have hne : η.1 ≠ ξ.1 := fun h ↦ hξη (Subtype.ext h.symm)
        have hprod : ∏ x ∈ Ξ.erase ξ.1, MvPolynomial.eval η.1
            (if ξ.1 0 = x 0 then
              MvPolynomial.C ((ξ.1 1 - x 1)⁻¹) * (MvPolynomial.X 1 - MvPolynomial.C (x 1))
            else
              MvPolynomial.C ((ξ.1 0 - x 0)⁻¹) *
                (MvPolynomial.X 0 - MvPolynomial.C (x 0))) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, η.2⟩) ?_
          by_cases h0 : ξ.1 0 = η.1 0
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
            rw [map_mul, MvPolynomial.eval_C, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
              sub_self, mul_zero]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
            rw [map_mul, MvPolynomial.eval_C, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
              sub_self, mul_zero]
        rw [hprod, mul_zero]
      · exact fun hmem ↦ absurd (Finset.mem_attach Ξ η) hmem
    dsimp only [interpPoly]
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun ξ _ ↦ ?_) heval_sum
    rw [map_mul, MvPolynomial.eval_C, map_prod]

@[simp]
theorem quotientVanishingIdealEquiv_mk (Ξ : Finset (Fin 2 → F)) (p : MvPolynomial (Fin 2) F)
    (ξ : Ξ) :
    quotientVanishingIdealEquiv Ξ (Ideal.Quotient.mk _ p) ξ = MvPolynomial.eval ξ.1 p :=
  rfl

/-- Evaluation at the points of `Ξ` restricts to an `F`-linear isomorphism from the
degree-reducing interpolation space `interpSpace m Ξ` onto `Ξ → F`. -/
noncomputable def interpSpaceEquiv (m : MonomialOrder (Fin 2)) (Ξ : Finset (Fin 2 → F)) :
    interpSpace m Ξ ≃ₗ[F] (Ξ → F) :=
  ((m.isGroebnerBasis_self
    (MvPolynomial.vanishingIdeal F (Ξ : Set (Fin 2 → F)))).restrictSupportEquivQuotient
    (fun _ _ hg0 ↦ m.isUnit_leadingCoeff.mpr hg0)).trans
    (quotientVanishingIdealEquiv Ξ)

@[simp]
theorem interpSpaceEquiv_apply (m : MonomialOrder (Fin 2)) (Ξ : Finset (Fin 2 → F))
    (p : interpSpace m Ξ) (ξ : Ξ) :
    interpSpaceEquiv m Ξ p ξ = MvPolynomial.eval ξ.1 p.1 := by
  let I := MvPolynomial.vanishingIdeal F (Ξ : Set (Fin 2 → F))
  let r : MvPolynomial.restrictSupport F (m.standardMonomials I) := ⟨p.1, p.2⟩
  change quotientVanishingIdealEquiv Ξ
    ((m.isGroebnerBasis_self I).restrictSupportEquivQuotient
      (fun _ _ hg0 ↦ m.isUnit_leadingCoeff.mpr hg0) r) ξ = _
  rw [MonomialOrder.IsGroebnerBasis.restrictSupportEquivQuotient_apply]
  rfl

/-- For every prescribed value assignment `val`, there exists a unique polynomial in
`interpSpace m Ξ` interpolating `val` on `Ξ`. -/
theorem existsUnique_mem_interpSpace_isLagrangeInterpolant (m : MonomialOrder (Fin 2))
    (Ξ : Finset (Fin 2 → F)) (val : (Fin 2 → F) → F) :
    ∃! p : MvPolynomial (Fin 2) F, p ∈ interpSpace m Ξ ∧ IsLagrangeInterpolant Ξ val p := by
  let target : Ξ → F := fun ξ ↦ val ξ.1
  let q := (interpSpaceEquiv m Ξ).symm target
  refine ⟨q.1, ⟨q.2, fun ξ hξ ↦ ?_⟩, ?_⟩
  · have h := congrFun ((interpSpaceEquiv m Ξ).apply_symm_apply target) ⟨ξ, hξ⟩
    rwa [interpSpaceEquiv_apply] at h
  · rintro p ⟨hp, hinterp⟩
    have heq : interpSpaceEquiv m Ξ ⟨p, hp⟩ = target := by
      ext ξ
      rw [interpSpaceEquiv_apply]
      exact hinterp ξ.1 ξ.2
    exact congrArg Subtype.val ((interpSpaceEquiv m Ξ).eq_symm_apply.mpr heq)

private noncomputable def groebnerEscalierExpEquiv (m : MonomialOrder (Fin 2))
    (Ξ : Finset (Fin 2 → F)) : ↥(groebnerEscalierExp m Ξ) ≃ ↥Ξ :=
  ((MvPolynomial.basisRestrictSupport F (groebnerEscalierExp m Ξ)).map
    (interpSpaceEquiv m Ξ)).indexEquiv (Pi.basisFun F ↥Ξ)

/-- The set of standard monomial exponents of `I(Ξ)` is finite. -/
theorem finite_groebnerEscalierExp (m : MonomialOrder (Fin 2)) (Ξ : Finset (Fin 2 → F)) :
    (groebnerEscalierExp m Ξ).Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv ↥Ξ (groebnerEscalierExpEquiv m Ξ).symm)

/-- The number of standard monomial exponents of `I(Ξ)` equals `Ξ.card`. -/
@[simp]
theorem ncard_groebnerEscalierExp (m : MonomialOrder (Fin 2)) (Ξ : Finset (Fin 2 → F)) :
    (groebnerEscalierExp m Ξ).ncard = Ξ.card := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (groebnerEscalierExpEquiv m Ξ),
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The Gröbner escalier `groebnerEscalier m Ξ` is finite. -/
theorem finite_groebnerEscalier (m : MonomialOrder (Fin 2)) (Ξ : Finset (Fin 2 → F)) :
    (groebnerEscalier m Ξ).Finite :=
  (finite_groebnerEscalierExp m Ξ).image _

/-- The cardinality of the Gröbner escalier equals `Ξ.card`. -/
@[simp]
theorem ncard_groebnerEscalier (m : MonomialOrder (Fin 2)) (Ξ : Finset (Fin 2 → F)) :
    (groebnerEscalier m Ξ).ncard = Ξ.card := by
  have hinj : Function.Injective (fun α : Fin 2 →₀ ℕ ↦ MvPolynomial.monomial α (1 : F)) :=
    MvPolynomial.monomial_left_injective one_ne_zero
  rw [groebnerEscalier_def, Set.ncard_image_of_injective _ hinj, ncard_groebnerEscalierExp]

/-- The degree-reducing interpolation space `interpSpace m Ξ` is finite-dimensional over `F`. -/
instance finite_interpSpace (m : MonomialOrder (Fin 2)) (Ξ : Finset (Fin 2 → F)) :
    Module.Finite F (interpSpace m Ξ) :=
  Module.Finite.equiv (interpSpaceEquiv m Ξ).symm

/-- The dimension of `interpSpace m Ξ` over `F` equals `Ξ.card`. -/
@[simp]
theorem finrank_interpSpace (m : MonomialOrder (Fin 2)) (Ξ : Finset (Fin 2 → F)) :
    Module.finrank F (interpSpace m Ξ) = Ξ.card := by
  rw [(interpSpaceEquiv m Ξ).finrank_eq, Module.finrank_pi, Fintype.card_coe]

/-- The `F`-span of `groebnerEscalier m Ξ` equals `interpSpace m Ξ`. -/
theorem span_groebnerEscalier (m : MonomialOrder (Fin 2)) (Ξ : Finset (Fin 2 → F)) :
    Submodule.span F (groebnerEscalier m Ξ) = interpSpace m Ξ := by
  let S := groebnerEscalierExp m Ξ
  let P := MvPolynomial.restrictSupport F S
  have hrange : groebnerEscalier m Ξ =
      P.subtype '' Set.range (MvPolynomial.basisRestrictSupport F S) := by
    ext p
    simp only [groebnerEscalier_def, Set.mem_image, Set.mem_range, Subtype.exists, S, P]
    constructor
    · rintro ⟨α, hα, rfl⟩
      refine ⟨MvPolynomial.monomial α 1,
        (MvPolynomial.mem_restrictSupport_iff F).mpr ?_,
        ⟨α, hα, by ext; simp⟩, rfl⟩
      intro β hβ
      rw [Finset.mem_coe, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hβ
      by_cases hβα : α = β
      · exact hβα ▸ hα
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hβα)] at hβ
        exact absurd rfl hβ
    · rintro ⟨_, _, ⟨α, hα, hbas⟩, rfl⟩
      refine ⟨α, hα, ?_⟩
      have hval := congrArg Subtype.val hbas
      simpa using hval
  rw [interpSpace_def, hrange, Submodule.span_image,
    (MvPolynomial.basisRestrictSupport F S).span_eq, Submodule.map_top, Submodule.range_subtype]

/-- `Q` is a Newton basis for the interpolation space `P` on `Ξ`: `Q` spans `P`, has cardinality
`Ξ.card`, and admits enumerations of `Q` and `Ξ` with upper-triangular Kronecker evaluations. -/
def IsNewtonBasisOn (Ξ : Finset (Fin 2 → F)) (P : Submodule F (MvPolynomial (Fin 2) F))
    (Q : Finset (MvPolynomial (Fin 2) F)) : Prop :=
  Submodule.span F (Q : Set (MvPolynomial (Fin 2) F)) = P ∧
    Q.card = Ξ.card ∧
    ∃ (p : Fin Ξ.card ≃ Q) (ξ : Fin Ξ.card ≃ Ξ),
      ∀ i j : Fin Ξ.card, i ≤ j →
        MvPolynomial.eval (ξ i : Fin 2 → F) (p j : MvPolynomial (Fin 2) F) =
          if i = j then 1 else 0

theorem isNewtonBasisOn_iff {Ξ : Finset (Fin 2 → F)} {P : Submodule F (MvPolynomial (Fin 2) F)}
    {Q : Finset (MvPolynomial (Fin 2) F)} :
    IsNewtonBasisOn Ξ P Q ↔
      Submodule.span F (Q : Set (MvPolynomial (Fin 2) F)) = P ∧
        Q.card = Ξ.card ∧
        ∃ (p : Fin Ξ.card ≃ Q) (ξ : Fin Ξ.card ≃ Ξ),
          ∀ i j : Fin Ξ.card, i ≤ j →
            MvPolynomial.eval (ξ i : Fin 2 → F) (p j : MvPolynomial (Fin 2) F) =
              if i = j then 1 else 0 := Iff.rfl

/-- `Q` is a degree-reducing interpolation Newton basis (DRINB) on `Ξ` with respect to `m`:
`Q` is a Newton basis of `interpSpace m Ξ` consisting of nonzero polynomials whose leading
exponents coincide with `groebnerEscalierExp m Ξ`. -/
def IsDRINB (m : MonomialOrder (Fin 2)) (Ξ : Finset (Fin 2 → F))
    (Q : Finset (MvPolynomial (Fin 2) F)) : Prop :=
  IsNewtonBasisOn Ξ (interpSpace m Ξ) Q ∧
    (∀ q ∈ Q, q ≠ 0) ∧
    m.degree '' (Q : Set (MvPolynomial (Fin 2) F)) = groebnerEscalierExp m Ξ

theorem isDRINB_iff {m : MonomialOrder (Fin 2)} {Ξ : Finset (Fin 2 → F)}
    {Q : Finset (MvPolynomial (Fin 2) F)} :
    IsDRINB m Ξ Q ↔
      IsNewtonBasisOn Ξ (interpSpace m Ξ) Q ∧
        (∀ q ∈ Q, q ≠ 0) ∧
        m.degree '' (Q : Set (MvPolynomial (Fin 2) F)) = groebnerEscalierExp m Ξ := Iff.rfl

/-- Single-enumeration degree-reducing interpolation Newton basis on `Ξ` with respect to `m`:
the basis elements `p_1 ≺ p_2 ≺ ⋯ ≺ p_μ` are strictly increasing in leading exponent under the
same indexing in which `p_j(ξ^{(i)}) = δ_{ij}` for `i ≤ j`. -/
def IsStrictlyOrderedDRINB (m : MonomialOrder (Fin 2)) (Ξ : Finset (Fin 2 → F))
    (Q : Finset (MvPolynomial (Fin 2) F)) : Prop :=
  Submodule.span F (Q : Set (MvPolynomial (Fin 2) F)) = interpSpace m Ξ ∧
    Q.card = Ξ.card ∧
    ∃ (p : Fin Ξ.card ≃ Q) (ξ : Fin Ξ.card ≃ Ξ),
      StrictMono (fun j ↦ m.toSyn (m.degree (p j : MvPolynomial (Fin 2) F))) ∧
      ∀ i j : Fin Ξ.card, i ≤ j →
        MvPolynomial.eval (ξ i : Fin 2 → F) (p j : MvPolynomial (Fin 2) F) =
          if i = j then 1 else 0

theorem isStrictlyOrderedDRINB_iff {m : MonomialOrder (Fin 2)} {Ξ : Finset (Fin 2 → F)}
    {Q : Finset (MvPolynomial (Fin 2) F)} :
    IsStrictlyOrderedDRINB m Ξ Q ↔
      Submodule.span F (Q : Set (MvPolynomial (Fin 2) F)) = interpSpace m Ξ ∧
        Q.card = Ξ.card ∧
        ∃ (p : Fin Ξ.card ≃ Q) (ξ : Fin Ξ.card ≃ Ξ),
          StrictMono (fun j ↦ m.toSyn (m.degree (p j : MvPolynomial (Fin 2) F))) ∧
          ∀ i j : Fin Ξ.card, i ≤ j →
            MvPolynomial.eval (ξ i : Fin 2 → F) (p j : MvPolynomial (Fin 2) F) =
              if i = j then 1 else 0 := Iff.rfl

/-- Every element of a Newton basis on `Ξ` is nonzero. -/
theorem IsNewtonBasisOn.ne_zero {Ξ : Finset (Fin 2 → F)}
    {P : Submodule F (MvPolynomial (Fin 2) F)} {Q : Finset (MvPolynomial (Fin 2) F)}
    (h : IsNewtonBasisOn Ξ P Q) {q : MvPolynomial (Fin 2) F} (hq : q ∈ Q) : q ≠ 0 := by
  obtain ⟨_, _, p, ξ, heval⟩ := h
  obtain ⟨j, hj⟩ := p.surjective ⟨q, hq⟩
  have h1 := heval j j le_rfl
  rw [hj] at h1
  simp only [↓reduceIte] at h1
  rintro rfl
  simp at h1

/-- Every strictly ordered DRINB is a DRINB. -/
theorem IsStrictlyOrderedDRINB.isDRINB {m : MonomialOrder (Fin 2)} {Ξ : Finset (Fin 2 → F)}
    {Q : Finset (MvPolynomial (Fin 2) F)} (h : IsStrictlyOrderedDRINB m Ξ Q) :
    IsDRINB m Ξ Q := by
  obtain ⟨hspan, hcard, p, ξ, hmono, heval⟩ := h
  have hnewton : IsNewtonBasisOn Ξ (interpSpace m Ξ) Q := ⟨hspan, hcard, p, ξ, heval⟩
  have hne : ∀ q ∈ Q, q ≠ 0 := fun q hq ↦ hnewton.ne_zero hq
  refine ⟨hnewton, hne, ?_⟩
  have hsub : m.degree '' (Q : Set (MvPolynomial (Fin 2) F)) ⊆ groebnerEscalierExp m Ξ := by
    rintro _ ⟨q, hq, rfl⟩
    have hqP : q ∈ interpSpace m Ξ := hspan ▸ Submodule.subset_span hq
    exact (mem_interpSpace_iff.mp hqP) (m.degree_mem_support (hne q hq))
  have hinj : Function.Injective (fun j : Fin Ξ.card ↦ m.degree (p j : MvPolynomial (Fin 2) F)) :=
    fun i j hij ↦ hmono.injective (congrArg m.toSyn hij)
  have hrange : Set.range (fun j : Fin Ξ.card ↦ m.degree (p j : MvPolynomial (Fin 2) F)) =
      m.degree '' (Q : Set (MvPolynomial (Fin 2) F)) := by
    ext α
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨(p j).1, (p j).2, hj⟩,
      fun ⟨q, hq, hdeg⟩ ↦ ⟨p.symm ⟨q, hq⟩, by simpa using hdeg⟩⟩
  have hncard : (groebnerEscalierExp m Ξ).ncard ≤
      (m.degree '' (Q : Set (MvPolynomial (Fin 2) F))).ncard := by
    rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
      Fintype.card_fin, ncard_groebnerEscalierExp]
  exact Set.eq_of_subset_of_ncard_le hsub hncard (finite_groebnerEscalierExp m Ξ)

/-- A family of polynomials satisfying upper-triangular Kronecker evaluations at points `ξ` is
linearly independent over `F`. -/
theorem linearIndependent_of_triangular_eval {n : ℕ} (p : Fin n → MvPolynomial (Fin 2) F)
    (ξ : Fin n → (Fin 2 → F))
    (heval : ∀ i j : Fin n, i ≤ j → MvPolynomial.eval (ξ i) (p j) = if i = j then 1 else 0) :
    LinearIndependent F p := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have haux : ∀ k : ℕ, (hk : k < n) → c ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have h0 : MvPolynomial.eval (ξ ⟨k, hk⟩) (∑ j, c j • p j) = 0 := by rw [hc, map_zero]
      simp only [map_sum, Algebra.smul_def, map_mul] at h0
      rw [Finset.sum_eq_single ⟨k, hk⟩] at h0
      · simpa [heval ⟨k, hk⟩ ⟨k, hk⟩ le_rfl] using h0
      · intro j _ hjk
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
        · simp [ih j.1 hlt j.2]
        · have hij : (⟨k, hk⟩ : Fin n) ≤ j := Fin.le_iff_val_le_val.mpr hgt.le
          have hne : (⟨k, hk⟩ : Fin n) ≠ j := hjk.symm
          simp [heval ⟨k, hk⟩ j hij, hne]
      · intro hi
        exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin n)) hi
  exact haux i.1 i.2

end Interpolation

/-! ### Lower Sets in `ℕ × ℕ` -/

section LowerSets

/-- Axis-aligned lower rectangle `R(α) = {0, ..., α.1} × {0, ..., α.2}` in `ℕ × ℕ`. -/
def rectExp (α : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  Finset.Iic α.1 ×ˢ Finset.Iic α.2

theorem rectExp_def (α : ℕ × ℕ) : rectExp α = Finset.Iic α.1 ×ˢ Finset.Iic α.2 := rfl

@[simp, grind =]
theorem mem_rectExp {β α : ℕ × ℕ} : β ∈ rectExp α ↔ β.1 ≤ α.1 ∧ β.2 ≤ α.2 := by
  simp [rectExp]

theorem self_mem_rectExp (α : ℕ × ℕ) : α ∈ rectExp α := by simp

/-- A finite subset `A` of `ℕ × ℕ` is a lower set if it contains `rectExp α` for every `α ∈ A`. -/
def IsLowerFinset (A : Finset (ℕ × ℕ)) : Prop :=
  ∀ α ∈ A, rectExp α ⊆ A

theorem isLowerFinset_iff {A : Finset (ℕ × ℕ)} :
    IsLowerFinset A ↔ ∀ α ∈ A, ∀ β : ℕ × ℕ, β.1 ≤ α.1 → β.2 ≤ α.2 → β ∈ A := by
  simp [IsLowerFinset, Finset.subset_iff]

@[simp]
theorem isLowerFinset_empty : IsLowerFinset ∅ := by simp [IsLowerFinset]

theorem IsLowerFinset.mem_of_le {A : Finset (ℕ × ℕ)} (hA : IsLowerFinset A)
    {α β : ℕ × ℕ} (hα : α ∈ A) (h1 : β.1 ≤ α.1) (h2 : β.2 ≤ α.2) : β ∈ A :=
  isLowerFinset_iff.mp hA α hα β h1 h2

theorem IsLowerFinset.zero_mem {A : Finset (ℕ × ℕ)} (hA : IsLowerFinset A) (hne : A.Nonempty) :
    (0, 0) ∈ A := by
  obtain ⟨α, hα⟩ := hne
  exact hA.mem_of_le hα (Nat.zero_le _) (Nat.zero_le _)

/-- Row-profile finite subset `L_x(m_0, ..., m_ν) = {(i, j) : j < ms.length ∧ i ≤ ms[j]}`. -/
def lowerSetLx (ms : List ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range ms.length).biUnion fun j ↦
    (Finset.Iic (ms.getD j 0)).map ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩

/-- Column-profile finite subset `L_y(n_0, ..., n_λ) = {(i, j) : i < ns.length ∧ j ≤ ns[i]}`. -/
def lowerSetLy (ns : List ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range ns.length).biUnion fun i ↦
    (Finset.Iic (ns.getD i 0)).map ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩

@[simp, grind =]
theorem mem_lowerSetLx {ms : List ℕ} {p : ℕ × ℕ} :
    p ∈ lowerSetLx ms ↔ ∃ hj : p.2 < ms.length, p.1 ≤ ms[p.2] := by
  rcases p with ⟨i, j⟩
  simp only [lowerSetLx, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map, Finset.mem_Iic]
  constructor
  · rintro ⟨j', hj', i', hi', heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨hj', by rwa [List.getD_eq_getElem ms 0 hj'] at hi'⟩
  · rintro ⟨hj, hi⟩
    refine ⟨j, hj, i, ?_, rfl⟩
    rwa [List.getD_eq_getElem ms 0 hj]

@[simp, grind =]
theorem mem_lowerSetLy {ns : List ℕ} {p : ℕ × ℕ} :
    p ∈ lowerSetLy ns ↔ ∃ hi : p.1 < ns.length, p.2 ≤ ns[p.1] := by
  rcases p with ⟨i, j⟩
  simp only [lowerSetLy, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map, Finset.mem_Iic]
  constructor
  · rintro ⟨i', hi', j', hj', heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨hi', by rwa [List.getD_eq_getElem ns 0 hi'] at hj'⟩
  · rintro ⟨hi, hj⟩
    refine ⟨i, hi, j, ?_, rfl⟩
    rwa [List.getD_eq_getElem ns 0 hi]

@[simp] theorem lowerSetLx_nil : lowerSetLx [] = ∅ := by ext p; simp
@[simp] theorem lowerSetLy_nil : lowerSetLy [] = ∅ := by ext p; simp

@[simp]
theorem map_swap_lowerSetLx (ns : List ℕ) :
    (lowerSetLx ns).map ⟨Prod.swap, Prod.swap_injective⟩ = lowerSetLy ns := by
  ext ⟨i, j⟩
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_lowerSetLx, mem_lowerSetLy]
  exact ⟨fun ⟨⟨_, _⟩, ⟨hb, ha⟩, hab⟩ ↦ by cases hab; exact ⟨hb, ha⟩,
    fun ⟨hi, hj⟩ ↦ ⟨(j, i), ⟨hi, hj⟩, rfl⟩⟩

@[simp]
theorem map_swap_lowerSetLy (ms : List ℕ) :
    (lowerSetLy ms).map ⟨Prod.swap, Prod.swap_injective⟩ = lowerSetLx ms := by
  ext ⟨i, j⟩
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_lowerSetLy, mem_lowerSetLx]
  exact ⟨fun ⟨⟨_, _⟩, ⟨ha, hb⟩, hab⟩ ↦ by cases hab; exact ⟨ha, hb⟩,
    fun ⟨hj, hi⟩ ↦ ⟨(j, i), ⟨hj, hi⟩, rfl⟩⟩

/-- Cardinality of `lowerSetLx ms`: sum of `m_j + 1` over `j`. -/
@[simp]
theorem card_lowerSetLx (ms : List ℕ) :
    (lowerSetLx ms).card = (ms.map (· + 1)).sum := by
  unfold lowerSetLx
  rw [Finset.card_biUnion]
  · simp only [Finset.card_map, Nat.card_Iic]
    induction ms with
    | nil => simp
    | cons a tl ih =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.map_cons, List.sum_cons, List.getD_cons_zero, List.getD_cons_succ]
      omega
  · intro j₁ _ j₂ _ hne p hp₁ hp₂ x hx
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp (hp₁ hx)
    obtain ⟨_, _, heq⟩ := Finset.mem_map.mp (hp₂ hx)
    exact absurd (Prod.mk.inj heq).2.symm hne

/-- Cardinality of `lowerSetLy ns`: sum of `n_i + 1` over `i`. -/
@[simp]
theorem card_lowerSetLy (ns : List ℕ) :
    (lowerSetLy ns).card = (ns.map (· + 1)).sum := by
  rw [← map_swap_lowerSetLx, Finset.card_map, card_lowerSetLx]

/-- `lowerSetLx` is globally injective on `List ℕ`. -/
theorem lowerSetLx_injective : Function.Injective lowerSetLx := by
  intro ms₁ ms₂ h
  have hzero (j : ℕ) : j < ms₁.length ↔ j < ms₂.length := by
    simpa using Finset.ext_iff.mp h (0, j)
  have hlen : ms₁.length = ms₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Nat.lt_irrefl _ ((hzero ms₁.length).mpr (by omega))
    · exact Nat.lt_irrefl _ ((hzero ms₂.length).mp (by omega))
  refine List.ext_getElem hlen fun j hj₁ hj₂ ↦ le_antisymm ?_ ?_
  · have hm : (ms₁[j], j) ∈ lowerSetLx ms₁ := mem_lowerSetLx.mpr ⟨hj₁, le_rfl⟩
    exact (mem_lowerSetLx.mp (h ▸ hm)).2
  · have hm : (ms₂[j], j) ∈ lowerSetLx ms₂ := mem_lowerSetLx.mpr ⟨hj₂, le_rfl⟩
    exact (mem_lowerSetLx.mp (h.symm ▸ hm)).2

/-- `lowerSetLy` is globally injective on `List ℕ`. -/
theorem lowerSetLy_injective : Function.Injective lowerSetLy := by
  intro ns₁ ns₂ h
  apply lowerSetLx_injective
  rw [← map_swap_lowerSetLy, ← map_swap_lowerSetLy, h]

@[simp]
theorem lowerSetLx_inj {ms₁ ms₂ : List ℕ} : lowerSetLx ms₁ = lowerSetLx ms₂ ↔ ms₁ = ms₂ :=
  lowerSetLx_injective.eq_iff

@[simp]
theorem lowerSetLy_inj {ns₁ ns₂ : List ℕ} : lowerSetLy ns₁ = lowerSetLy ns₂ ↔ ns₁ = ns₂ :=
  lowerSetLy_injective.eq_iff

private theorem isChain_ge_iff_antitone_getElem (ms : List ℕ) :
    ms.IsChain (· ≥ ·) ↔
      ∀ ⦃j₁ j₂ : ℕ⦄ (h₁ : j₁ < ms.length) (h₂ : j₂ < ms.length), j₁ ≤ j₂ → ms[j₂] ≤ ms[j₁] := by
  rw [List.isChain_iff_pairwise, List.pairwise_iff_getElem]
  constructor
  · intro h j₁ j₂ h₁ h₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact h j₁ j₂ h₁ h₂ hlt
  · intro h j₁ j₂ h₁ h₂ hlt
    exact h h₁ h₂ hlt.le

/-- `lowerSetLx ms` is a lower set if and only if `ms` is non-increasing (`ms.IsChain (· ≥ ·)`). -/
@[simp]
theorem isLowerFinset_lowerSetLx_iff {ms : List ℕ} :
    IsLowerFinset (lowerSetLx ms) ↔ ms.IsChain (· ≥ ·) := by
  rw [isChain_ge_iff_antitone_getElem, isLowerFinset_iff]
  constructor
  · intro h j₁ j₂ h₁ h₂ hle
    exact (mem_lowerSetLx.mp
      (h (ms[j₂], j₂) (mem_lowerSetLx.mpr ⟨h₂, le_rfl⟩) (ms[j₂], j₁) le_rfl hle)).2
  · rintro h ⟨i, j⟩ hij ⟨i', j'⟩ hi' hj'
    obtain ⟨hj, hi⟩ := mem_lowerSetLx.mp hij
    have hj'lt : j' < ms.length := lt_of_le_of_lt hj' hj
    exact mem_lowerSetLx.mpr ⟨hj'lt, hi'.trans (hi.trans (h hj'lt hj hj'))⟩

/-- `lowerSetLy ns` is a lower set if and only if `ns` is non-increasing (`ns.IsChain (· ≥ ·)`). -/
@[simp]
theorem isLowerFinset_lowerSetLy_iff {ns : List ℕ} :
    IsLowerFinset (lowerSetLy ns) ↔ ns.IsChain (· ≥ ·) := by
  rw [← map_swap_lowerSetLx]
  have hiff : IsLowerFinset ((lowerSetLx ns).map ⟨Prod.swap, Prod.swap_injective⟩) ↔
      IsLowerFinset (lowerSetLx ns) := by
    simp only [isLowerFinset_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro h α hα β h1 h2
      obtain ⟨γ, hγ, heq⟩ := h α.swap ⟨α, hα, rfl⟩ β.swap h2 h1
      rwa [← Prod.swap_injective heq]
    · intro h _ ⟨α, hα, heq⟩ β h1 h2
      subst heq
      exact ⟨β.swap, h α hα β.swap h2 h1, Prod.swap_swap β⟩
  rw [hiff, isLowerFinset_lowerSetLx_iff]

/-- Every nonempty lower set in `ℕ × ℕ` has a unique representation `lowerSetLx ms` with `ms ≠ []`
and `ms.IsChain (· ≥ ·)`. -/
theorem existsUnique_lowerSetLx_of_isLowerFinset {A : Finset (ℕ × ℕ)} (hA : IsLowerFinset A)
    (hne : A.Nonempty) :
    ∃! ms : List ℕ, ms ≠ [] ∧ ms.IsChain (· ≥ ·) ∧ A = lowerSetLx ms := by
  have h00 : (0, 0) ∈ A := hA.zero_mem hne
  let ys := A.image Prod.snd
  have hys : ys.Nonempty := ⟨0, Finset.mem_image.mpr ⟨(0, 0), h00, rfl⟩⟩
  let ν := ys.max' hys
  have hrow_ne (j : Fin (ν + 1)) : ((A.filter (·.2 = j.1)).image Prod.fst).Nonempty := by
    obtain ⟨⟨i₀, k₀⟩, hkA, hkν⟩ := Finset.mem_image.mp (Finset.max'_mem ys hys)
    have h0j : (0, j.1) ∈ A := hA.mem_of_le hkA (Nat.zero_le _) (by omega)
    exact ⟨0, Finset.mem_image.mpr ⟨(0, j.1), Finset.mem_filter.mpr ⟨h0j, rfl⟩, rfl⟩⟩
  let m : Fin (ν + 1) → ℕ := fun j ↦ ((A.filter (·.2 = j.1)).image Prod.fst).max' (hrow_ne j)
  let ms := List.ofFn m
  have hAEq : A = lowerSetLx ms := by
    ext ⟨i, j⟩
    rw [mem_lowerSetLx]
    simp only [ms, List.length_ofFn, List.getElem_ofFn]
    constructor
    · intro hij
      have hjν : j ≤ ν := Finset.le_max' ys j (Finset.mem_image.mpr ⟨(i, j), hij, rfl⟩)
      refine ⟨Nat.lt_succ_of_le hjν, Finset.le_max' _ i ?_⟩
      exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨hij, rfl⟩, rfl⟩
    · rintro ⟨hjlt, hile⟩
      have hm_mem := Finset.max'_mem _ (hrow_ne ⟨j, hjlt⟩)
      obtain ⟨⟨i₀, j₀⟩, hflt, rfl⟩ := Finset.mem_image.mp hm_mem
      obtain ⟨hij₀, hj₀⟩ := Finset.mem_filter.mp hflt
      have hjeq : j₀ = j := by simpa using hj₀
      exact hA.mem_of_le hij₀ hile hjeq.ge
  have hchain : ms.IsChain (· ≥ ·) := isLowerFinset_lowerSetLx_iff.mp (hAEq ▸ hA)
  refine ⟨ms, ⟨by simp [ms], hchain, hAEq⟩, ?_⟩
  rintro ms' ⟨_, _, hA'⟩
  exact lowerSetLx_injective (hA'.symm.trans hAEq)

/-- Every nonempty lower set in `ℕ × ℕ` has a unique representation `lowerSetLy ns` with `ns ≠ []`
and `ns.IsChain (· ≥ ·)`. -/
theorem existsUnique_lowerSetLy_of_isLowerFinset {A : Finset (ℕ × ℕ)} (hA : IsLowerFinset A)
    (hne : A.Nonempty) :
    ∃! ns : List ℕ, ns ≠ [] ∧ ns.IsChain (· ≥ ·) ∧ A = lowerSetLy ns := by
  let A' := A.map ⟨Prod.swap, Prod.swap_injective⟩
  have hA' : IsLowerFinset A' := by
    rw [isLowerFinset_iff]
    intro _ hmem β h1 h2
    obtain ⟨α, hα, rfl⟩ := Finset.mem_map.mp hmem
    exact Finset.mem_map.mpr ⟨β.swap, hA.mem_of_le hα h2 h1, Prod.swap_swap β⟩
  obtain ⟨ns, ⟨hne', hchain, heq⟩, _⟩ :=
    existsUnique_lowerSetLx_of_isLowerFinset hA' (Finset.map_nonempty.mpr hne)
  have hALy : A = lowerSetLy ns := by
    have hmap := congrArg (Finset.map ⟨Prod.swap, Prod.swap_injective⟩) heq
    simpa [A', Finset.map_map] using hmap
  refine ⟨ns, ⟨hne', hchain, hALy⟩, ?_⟩
  rintro ns' ⟨_, _, hA''⟩
  exact lowerSetLy_injective (hA''.symm.trans hALy)

end LowerSets

end Papers.arxiv_1003_2493
