module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoying Wang, Shugong Zhang, Tian Dong, "A
   Bivariate Preprocessing Paradigm for Buchberger-Möller Algorithm", arXiv:1001.1186v1,
   https://arxiv.org/abs/1001.1186. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Groebner.BuchbergerMoller.DegreeReducing
public import PaperLib.RingTheory.Groebner.MatrixOrder.Basic
public import TauCeti.Data.Finsupp.MonomialOrder.DegRevLex

/-!
# Core Bivariate Definitions for `arXiv:1001.1186v1`

Core bivariate definitions inside `namespace Papers.«arxiv-1001.1186»` corresponding to Section 2
(`\label{pre}`), Section 3 (`\label{special}`), and Section 4 (`\label{general}`) of Xiaoying
Wang, Shugong Zhang, and Tian Dong, *"A Bivariate Preprocessing Paradigm for Buchberger-Möller
Algorithm"* (`arXiv:1001.1186v1`):

1. **Bivariate exponents and orders**: `bivarExpEquiv`, `bivarExp`,
   `bivarLex` ($\prec_{\mathrm{lex}}$), `bivarInlex` ($\prec_{\mathrm{inlex}}$),
   `bivarTdinlex` ($\prec_{\mathrm{tdinlex}}$), and polynomial $\prec$-degree comparisons
   `polyPrecLt`, `polyPrecLe`, `finsetPrecDeg`.
2. **Lower sets & $L_x/L_y$ tuples**: `rectLower` ($\mathrm{R}(\bm{\alpha})$),
   `lowerSetOfRowWidths` ($\mathrm{L}_x$), `lowerSetOfColHeights` ($\mathrm{L}_y$),
   `rowLengths`, `colLengths`.
3. **Slices, $S_x/S_y$, and line indexings**: `xCoords`, `yCoords`, `rowSlice`, `colSlice`,
   `rowLowerSet` ($S_x(\Xi)$), `colLowerSet` ($S_y(\Xi)$), `HorizontalIndexing`,
   `VerticalIndexing`.
4. **Subspaces, Cartesian sets & Gröbner bases**: `bivarMonomialSubmodule`, `IsCartesianWith`,
   `IsCartesian`, `reducedGroebnerFinset`.

## Main declarations

* `Papers.«arxiv-1001.1186».bivarExpEquiv`, `Papers.«arxiv-1001.1186».bivarExp`,
  `Papers.«arxiv-1001.1186».bivarLex`, `Papers.«arxiv-1001.1186».bivarInlex`,
  `Papers.«arxiv-1001.1186».bivarTdinlex`, `Papers.«arxiv-1001.1186».polyPrecLt`,
  `Papers.«arxiv-1001.1186».polyPrecLe`, `Papers.«arxiv-1001.1186».finsetPrecDeg`.
* `Papers.«arxiv-1001.1186».rectLower`, `Papers.«arxiv-1001.1186».lowerSetOfRowWidths`,
  `Papers.«arxiv-1001.1186».lowerSetOfColHeights`, `Papers.«arxiv-1001.1186».rowLengths`,
  `Papers.«arxiv-1001.1186».colLengths`.
* `Papers.«arxiv-1001.1186».xCoords`, `Papers.«arxiv-1001.1186».yCoords`,
  `Papers.«arxiv-1001.1186».rowSlice`, `Papers.«arxiv-1001.1186».colSlice`,
  `Papers.«arxiv-1001.1186».rowLowerSet`, `Papers.«arxiv-1001.1186».colLowerSet`,
  `Papers.«arxiv-1001.1186».HorizontalIndexing`, `Papers.«arxiv-1001.1186».VerticalIndexing`.
* `Papers.«arxiv-1001.1186».bivarMonomialSubmodule`,
  `Papers.«arxiv-1001.1186».IsCartesianWith`, `Papers.«arxiv-1001.1186».IsCartesian`,
  `Papers.«arxiv-1001.1186».reducedGroebnerFinset`.

## Source correspondence

Corresponds to `WZD2009.tex` (`\label{pre}`, lines 210–376):
bivariate polynomial exponents, term orders, $\prec$-degrees, lower sets, horizontal/vertical
slices, $S_x(\Xi)$, $S_y(\Xi)$, Cartesian sets, and reduced Gröbner bases.
-/

public section

namespace Papers.arxiv_1001_1186

open MvPolynomial MonomialOrder
open scoped MonomialOrder

/-! ### 1. Bivariate exponents and monomial orders -/

/-- Additive equivalence `(Fin 2 →₀ ℕ) ≃+ ℕ × ℕ` sending `α` to `(α 0, α 1)`. -/
noncomputable def bivarExpEquiv : (Fin 2 →₀ ℕ) ≃+ ℕ × ℕ where
  toFun α := (α 0, α 1)
  invFun p := Finsupp.single 0 p.1 + Finsupp.single 1 p.2
  left_inv α := by ext k; fin_cases k <;> simp
  right_inv p := by ext <;> simp
  map_add' _ _ := by ext <;> simp

/-- Definitional evaluation formula for `bivarExpEquiv`. -/
theorem bivarExpEquiv_def (α : Fin 2 →₀ ℕ) : bivarExpEquiv α = (α 0, α 1) := by
  unfold bivarExpEquiv; rfl

@[simp, grind =]
theorem bivarExpEquiv_apply (α : Fin 2 →₀ ℕ) : bivarExpEquiv α = (α 0, α 1) :=
  bivarExpEquiv_def α

/-- Inverse formula for `bivarExpEquiv`. -/
theorem bivarExpEquiv_symm_def (p : ℕ × ℕ) :
    bivarExpEquiv.symm p = Finsupp.single 0 p.1 + Finsupp.single 1 p.2 := by
  unfold bivarExpEquiv; rfl

@[simp, grind =]
theorem bivarExpEquiv_symm_apply_zero (p : ℕ × ℕ) : bivarExpEquiv.symm p 0 = p.1 := by
  simp [bivarExpEquiv_symm_def]

@[simp, grind =]
theorem bivarExpEquiv_symm_apply_one (p : ℕ × ℕ) : bivarExpEquiv.symm p 1 = p.2 := by
  simp [bivarExpEquiv_symm_def]

/-- Bivariate exponent constructor sending `(i, j)` to the exponent of $x^i y^j$ in `Fin 2 →₀ ℕ`.
-/
noncomputable def bivarExp (i j : ℕ) : Fin 2 →₀ ℕ := bivarExpEquiv.symm (i, j)

/-- Definitional formula for `bivarExp`. -/
theorem bivarExp_def (i j : ℕ) : bivarExp i j = bivarExpEquiv.symm (i, j) := by
  unfold bivarExp; rfl

@[simp, grind =]
theorem bivarExp_zero (i j : ℕ) : bivarExp i j 0 = i := by
  rw [bivarExp_def, bivarExpEquiv_symm_apply_zero]

@[simp, grind =]
theorem bivarExp_one (i j : ℕ) : bivarExp i j 1 = j := by
  rw [bivarExp_def, bivarExpEquiv_symm_apply_one]

theorem bivarExpEquiv_bivarExp (i j : ℕ) : bivarExpEquiv (bivarExp i j) = (i, j) := by
  rw [bivarExp_def, bivarExpEquiv.apply_symm_apply]

@[simp]
theorem bivarExp_eta (α : Fin 2 →₀ ℕ) : bivarExp (α 0) (α 1) = α := by
  rw [bivarExp_def, ← bivarExpEquiv_apply α, bivarExpEquiv.symm_apply_apply]

@[simp]
theorem bivarExp_zero_zero : bivarExp 0 0 = 0 := by
  rw [bivarExp_def]; exact map_zero bivarExpEquiv.symm

theorem bivarExp_add (i₁ j₁ i₂ j₂ : ℕ) :
    bivarExp (i₁ + i₂) (j₁ + j₂) = bivarExp i₁ j₁ + bivarExp i₂ j₂ := by
  rw [bivarExp_def, bivarExp_def, bivarExp_def]; exact map_add bivarExpEquiv.symm (i₁, j₁) (i₂, j₂)

@[simp, grind =]
theorem bivarExp_inj {i₁ j₁ i₂ j₂ : ℕ} :
    bivarExp i₁ j₁ = bivarExp i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  rw [bivarExp_def, bivarExp_def, bivarExpEquiv.symm.injective.eq_iff, Prod.mk.injEq]

/-- Coordinatewise equality criterion on `Fin 2 →₀ ℕ`. -/
theorem ext_fin_two {α β : Fin 2 →₀ ℕ} : α = β ↔ α 0 = β 0 ∧ α 1 = β 1 := by
  rw [← bivarExpEquiv.injective.eq_iff, bivarExpEquiv_apply, bivarExpEquiv_apply, Prod.mk.injEq]

@[simp, grind =]
theorem bivarExp_le_bivarExp {i₁ j₁ i₂ j₂ : ℕ} :
    bivarExp i₁ j₁ ≤ bivarExp i₂ j₂ ↔ i₁ ≤ i₂ ∧ j₁ ≤ j₂ :=
  Finsupp.le_def.trans
    ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩,
     fun ⟨h0, h1⟩ k ↦ by fin_cases k <;> simp [h0, h1]⟩

/-- Coordinatewise divisibility criterion on `Fin 2 →₀ ℕ`. -/
theorem le_fin_two_iff {α β : Fin 2 →₀ ℕ} : α ≤ β ↔ α 0 ≤ β 0 ∧ α 1 ≤ β 1 := by
  conv_lhs => rw [← bivarExp_eta α, ← bivarExp_eta β]
  exact bivarExp_le_bivarExp

/-- Total degree of `α : Fin 2 →₀ ℕ` equals `α 0 + α 1`. -/
theorem degree_fin_two (α : Fin 2 →₀ ℕ) : α.degree = α 0 + α 1 := by
  rw [← bivarExp_eta α, bivarExp_def, bivarExpEquiv_symm_def, map_add, Finsupp.degree_single,
    Finsupp.degree_single]; simp

/-- Representation of `monomial (bivarExp i j) c` as `C c * X 0 ^ i * X 1 ^ j`. -/
theorem monomial_bivarExp {R : Type*} [CommSemiring R] (i j : ℕ) (c : R) :
    monomial (bivarExp i j) c = C c * X 0 ^ i * X 1 ^ j := by
  rw [bivarExp_def, bivarExpEquiv_symm_def, C_mul_X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, mul_one]

/-- Bivariate lexicographic monomial order $\prec_{\mathrm{lex}}$ on `Fin 2` ($x \succ y$). -/
noncomputable def bivarLex : MonomialOrder (Fin 2) := MonomialOrder.lex

/-- Definitional equality `bivarLex = MonomialOrder.lex`. -/
theorem bivarLex_def : bivarLex = (MonomialOrder.lex : MonomialOrder (Fin 2)) := by
  unfold bivarLex; rfl

@[simp, grind =]
theorem bivarLex_lt_iff {α β : Fin 2 →₀ ℕ} :
    α ≺[bivarLex] β ↔ α 0 < β 0 ∨ α 0 = β 0 ∧ α 1 < β 1 := by
  rw [bivarLex_def, MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
  refine ⟨fun ⟨k, hk_eq, hk_lt⟩ ↦ ?_, fun h ↦ ?_⟩
  · fin_cases k
    · exact Or.inl hk_lt
    · exact Or.inr ⟨hk_eq 0 Fin.zero_lt_one, hk_lt⟩
  · rcases h with h0 | ⟨h0, h1⟩
    · exact ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), h0⟩
    · exact ⟨1, fun j hj ↦ (Fin.ext (Nat.lt_one_iff.1 hj) : j = 0) ▸ h0, h1⟩

@[simp, grind =]
theorem bivarLex_le_iff {α β : Fin 2 →₀ ℕ} :
    α ≼[bivarLex] β ↔ α 0 < β 0 ∨ α 0 = β 0 ∧ α 1 ≤ β 1 := by
  rw [le_iff_eq_or_lt, bivarLex.toSyn.injective.eq_iff, ext_fin_two, bivarLex_lt_iff]
  omega

/-- Bivariate inverse lexicographic monomial order $\prec_{\mathrm{inlex}}$ ($y \succ x$). -/
noncomputable def bivarInlex : MonomialOrder (Fin 2) :=
  MonomialOrder.comapEquiv MonomialOrder.lex (Equiv.swap (0 : Fin 2) 1)

/-- Definitional formula for `bivarInlex`. -/
theorem bivarInlex_def :
    bivarInlex = MonomialOrder.comapEquiv MonomialOrder.lex (Equiv.swap (0 : Fin 2) 1) := by
  unfold bivarInlex; rfl

private lemma mapDomain_swap_zero (α : Fin 2 →₀ ℕ) :
    α.mapDomain (Equiv.swap (0 : Fin 2) 1) 0 = α 1 := by
  rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_swap, Equiv.swap_apply_left]

private lemma mapDomain_swap_one (α : Fin 2 →₀ ℕ) :
    α.mapDomain (Equiv.swap (0 : Fin 2) 1) 1 = α 0 := by
  rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_swap, Equiv.swap_apply_right]

@[simp, grind =]
theorem bivarInlex_lt_iff {α β : Fin 2 →₀ ℕ} :
    α ≺[bivarInlex] β ↔ α 1 < β 1 ∨ α 1 = β 1 ∧ α 0 < β 0 := by
  rw [bivarInlex_def, MonomialOrder.comapEquiv_lt_iff, ← bivarLex_def, bivarLex_lt_iff,
    mapDomain_swap_zero, mapDomain_swap_zero, mapDomain_swap_one, mapDomain_swap_one]

@[simp, grind =]
theorem bivarInlex_le_iff {α β : Fin 2 →₀ ℕ} :
    α ≼[bivarInlex] β ↔ α 1 < β 1 ∨ α 1 = β 1 ∧ α 0 ≤ β 0 := by
  rw [bivarInlex_def, MonomialOrder.comapEquiv_le_iff, ← bivarLex_def, bivarLex_le_iff,
    mapDomain_swap_zero, mapDomain_swap_zero, mapDomain_swap_one, mapDomain_swap_one]

/-- Bivariate total-degree inverse lexicographic monomial order $\prec_{\mathrm{tdinlex}}$. -/
noncomputable def bivarTdinlex : MonomialOrder (Fin 2) := TauCeti.MonomialOrder.degRevLex

/-- Definitional equality `bivarTdinlex = TauCeti.MonomialOrder.degRevLex`. -/
theorem bivarTdinlex_def : bivarTdinlex = TauCeti.MonomialOrder.degRevLex := by
  unfold bivarTdinlex; rfl

@[simp, grind =]
theorem bivarTdinlex_lt_iff {α β : Fin 2 →₀ ℕ} :
    α ≺[bivarTdinlex] β ↔ α 0 + α 1 < β 0 + β 1 ∨ α 0 + α 1 = β 0 + β 1 ∧ α 0 < β 0 := by
  rw [bivarTdinlex_def, TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff_exists,
    TauCeti.ofDegRevLex_toDegRevLex, TauCeti.ofDegRevLex_toDegRevLex,
    degree_fin_two, degree_fin_two]
  refine or_congr_right ⟨fun ⟨hdeg, k, hk_eq, hk_lt⟩ ↦ ⟨hdeg, ?_⟩, fun ⟨hdeg, h0⟩ ↦ ⟨hdeg, ?_⟩⟩
  · fin_cases k
    · have := hk_eq 1 Fin.zero_lt_one; have : β 0 < α 0 := hk_lt; omega
    · have : β 1 < α 1 := hk_lt; omega
  · exact ⟨1, fun j hj ↦ absurd hj (by omega), by omega⟩

@[simp, grind =]
theorem bivarTdinlex_le_iff {α β : Fin 2 →₀ ℕ} :
    α ≼[bivarTdinlex] β ↔ α 0 + α 1 < β 0 + β 1 ∨ α 0 + α 1 = β 0 + β 1 ∧ α 0 ≤ β 0 := by
  rw [le_iff_eq_or_lt, bivarTdinlex.toSyn.injective.eq_iff, ext_fin_two, bivarTdinlex_lt_iff]
  omega

/-! ### 2. Polynomial $\prec$-degree comparisons -/

section PolyPrecDegree

/-- Polynomial lower-degree relation $f \prec g$, comparing `m.withBotDegree`. -/
def polyPrecLt {σ K : Type*} [CommSemiring K] (m : MonomialOrder σ)
    (f g : MvPolynomial σ K) : Prop :=
  m.toWithBotSyn (m.withBotDegree f) < m.toWithBotSyn (m.withBotDegree g)

/-- Definitional characterization of `polyPrecLt`. -/
theorem polyPrecLt_def {σ K : Type*} [CommSemiring K] (m : MonomialOrder σ)
    (f g : MvPolynomial σ K) :
    polyPrecLt m f g ↔ m.toWithBotSyn (m.withBotDegree f) < m.toWithBotSyn (m.withBotDegree g) :=
  Iff.rfl

/-- Polynomial lower-or-equal-degree relation $f \preceq g$, comparing `m.withBotDegree`. -/
def polyPrecLe {σ K : Type*} [CommSemiring K] (m : MonomialOrder σ)
    (f g : MvPolynomial σ K) : Prop :=
  m.toWithBotSyn (m.withBotDegree f) ≤ m.toWithBotSyn (m.withBotDegree g)

/-- Definitional characterization of `polyPrecLe`. -/
theorem polyPrecLe_def {σ K : Type*} [CommSemiring K] (m : MonomialOrder σ)
    (f g : MvPolynomial σ K) :
    polyPrecLe m f g ↔ m.toWithBotSyn (m.withBotDegree f) ≤ m.toWithBotSyn (m.withBotDegree g) :=
  Iff.rfl

/-- On nonzero polynomials `f ≠ 0` and `g ≠ 0`, `polyPrecLt m f g` agrees with
`m.degree f ≺[m] m.degree g`. -/
theorem polyPrecLt_iff_degree_lt {σ K : Type*} [CommSemiring K] (m : MonomialOrder σ)
    {f g : MvPolynomial σ K} (hf : f ≠ 0) (hg : g ≠ 0) :
    polyPrecLt m f g ↔ m.degree f ≺[m] m.degree g := by
  rw [polyPrecLt_def, (m.withBotDegree_eq_coe_degree_iff f).2 hf,
    (m.withBotDegree_eq_coe_degree_iff g).2 hg, m.toWithBotSyn_apply_coe,
    m.toWithBotSyn_apply_coe, WithBot.coe_lt_coe]

/-- On nonzero polynomials `f ≠ 0` and `g ≠ 0`, `polyPrecLe m f g` agrees with
`m.degree f ≼[m] m.degree g`. -/
theorem polyPrecLe_iff_degree_le {σ K : Type*} [CommSemiring K] (m : MonomialOrder σ)
    {f g : MvPolynomial σ K} (hf : f ≠ 0) (hg : g ≠ 0) :
    polyPrecLe m f g ↔ m.degree f ≼[m] m.degree g := by
  rw [polyPrecLe_def, (m.withBotDegree_eq_coe_degree_iff f).2 hf,
    (m.withBotDegree_eq_coe_degree_iff g).2 hg, m.toWithBotSyn_apply_coe,
    m.toWithBotSyn_apply_coe, WithBot.coe_le_coe]

/-- Degree-reducing property `DR2` restated in terms of `polyPrecLe`. -/
theorem polyPrecLe_lagrangeProjector {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {Ξ : Finset (σ → K)} {P : Submodule K (MvPolynomial σ K)}
    (h : IsDegreeReducingSpace m Ξ P) (q : MvPolynomial σ K) :
    polyPrecLe m (h.isInterpolationSpace.lagrangeProjector q) q :=
  h.withBotDegree_lagrangeProjector_le q

/-- Finite-set $\prec$-degree $\delta(F) := \max_{f \in F} \delta(f)$ for a nonempty finite set
`F` containing at least one nonzero polynomial (returning `0` if empty/all-zero). -/
noncomputable def finsetPrecDeg {σ K : Type*} [CommSemiring K] (m : MonomialOrder σ)
    (F : Finset (MvPolynomial σ K)) : σ →₀ ℕ := by
  classical
  exact if hF : (F.filter (· ≠ 0)).Nonempty then
    m.toSyn.symm (((F.filter (· ≠ 0)).image (fun f ↦ m.toSyn (m.degree f))).max'
      (hF.image _))
  else 0

/-- Definitional formula for `finsetPrecDeg` when `F` contains a nonzero polynomial. -/
theorem finsetPrecDeg_def {σ K : Type*} [CommSemiring K] [DecidableEq (MvPolynomial σ K)]
    (m : MonomialOrder σ) {F : Finset (MvPolynomial σ K)}
    (hF : (F.filter (· ≠ 0)).Nonempty) :
    finsetPrecDeg m F =
      m.toSyn.symm (((F.filter (· ≠ 0)).image (fun f ↦ m.toSyn (m.degree f))).max'
        (hF.image _)) := by
  classical
  unfold finsetPrecDeg
  split_ifs with hF'
  · congr!
  · exact absurd hF (by convert hF')

/-- When `F` contains a nonzero polynomial, `finsetPrecDeg m F` is the greatest element of
`{m.degree f | f ∈ F ∧ f ≠ 0}` with respect to `m`. -/
theorem isGreatest_finsetPrecDeg {σ K : Type*} [CommSemiring K] (m : MonomialOrder σ)
    {F : Finset (MvPolynomial σ K)} (hF : ∃ f ∈ F, f ≠ 0) :
    (∃ f ∈ F, f ≠ 0 ∧ m.degree f = finsetPrecDeg m F) ∧
      ∀ f ∈ F, f ≠ 0 → m.degree f ≼[m] finsetPrecDeg m F := by
  classical
  have hne : (F.filter (· ≠ 0)).Nonempty :=
    let ⟨f, hf, h0⟩ := hF; ⟨f, Finset.mem_filter.2 ⟨hf, h0⟩⟩
  rw [finsetPrecDeg_def m hne]
  refine ⟨?_, fun f hf h0 ↦ ?_⟩
  · obtain ⟨f, hf_filt, hmax⟩ := Finset.mem_image.1
      (Finset.max'_mem _ (hne.image (fun f : MvPolynomial σ K ↦ m.toSyn (m.degree f))))
    obtain ⟨hf, h0⟩ := Finset.mem_filter.1 hf_filt
    exact ⟨f, hf, h0, m.toSyn.injective (by simpa using hmax)⟩
  · have hmem : m.toSyn (m.degree f) ∈ (F.filter (· ≠ 0)).image (fun g ↦ m.toSyn (m.degree g)) :=
      Finset.mem_image_of_mem (fun g ↦ m.toSyn (m.degree g)) (Finset.mem_filter.2 ⟨hf, h0⟩)
    simpa using Finset.le_max' _ _ hmem

end PolyPrecDegree

/-! ### 3. Lower coordinate rectangles and $L_x / L_y$ representations -/

/-- Lower coordinate rectangle $\mathrm{R}(\bm{\alpha})$ below `α : Fin 2 →₀ ℕ`. -/
noncomputable def rectLower (α : Fin 2 →₀ ℕ) : Finset (Fin 2 →₀ ℕ) :=
  (Finset.Iic (α 0) ×ˢ Finset.Iic (α 1)).map bivarExpEquiv.symm.toEquiv.toEmbedding

/-- Definitional formula for `rectLower`. -/
theorem rectLower_def (α : Fin 2 →₀ ℕ) :
    rectLower α =
      (Finset.Iic (α 0) ×ˢ Finset.Iic (α 1)).map bivarExpEquiv.symm.toEquiv.toEmbedding := by
  unfold rectLower; rfl

@[simp, grind =]
theorem mem_rectLower {α β : Fin 2 →₀ ℕ} : β ∈ rectLower α ↔ β ≤ α := by
  rw [rectLower_def, Finset.mem_map_equiv, Finset.mem_product, Finset.mem_Iic, Finset.mem_Iic,
    le_fin_two_iff]; rfl

/-- Finite bivariate set $\mathrm{L}_x(m_0, \ldots, m_\nu)$ built from `ms = [m_0, ..., m_ν]`. -/
noncomputable def lowerSetOfRowWidths (ms : List ℕ) : Finset (Fin 2 →₀ ℕ) :=
  (Finset.univ : Finset (Fin ms.length)).biUnion fun j ↦
    (Finset.Iic ms[j.1]).image fun i ↦ bivarExp i j.1

/-- Definitional formula for `lowerSetOfRowWidths`. -/
theorem lowerSetOfRowWidths_def (ms : List ℕ) :
    lowerSetOfRowWidths ms =
      (Finset.univ : Finset (Fin ms.length)).biUnion fun j ↦
        (Finset.Iic ms[j.1]).image fun i ↦ bivarExp i j.1 := by
  unfold lowerSetOfRowWidths; rfl

@[simp, grind =]
theorem mem_lowerSetOfRowWidths {ms : List ℕ} {α : Fin 2 →₀ ℕ} :
    α ∈ lowerSetOfRowWidths ms ↔ ∃ h : α 1 < ms.length, α 0 ≤ ms[α 1] := by
  rw [lowerSetOfRowWidths_def, Finset.mem_biUnion]
  refine ⟨?_, fun ⟨h1, h0⟩ ↦ ⟨⟨α 1, h1⟩, Finset.mem_univ _,
    Finset.mem_image.2 ⟨α 0, Finset.mem_Iic.2 h0, bivarExp_eta α⟩⟩⟩
  rintro ⟨⟨j, hj⟩, -, hi⟩; rcases Finset.mem_image.1 hi with ⟨i, hi_le, rfl⟩
  simp only [bivarExp_one, bivarExp_zero]; exact ⟨hj, Finset.mem_Iic.1 hi_le⟩

/-- Finite bivariate set $\mathrm{L}_y(n_0, \ldots, n_\lambda)$ from `ns = [n_0, ..., n_λ]`. -/
noncomputable def lowerSetOfColHeights (ns : List ℕ) : Finset (Fin 2 →₀ ℕ) :=
  (Finset.univ : Finset (Fin ns.length)).biUnion fun i ↦
    (Finset.Iic ns[i.1]).image fun j ↦ bivarExp i.1 j

/-- Definitional formula for `lowerSetOfColHeights`. -/
theorem lowerSetOfColHeights_def (ns : List ℕ) :
    lowerSetOfColHeights ns =
      (Finset.univ : Finset (Fin ns.length)).biUnion fun i ↦
        (Finset.Iic ns[i.1]).image fun j ↦ bivarExp i.1 j := by
  unfold lowerSetOfColHeights; rfl

@[simp, grind =]
theorem mem_lowerSetOfColHeights {ns : List ℕ} {α : Fin 2 →₀ ℕ} :
    α ∈ lowerSetOfColHeights ns ↔ ∃ h : α 0 < ns.length, α 1 ≤ ns[α 0] := by
  rw [lowerSetOfColHeights_def, Finset.mem_biUnion]
  refine ⟨?_, fun ⟨h0, h1⟩ ↦ ⟨⟨α 0, h0⟩, Finset.mem_univ _,
    Finset.mem_image.2 ⟨α 1, Finset.mem_Iic.2 h1, bivarExp_eta α⟩⟩⟩
  rintro ⟨⟨i, hi⟩, -, hj⟩; rcases Finset.mem_image.1 hj with ⟨j, hj_le, rfl⟩
  simp only [bivarExp_zero, bivarExp_one]; exact ⟨hi, Finset.mem_Iic.1 hj_le⟩

/-- Row maximum abscissa tuple $(m_0, m_1, \ldots, m_\nu)$ of `A : Finset (Fin 2 →₀ ℕ)`. -/
def rowLengths (A : Finset (Fin 2 →₀ ℕ)) : List ℕ :=
  if (A.filter fun α ↦ α 0 = 0).Nonempty then
    let ν := (A.filter fun α ↦ α 0 = 0).sup (· 1)
    List.ofFn fun j : Fin (ν + 1) ↦ (A.filter fun α ↦ α 1 = j.1).sup (· 0)
  else []

/-- Definitional formula for `rowLengths`. -/
theorem rowLengths_def (A : Finset (Fin 2 →₀ ℕ)) :
    rowLengths A =
      if (A.filter fun α ↦ α 0 = 0).Nonempty then
        let ν := (A.filter fun α ↦ α 0 = 0).sup (· 1)
        List.ofFn fun j : Fin (ν + 1) ↦ (A.filter fun α ↦ α 1 = j.1).sup (· 0)
      else [] := by
  unfold rowLengths; rfl

/-- Column maximum ordinate tuple $(n_0, n_1, \ldots, n_{m_0})$ of `A : Finset (Fin 2 →₀ ℕ)`. -/
def colLengths (A : Finset (Fin 2 →₀ ℕ)) : List ℕ :=
  if (A.filter fun α ↦ α 1 = 0).Nonempty then
    let m₀ := (A.filter fun α ↦ α 1 = 0).sup (· 0)
    List.ofFn fun i : Fin (m₀ + 1) ↦ (A.filter fun α ↦ α 0 = i.1).sup (· 1)
  else []

/-- Definitional formula for `colLengths`. -/
theorem colLengths_def (A : Finset (Fin 2 →₀ ℕ)) :
    colLengths A =
      if (A.filter fun α ↦ α 1 = 0).Nonempty then
        let m₀ := (A.filter fun α ↦ α 1 = 0).sup (· 0)
        List.ofFn fun i : Fin (m₀ + 1) ↦ (A.filter fun α ↦ α 0 = i.1).sup (· 1)
      else [] := by
  unfold colLengths; rfl

/-! ### 4. Point coordinates, slices, $S_x / S_y$, and indexings -/

private lemma ext_point_fin_two {F : Type*} {p q : Fin 2 → F} : p = q ↔ p 0 = q 0 ∧ p 1 = q 1 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ funext fun k ↦ by fin_cases k <;> assumption⟩

private lemma eta_point_fin_two {F : Type*} (p : Fin 2 → F) : ![p 0, p 1] = p :=
  ext_point_fin_two.2 ⟨rfl, rfl⟩

/-- Active abscissae (first coordinates) in `Ξ : Finset (Fin 2 → F)`. -/
noncomputable def xCoords {F : Type*} (Ξ : Finset (Fin 2 → F)) : Finset F := by
  classical exact Ξ.image (· 0)

/-- Explicit `Finset.image` formula for `xCoords`. -/
theorem xCoords_def {F : Type*} [DecidableEq F] (Ξ : Finset (Fin 2 → F)) :
    xCoords Ξ = Ξ.image (· 0) := by
  classical
  unfold xCoords; convert rfl

@[simp, grind =]
theorem mem_xCoords {F : Type*} {Ξ : Finset (Fin 2 → F)} {x : F} :
    x ∈ xCoords Ξ ↔ ∃ p ∈ Ξ, p 0 = x := by
  classical rw [xCoords_def, Finset.mem_image]

@[simp]
theorem xCoords_empty {F : Type*} : xCoords (∅ : Finset (Fin 2 → F)) = ∅ := by ext; simp

/-- Active ordinates (second coordinates) in `Ξ : Finset (Fin 2 → F)`. -/
noncomputable def yCoords {F : Type*} (Ξ : Finset (Fin 2 → F)) : Finset F := by
  classical exact Ξ.image (· 1)

/-- Explicit `Finset.image` formula for `yCoords`. -/
theorem yCoords_def {F : Type*} [DecidableEq F] (Ξ : Finset (Fin 2 → F)) :
    yCoords Ξ = Ξ.image (· 1) := by
  classical
  unfold yCoords; convert rfl

@[simp, grind =]
theorem mem_yCoords {F : Type*} {Ξ : Finset (Fin 2 → F)} {y : F} :
    y ∈ yCoords Ξ ↔ ∃ p ∈ Ξ, p 1 = y := by
  classical rw [yCoords_def, Finset.mem_image]

@[simp]
theorem yCoords_empty {F : Type*} : yCoords (∅ : Finset (Fin 2 → F)) = ∅ := by ext; simp

/-- Horizontal slice $\{x \in \mathrm{xCoords}(\Xi) : (x, y_0) \in \Xi\}$ on $y = y_0$. -/
noncomputable def rowSlice {F : Type*} (Ξ : Finset (Fin 2 → F)) (y₀ : F) : Finset F := by
  classical exact (xCoords Ξ).filter fun x ↦ ![x, y₀] ∈ Ξ

/-- Explicit `Finset.filter` formula for `rowSlice`. -/
theorem rowSlice_def {F : Type*} [DecidableEq F] (Ξ : Finset (Fin 2 → F)) (y₀ : F) :
    rowSlice Ξ y₀ = (xCoords Ξ).filter fun x ↦ ![x, y₀] ∈ Ξ := by
  unfold rowSlice; convert rfl

@[simp, grind =]
theorem mem_rowSlice {F : Type*} {Ξ : Finset (Fin 2 → F)} {y₀ x : F} :
    x ∈ rowSlice Ξ y₀ ↔ ![x, y₀] ∈ Ξ := by
  classical rw [rowSlice_def, Finset.mem_filter, mem_xCoords]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨![x, y₀], h, rfl⟩, h⟩⟩

/-- Vertical slice $\{y \in \mathrm{yCoords}(\Xi) : (x_0, y) \in \Xi\}$ on $x = x_0$. -/
noncomputable def colSlice {F : Type*} (Ξ : Finset (Fin 2 → F)) (x₀ : F) : Finset F := by
  classical exact (yCoords Ξ).filter fun y ↦ ![x₀, y] ∈ Ξ

/-- Explicit `Finset.filter` formula for `colSlice`. -/
theorem colSlice_def {F : Type*} [DecidableEq F] (Ξ : Finset (Fin 2 → F)) (x₀ : F) :
    colSlice Ξ x₀ = (yCoords Ξ).filter fun y ↦ ![x₀, y] ∈ Ξ := by
  unfold colSlice; convert rfl

@[simp, grind =]
theorem mem_colSlice {F : Type*} {Ξ : Finset (Fin 2 → F)} {x₀ y : F} :
    y ∈ colSlice Ξ x₀ ↔ ![x₀, y] ∈ Ξ := by
  classical rw [colSlice_def, Finset.mem_filter, mem_yCoords]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨![x₀, y], h, rfl⟩, h⟩⟩

/-- Canonical horizontal lower set $S_x(\Xi) \subset \mathbb{N}^2$. -/
noncomputable def rowLowerSet {F : Type*} (Ξ : Finset (Fin 2 → F)) : Finset (Fin 2 →₀ ℕ) :=
  (Finset.range (xCoords Ξ).card).biUnion fun i ↦
    (Finset.range ((yCoords Ξ).filter fun y ↦ i < (rowSlice Ξ y).card).card).image fun j ↦
      bivarExp i j

/-- Definitional formula for `rowLowerSet`. -/
theorem rowLowerSet_def {F : Type*} (Ξ : Finset (Fin 2 → F)) :
    rowLowerSet Ξ =
      (Finset.range (xCoords Ξ).card).biUnion fun i ↦
        (Finset.range ((yCoords Ξ).filter fun y ↦ i < (rowSlice Ξ y).card).card).image fun j ↦
          bivarExp i j := by
  unfold rowLowerSet; rfl

@[simp, grind =]
theorem mem_rowLowerSet {F : Type*} {Ξ : Finset (Fin 2 → F)} {α : Fin 2 →₀ ℕ} :
    α ∈ rowLowerSet Ξ ↔ α 1 < ((yCoords Ξ).filter fun y ↦ α 0 < (rowSlice Ξ y).card).card := by
  rw [rowLowerSet_def, Finset.mem_biUnion]; refine ⟨?_, fun h1 ↦ ?_⟩
  · rintro ⟨i, -, hmem⟩; rcases Finset.mem_image.1 hmem with ⟨j, hj, rfl⟩
    simpa using Finset.mem_range.1 hj
  · obtain ⟨y, hy⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt h1)
    have hx_sub : rowSlice Ξ y ⊆ xCoords Ξ := fun x hx ↦
      mem_xCoords.2 ⟨![x, y], mem_rowSlice.1 hx, rfl⟩
    have h0_lt : α 0 < (xCoords Ξ).card :=
      lt_of_lt_of_le (Finset.mem_filter.1 hy).2 (Finset.card_le_card hx_sub)
    exact ⟨α 0, Finset.mem_range.2 h0_lt,
      Finset.mem_image.2 ⟨α 1, Finset.mem_range.2 h1, bivarExp_eta α⟩⟩

/-- Canonical vertical lower set $S_y(\Xi) \subset \mathbb{N}^2$. -/
noncomputable def colLowerSet {F : Type*} (Ξ : Finset (Fin 2 → F)) : Finset (Fin 2 →₀ ℕ) :=
  (Finset.range (yCoords Ξ).card).biUnion fun j ↦
    (Finset.range ((xCoords Ξ).filter fun x ↦ j < (colSlice Ξ x).card).card).image fun i ↦
      bivarExp i j

/-- Definitional formula for `colLowerSet`. -/
theorem colLowerSet_def {F : Type*} (Ξ : Finset (Fin 2 → F)) :
    colLowerSet Ξ =
      (Finset.range (yCoords Ξ).card).biUnion fun j ↦
        (Finset.range ((xCoords Ξ).filter fun x ↦ j < (colSlice Ξ x).card).card).image fun i ↦
          bivarExp i j := by
  unfold colLowerSet; rfl

@[simp, grind =]
theorem mem_colLowerSet {F : Type*} {Ξ : Finset (Fin 2 → F)} {α : Fin 2 →₀ ℕ} :
    α ∈ colLowerSet Ξ ↔ α 0 < ((xCoords Ξ).filter fun x ↦ α 1 < (colSlice Ξ x).card).card := by
  rw [colLowerSet_def, Finset.mem_biUnion]; refine ⟨?_, fun h0 ↦ ?_⟩
  · rintro ⟨j, -, hmem⟩; rcases Finset.mem_image.1 hmem with ⟨i, hi, rfl⟩
    simpa using Finset.mem_range.1 hi
  · obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt h0)
    have hy_sub : colSlice Ξ x ⊆ yCoords Ξ := fun y hy ↦
      mem_yCoords.2 ⟨![x, y], mem_colSlice.1 hy, rfl⟩
    have h1_lt : α 1 < (yCoords Ξ).card :=
      lt_of_lt_of_le (Finset.mem_filter.1 hx).2 (Finset.card_le_card hy_sub)
    exact ⟨α 1, Finset.mem_range.2 h1_lt,
      Finset.mem_image.2 ⟨α 0, Finset.mem_range.2 h0, bivarExp_eta α⟩⟩

/-- Horizontal line covering $l_0^x, \ldots, l_\nu^x$ of `Ξ` ordered by non-increasing width. -/
structure HorizontalIndexing {F : Type*} (Ξ : Finset (Fin 2 → F)) where
  /-- Duplicate-free list $y_0, \ldots, y_\nu$ of active ordinates covering `Ξ`. -/
  rows : List F
  /-- Distinctness of the horizontal lines $y = y_j$. -/
  rows_nodup : rows.Nodup
  /-- Membership in `rows` coincides with `yCoords Ξ`. -/
  mem_rows_iff : ∀ y, y ∈ rows ↔ y ∈ yCoords Ξ
  /-- Row slice cardinalities `#H_j(Ξ)` are antitone in `j`. -/
  antitone_card : Antitone fun j : Fin rows.length ↦ (rowSlice Ξ rows[j.1]).card
  /-- Enumeration of abscissae $x_{0, j}, \ldots, x_{m_j, j}$ on line $y = y_j$. -/
  rowPoints : Fin rows.length → List F
  /-- Distinctness of abscissae within each row. -/
  rowPoints_nodup : ∀ j, (rowPoints j).Nodup
  /-- Membership in `rowPoints j` coincides with `rowSlice Ξ rows[j]`. -/
  mem_rowPoints_iff : ∀ (j : Fin rows.length) (x : F), x ∈ rowPoints j ↔ x ∈ rowSlice Ξ rows[j.1]

/-- Vertical line covering $l_0^y, \ldots, l_\lambda^y$ of `Ξ` ordered by non-increasing height. -/
structure VerticalIndexing {F : Type*} (Ξ : Finset (Fin 2 → F)) where
  /-- Duplicate-free list $x_0, \ldots, x_\lambda$ of active abscissae covering `Ξ`. -/
  cols : List F
  /-- Distinctness of the vertical lines $x = x_i$. -/
  cols_nodup : cols.Nodup
  /-- Membership in `cols` coincides with `xCoords Ξ`. -/
  mem_cols_iff : ∀ x, x ∈ cols ↔ x ∈ xCoords Ξ
  /-- Column slice cardinalities `#V_i(Ξ)` are antitone in `i`. -/
  antitone_card : Antitone fun i : Fin cols.length ↦ (colSlice Ξ cols[i.1]).card
  /-- Enumeration of ordinates $y_{i, 0}, \ldots, y_{i, n_i}$ on line $x = x_i$. -/
  colPoints : Fin cols.length → List F
  /-- Distinctness of ordinates within each column. -/
  colPoints_nodup : ∀ i, (colPoints i).Nodup
  /-- Membership in `colPoints i` coincides with `colSlice Ξ cols[i]`. -/
  mem_colPoints_iff : ∀ (i : Fin cols.length) (y : F), y ∈ colPoints i ↔ y ∈ colSlice Ξ cols[i.1]

/-! ### 5. Bivariate monomial subspaces, Cartesian sets, and reduced Gröbner bases -/

/-- Bivariate polynomial subspace $\mathrm{Span}_F\{x^i y^j : (i, j) \in A\}$ of polynomials
supported on `A : Finset (Fin 2 →₀ ℕ)`. -/
noncomputable def bivarMonomialSubmodule (F : Type*) [Field F] (A : Finset (Fin 2 →₀ ℕ)) :
    Submodule F (MvPolynomial (Fin 2) F) := restrictSupport F (A : Set (Fin 2 →₀ ℕ))

/-- Definitional formula for `bivarMonomialSubmodule`. -/
theorem bivarMonomialSubmodule_def (F : Type*) [Field F] (A : Finset (Fin 2 →₀ ℕ)) :
    bivarMonomialSubmodule F A = restrictSupport F (A : Set (Fin 2 →₀ ℕ)) := by
  unfold bivarMonomialSubmodule; rfl

@[simp, grind =]
theorem mem_bivarMonomialSubmodule_iff {F : Type*} [Field F]
    {A : Finset (Fin 2 →₀ ℕ)} {p : MvPolynomial (Fin 2) F} :
    p ∈ bivarMonomialSubmodule F A ↔ p.support ⊆ A := by
  rw [bivarMonomialSubmodule_def, mem_restrictSupport_iff, Finset.coe_subset]

/-- A finite bivariate point set `Ξ : Finset (Fin 2 → F)` is `A`-Cartesian
($\mathcal{A}$-Cartesian) when `A` is a lower set in `Fin 2 →₀ ℕ` and coordinate sequences
`x y : ℕ → F`, injective on the indices used by `A`, parameterize `Ξ`. -/
def IsCartesianWith {F : Type*} (Ξ : Finset (Fin 2 → F)) (A : Finset (Fin 2 →₀ ℕ)) : Prop :=
  IsLowerSet (A : Set (Fin 2 →₀ ℕ)) ∧
    ∃ (x y : ℕ → F),
      Set.InjOn x {i | ∃ α ∈ A, α 0 = i} ∧
      Set.InjOn y {j | ∃ α ∈ A, α 1 = j} ∧
      ∀ p : Fin 2 → F, p ∈ Ξ ↔ ∃ α ∈ A, p = ![x (α 0), y (α 1)]

/-- Definitional formula for `IsCartesianWith`. -/
theorem isCartesianWith_def {F : Type*} (Ξ : Finset (Fin 2 → F)) (A : Finset (Fin 2 →₀ ℕ)) :
    IsCartesianWith Ξ A ↔
      IsLowerSet (A : Set (Fin 2 →₀ ℕ)) ∧
        ∃ (x y : ℕ → F),
          Set.InjOn x {i | ∃ α ∈ A, α 0 = i} ∧
          Set.InjOn y {j | ∃ α ∈ A, α 1 = j} ∧
          ∀ p : Fin 2 → F, p ∈ Ξ ↔ ∃ α ∈ A, p = ![x (α 0), y (α 1)] := Iff.rfl

/-- `Ξ` is Cartesian when `IsCartesianWith Ξ A` holds for some `A : Finset (Fin 2 →₀ ℕ)`. -/
def IsCartesian {F : Type*} (Ξ : Finset (Fin 2 → F)) : Prop := ∃ A, IsCartesianWith Ξ A

/-- Definitional formula for `IsCartesian`. -/
theorem isCartesian_def {F : Type*} (Ξ : Finset (Fin 2 → F)) :
    IsCartesian Ξ ↔ ∃ A, IsCartesianWith Ξ A := Iff.rfl

/-- Canonical reduced monic Gröbner basis of `vanishingIdeal F ↑Ξ` as a `Finset`. -/
noncomputable def reducedGroebnerFinset {F : Type*} [Field F] (m : MonomialOrder (Fin 2))
    (Ξ : Finset (Fin 2 → F)) : Finset (MvPolynomial (Fin 2) F) := by
  classical
  exact if Ξ.Nonempty then ((monomialBorder (m.standardMonomialsFinset Ξ)).filter
      fun β ↦ Minimal (· ∉ (m.standardMonomialsFinset Ξ : Set (Fin 2 →₀ ℕ))) β).image
      (fun β ↦ monomial β (1 : F) - m.normalForm (vanishingIdeal F (Ξ : Set (Fin 2 → F)))
        (monomial β (1 : F)))
  else {1}

/-- Definitional formula for `reducedGroebnerFinset` when `Ξ` is nonempty. -/
theorem reducedGroebnerFinset_of_nonempty {F : Type*} [Field F] (m : MonomialOrder (Fin 2))
    {Ξ : Finset (Fin 2 → F)} (hΞ : Ξ.Nonempty) :
    reducedGroebnerFinset m Ξ = by
      classical
      exact ((monomialBorder (m.standardMonomialsFinset Ξ)).filter
          fun β ↦ Minimal (· ∉ (m.standardMonomialsFinset Ξ : Set (Fin 2 →₀ ℕ))) β).image
          (fun β ↦ monomial β (1 : F) - m.normalForm (vanishingIdeal F (Ξ : Set (Fin 2 → F)))
            (monomial β (1 : F))) := by
  classical
  unfold reducedGroebnerFinset
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hΞ h]

/-- Definitional formula for `reducedGroebnerFinset` on the empty set. -/
@[simp]
theorem reducedGroebnerFinset_empty {F : Type*} [Field F] (m : MonomialOrder (Fin 2)) :
    reducedGroebnerFinset m (∅ : Finset (Fin 2 → F)) = {1} := by
  classical
  unfold reducedGroebnerFinset
  simp

end Papers.arxiv_1001_1186
