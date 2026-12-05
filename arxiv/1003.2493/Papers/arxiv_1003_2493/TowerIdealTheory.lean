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

public import Papers.arxiv_1003_2493.QuasiTowerSets
public import TauCeti.Data.Finsupp.MonomialOrder.DegRevLex
public import TauCeti.RingTheory.Ideal.Colon
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure
import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced
import TauCeti.RingTheory.MvPolynomial.Groebner.Buchberger
import TauCeti.RingTheory.MvPolynomial.Groebner.Elimination
import Mathlib.Tactic

/-!
# Vanishing Ideals, Point Indexing, and Quasi-Tower DRIMB Theorems

This module formalizes the vanishing-ideal colon lemmas, point-indexing and bivariate Newton
polynomial constructions, and the degree-reducing interpolation monomial basis (DRIMB) theorems
for tower and quasi-tower point sets in Tian Dong, Xiaoying Wang, Shugong Zhang, and Peng Li,
*Bivariate Quasi-Tower Sets and Their Associated Lagrange Interpolation Bases*
(`arXiv:1003.2493v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1003_2493.sliceVanishingPoly`,
  `Papers.arxiv_1003_2493.vanishingIdeal_colon_vanishingIdeal_of_isClosed`,
  `Papers.arxiv_1003_2493.isClosed_zariskiClosure_of_finite`,
  `Papers.arxiv_1003_2493.vanishingIdeal_colon_vanishingIdeal_of_finite`,
  `Papers.arxiv_1003_2493.vanishingIdeal_colon_vanishingIdeal`,
  `Papers.arxiv_1003_2493.colon_singleton_eq_span_of_inf_eq_span`:
  slice vanishing polynomials and ideal quotient lemmas for affine varieties and finite point sets
  (Lemma 8, Lemma 9).
* `Papers.arxiv_1003_2493.horizNewtonPoly`, `Papers.arxiv_1003_2493.vertNewtonPoly`,
  `Papers.arxiv_1003_2493.eval_horizNewtonPoly_of_invLex_le`,
  `Papers.arxiv_1003_2493.eval_vertNewtonPoly_of_lex_le`,
  `Papers.arxiv_1003_2493.horizNewtonBasisFinset`,
  `Papers.arxiv_1003_2493.vertNewtonBasisFinset`:
  bivariate Newton polynomials `ϕ_{ij}^x`, `ϕ_{ij}^y`, their Kronecker-delta evaluations, and the
  Newton basis sets `Q_x`, `Q_y`.
* `Papers.arxiv_1003_2493.isDRIMB_of_isXTowerSet`,
  `Papers.arxiv_1003_2493.isDRIMB_of_isYTowerSet`,
  `Papers.arxiv_1003_2493.isDRIMB_of_isQuasiXTowerSet`,
  `Papers.arxiv_1003_2493.isDRIMB_of_isQuasiYTowerSet`,
  `Papers.arxiv_1003_2493.isDRIMB_lex`, `Papers.arxiv_1003_2493.isDRIMB_invLex`:
  Theorem 2, Theorem 10, Theorem 12, and the DRIMB parts of Lemma 14 characterizing `S_x(Ξ)`
  (w.r.t. `degLex`/`lex`) and `S_y(Ξ)` (w.r.t. `degRevLex`/`invLex`).

## Source correspondence

* Section 2, Theorem 2: `isDRIMB_of_isXTowerSet`, `isDRIMB_of_isYTowerSet`.
* Section 4, Lemma 8 and Lemma 9:
  `vanishingIdeal_colon_vanishingIdeal_of_isClosed`,
  `vanishingIdeal_colon_vanishingIdeal_of_finite`,
  `vanishingIdeal_colon_vanishingIdeal`, `colon_singleton_eq_span_of_inf_eq_span`.
* Section 4, Theorem 10, Theorem 12, and Lemma 14: `groebnerEscalierExp_eq_expLowerSet_lowerSetX`,
  `groebnerEscalierExp_eq_expLowerSet_lowerSetY`, `isDRIMB_of_isQuasiXTowerSet`,
  `isDRIMB_of_isQuasiYTowerSet`, `isDRIMB_lex`, `isDRIMB_invLex`.
-/

@[expose] public section

namespace Papers.arxiv_1003_2493

section BivariateOrdersAndIdeals

open scoped MonomialOrder

variable {F : Type*} [Field F]

/-- Every element of `degLex` on `Fin 2` satisfies `y ≺ x`. -/
theorem bivariateExp_lt_degLex_yx :
    bivariateExp 0 1 ≺[MonomialOrder.degLex] bivariateExp 1 0 := by
  rw [bivariateExp_lt_degLex_iff]
  right; exact ⟨rfl, by omega⟩

/-- Bivariate `degRevLex` order on `Fin 2` satisfying `y ≺ x`. -/
theorem bivariateExp_lt_degRevLex_yx :
    bivariateExp 0 1 ≺[TauCeti.MonomialOrder.degRevLex] bivariateExp 1 0 :=
  y_lt_x_degRevLex

/-- Univariate slice vanishing polynomial `∏_{a ∈ S} (X r - C a)` in variable `r : Fin 2`. -/
noncomputable def sliceVanishingPoly (r : Fin 2) (S : Finset F) : MvPolynomial (Fin 2) F :=
  ∏ a ∈ S, (MvPolynomial.X r - MvPolynomial.C a)

theorem sliceVanishingPoly_def (r : Fin 2) (S : Finset F) :
    sliceVanishingPoly (F := F) r S = ∏ a ∈ S, (MvPolynomial.X r - MvPolynomial.C a) := rfl

theorem eval_sliceVanishingPoly (r : Fin 2) (S : Finset F) (p : Fin 2 → F) :
    MvPolynomial.eval p (sliceVanishingPoly r S) = ∏ a ∈ S, (p r - a) := by
  simp [sliceVanishingPoly, map_prod]

theorem eval_sliceVanishingPoly_eq_zero_iff (r : Fin 2) (S : Finset F) (p : Fin 2 → F) :
    MvPolynomial.eval p (sliceVanishingPoly r S) = 0 ↔ p r ∈ S := by
  rw [eval_sliceVanishingPoly, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

theorem sliceVanishingPoly_monic_and_degree (m : MonomialOrder (Fin 2)) (r : Fin 2)
    (S : Finset F) :
    m.degree (sliceVanishingPoly r S) = Finsupp.single r S.card ∧
      m.Monic (sliceVanishingPoly r S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [sliceVanishingPoly]
  | @insert a s ha ih =>
    rw [sliceVanishingPoly, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hlin_deg : m.degree (MvPolynomial.X r - MvPolynomial.C a) = Finsupp.single r 1 := by
      refine m.toSyn.injective (le_antisymm ?_ ?_)
      · refine m.degree_le_iff.mpr fun c hc ↦ ?_
        rw [sub_eq_add_neg] at hc
        rcases Finset.mem_union.mp (MvPolynomial.support_add hc) with hcX | hcC
        · rw [Finset.mem_singleton.mp (MvPolynomial.support_X.subset hcX)]
        · rw [← map_neg, MvPolynomial.C_apply] at hcC
          rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hcC)]
          simp
      · refine m.le_degree (MvPolynomial.mem_support_iff.mpr ?_)
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C]
        simp [(Finsupp.single_ne_zero.mpr one_ne_zero).symm]
    have hlin_mon : m.Monic (MvPolynomial.X r - MvPolynomial.C a) := by
      rw [MonomialOrder.Monic, MonomialOrder.leadingCoeff, hlin_deg, MvPolynomial.coeff_sub,
        MvPolynomial.coeff_X, MvPolynomial.coeff_C]
      simp [(Finsupp.single_ne_zero.mpr one_ne_zero).symm]
    have hmul : m.Monic ((MvPolynomial.X r - MvPolynomial.C a) * sliceVanishingPoly r s) :=
      hlin_mon.mul ih.2
    have hdeg_mul := m.degree_mul hlin_mon.ne_zero ih.2.ne_zero
    change m.degree ((MvPolynomial.X r - MvPolynomial.C a) * sliceVanishingPoly r s) = _ ∧ _
    refine ⟨?_, hmul⟩
    rw [hdeg_mul, hlin_deg, ih.1, ← Finsupp.single_add, add_comm 1 s.card]

/-- For any subset `Ξ ⊆ F^σ` and Zariski-closed subset `Ξ' ⊆ F^σ` (an affine variety in `F^σ`),
the ideal quotient `I(Ξ) : I(Ξ')` equals the vanishing ideal `I(Ξ \ Ξ')`. -/
theorem vanishingIdeal_colon_vanishingIdeal_of_isClosed {σ : Type*} (Ξ : Set (σ → F))
    {Ξ' : Set (σ → F)} (hΞ' : (MvPolynomial.zariskiClosure F).IsClosed Ξ') :
    (MvPolynomial.vanishingIdeal F Ξ).colon (MvPolynomial.vanishingIdeal F Ξ') =
      MvPolynomial.vanishingIdeal F (Ξ \ Ξ') := by
  ext f
  simp only [Submodule.mem_colon, SetLike.mem_coe, MvPolynomial.mem_vanishingIdeal_iff,
    Set.mem_sdiff, smul_eq_mul, map_mul]
  constructor
  · rintro hf p ⟨hpΞ, hpΞ'⟩
    have hp_cl : p ∉ MvPolynomial.zariskiClosure F Ξ' := by rwa [hΞ'.closure_eq]
    rw [MvPolynomial.mem_zariskiClosure_iff] at hp_cl
    push Not at hp_cl
    obtain ⟨g, hgI, hgp⟩ := hp_cl
    exact (mul_eq_zero.mp (hf g hgI p hpΞ)).resolve_right hgp
  · intro hf g hg p hpΞ
    by_cases hpΞ' : p ∈ Ξ'
    · rw [hg p hpΞ', mul_zero]
    · rw [hf p ⟨hpΞ, hpΞ'⟩, zero_mul]

/-- Every finite subset of an affine space `F^σ` over a field `F` is Zariski closed. -/
theorem isClosed_zariskiClosure_of_finite {σ : Type*} {Ξ' : Set (σ → F)} (hΞ' : Ξ'.Finite) :
    (MvPolynomial.zariskiClosure F).IsClosed Ξ' := by
  classical
  refine ClosureOperator.isClosed_iff_closure_le.mpr fun p hp ↦ ?_
  by_contra hpnot
  let s : hΞ'.toFinset → σ := fun q ↦
    Classical.choose (Function.ne_iff.mp fun h : p = q.1 ↦ hpnot (h ▸ hΞ'.mem_toFinset.mp q.2))
  have hs (q : hΞ'.toFinset) : p (s q) ≠ q.1 (s q) :=
    Classical.choose_spec
      (Function.ne_iff.mp fun h : p = q.1 ↦ hpnot (h ▸ hΞ'.mem_toFinset.mp q.2))
  let g : MvPolynomial σ F :=
    ∏ q ∈ hΞ'.toFinset.attach, (MvPolynomial.X (s q) - MvPolynomial.C (q.1 (s q)))
  have hg0 : ∀ y ∈ Ξ', MvPolynomial.aeval y g = 0 := fun y hy ↦ by
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_attach _ ⟨y, hΞ'.mem_toFinset.mpr hy⟩) (by simp)
  have hgp : MvPolynomial.aeval p g ≠ 0 := by
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro q _
    simpa [sub_ne_zero] using hs q
  exact hgp (MvPolynomial.mem_zariskiClosure_iff.mp hp g hg0)

/-- For any subset `Ξ ⊆ F^σ` and finite subset `Ξ' ⊆ F^σ`, the ideal quotient `I(Ξ) : I(Ξ')`
equals `I(Ξ \ Ξ')`. -/
theorem vanishingIdeal_colon_vanishingIdeal_of_finite {σ : Type*} (Ξ : Set (σ → F))
    {Ξ' : Set (σ → F)} (hΞ' : Ξ'.Finite) :
    (MvPolynomial.vanishingIdeal F Ξ).colon (MvPolynomial.vanishingIdeal F Ξ') =
      MvPolynomial.vanishingIdeal F (Ξ \ Ξ') :=
  vanishingIdeal_colon_vanishingIdeal_of_isClosed Ξ (isClosed_zariskiClosure_of_finite hΞ')

/-- For finite point sets `Ξ, Ξ' ⊂ F^2`, the ideal quotient `I(Ξ) : I(Ξ')` equals `I(Ξ \ Ξ')`. -/
theorem vanishingIdeal_colon_vanishingIdeal [DecidableEq (Fin 2 → F)]
    (Ξ Ξ' : Finset (Fin 2 → F)) :
    (MvPolynomial.vanishingIdeal F (Ξ : Set (Fin 2 → F))).colon
        (MvPolynomial.vanishingIdeal F (Ξ' : Set (Fin 2 → F))) =
      MvPolynomial.vanishingIdeal F ((Ξ \ Ξ' : Finset (Fin 2 → F)) : Set (Fin 2 → F)) := by
  rw [Finset.coe_sdiff]
  exact vanishingIdeal_colon_vanishingIdeal_of_finite _ Ξ'.finite_toSet

/-- For any ideal `I` and nonzero `g` in a domain `R`, if `g • S` generates `I ∩ ⟨g⟩`, then `S`
generates `I : ⟨g⟩`. -/
theorem colon_singleton_eq_span_of_inf_eq_span {R : Type*} [CommRing R] [IsDomain R]
    {I : Ideal R} {g : R} (hg : g ≠ 0) {S : Set R}
    (hS : I ⊓ Ideal.span {g} = Ideal.span ((g * ·) '' S)) :
    I.colon (Ideal.span {g}) = Ideal.span S := by
  have hS' : I ⊓ Ideal.span {g} = Ideal.span {g} * Ideal.span S := by
    rw [hS, Ideal.span_mul_span, Set.singleton_mul]
  have hcol := Ideal.colon_singleton_eq_of_inf_span_singleton_eq
    (fun _ _ h ↦ mul_left_cancel₀ hg h) hS'
  rw [← hcol]
  ext x
  simp [Submodule.mem_colon]

end BivariateOrdersAndIdeals

section HorizontalVerticalNewtonBases

open scoped MonomialOrder

variable {F : Type*} [Field F]

/-- Unnormalized horizontal Newton polynomial
`\prod_{t=0}^{j-1}(Y - y_t)\prod_{s=0}^{i-1}(X - x_{sj})`
associated to a horizontal point indexing `idx : HorizPointIndexing Ξ`. -/
noncomputable def rawHorizNewtonPoly {Ξ : Finset (Fin 2 → F)} (idx : HorizPointIndexing Ξ)
    (j : Fin (ordinates Ξ).card) (i : Fin (horizSlice Ξ (idx.y j)).card) :
    MvPolynomial (Fin 2) F :=
  (∏ t : Fin j.1, (MvPolynomial.X 1 - MvPolynomial.C (idx.y ⟨t.1, lt_trans t.2 j.2⟩))) *
    (∏ s : Fin i.1, (MvPolynomial.X 0 - MvPolynomial.C (idx.x j ⟨s.1, lt_trans s.2 i.2⟩)))

theorem rawHorizNewtonPoly_def {Ξ : Finset (Fin 2 → F)} (idx : HorizPointIndexing Ξ)
    (j : Fin (ordinates Ξ).card) (i : Fin (horizSlice Ξ (idx.y j)).card) :
    rawHorizNewtonPoly idx j i =
      (∏ t : Fin j.1, (MvPolynomial.X 1 - MvPolynomial.C (idx.y ⟨t.1, lt_trans t.2 j.2⟩))) *
        (∏ s : Fin i.1, (MvPolynomial.X 0 - MvPolynomial.C (idx.x j ⟨s.1, lt_trans s.2 i.2⟩))) :=
  rfl

/-- Normalized horizontal Newton polynomial `\phi_{ij}^x` obtained by scaling
`rawHorizNewtonPoly idx j i` to take value `1` at `idx.pt j i`. -/
noncomputable def horizNewtonPoly {Ξ : Finset (Fin 2 → F)} (idx : HorizPointIndexing Ξ)
    (j : Fin (ordinates Ξ).card) (i : Fin (horizSlice Ξ (idx.y j)).card) :
    MvPolynomial (Fin 2) F :=
  MvPolynomial.C ((MvPolynomial.eval (idx.pt j i) (rawHorizNewtonPoly idx j i))⁻¹) *
    rawHorizNewtonPoly idx j i

theorem horizNewtonPoly_def {Ξ : Finset (Fin 2 → F)} (idx : HorizPointIndexing Ξ)
    (j : Fin (ordinates Ξ).card) (i : Fin (horizSlice Ξ (idx.y j)).card) :
    horizNewtonPoly idx j i =
      MvPolynomial.C ((MvPolynomial.eval (idx.pt j i) (rawHorizNewtonPoly idx j i))⁻¹) *
        rawHorizNewtonPoly idx j i := rfl

/-- Unnormalized vertical Newton polynomial
`\prod_{s=0}^{i-1}(X - x_s)\prod_{t=0}^{j-1}(Y - y_{it})`
associated to a vertical point indexing `idx : VertPointIndexing Ξ`. -/
noncomputable def rawVertNewtonPoly {Ξ : Finset (Fin 2 → F)} (idx : VertPointIndexing Ξ)
    (i : Fin (abscissae Ξ).card) (j : Fin (vertSlice Ξ (idx.x i)).card) :
    MvPolynomial (Fin 2) F :=
  (∏ s : Fin i.1, (MvPolynomial.X 0 - MvPolynomial.C (idx.x ⟨s.1, lt_trans s.2 i.2⟩))) *
    (∏ t : Fin j.1, (MvPolynomial.X 1 - MvPolynomial.C (idx.y i ⟨t.1, lt_trans t.2 j.2⟩)))

theorem rawVertNewtonPoly_def {Ξ : Finset (Fin 2 → F)} (idx : VertPointIndexing Ξ)
    (i : Fin (abscissae Ξ).card) (j : Fin (vertSlice Ξ (idx.x i)).card) :
    rawVertNewtonPoly idx i j =
      (∏ s : Fin i.1, (MvPolynomial.X 0 - MvPolynomial.C (idx.x ⟨s.1, lt_trans s.2 i.2⟩))) *
        (∏ t : Fin j.1, (MvPolynomial.X 1 - MvPolynomial.C (idx.y i ⟨t.1, lt_trans t.2 j.2⟩))) :=
  rfl

/-- Normalized vertical Newton polynomial `\phi_{ij}^y` obtained by scaling
`rawVertNewtonPoly idx i j` to take value `1` at `idx.pt i j`. -/
noncomputable def vertNewtonPoly {Ξ : Finset (Fin 2 → F)} (idx : VertPointIndexing Ξ)
    (i : Fin (abscissae Ξ).card) (j : Fin (vertSlice Ξ (idx.x i)).card) :
    MvPolynomial (Fin 2) F :=
  MvPolynomial.C ((MvPolynomial.eval (idx.pt i j) (rawVertNewtonPoly idx i j))⁻¹) *
    rawVertNewtonPoly idx i j

theorem vertNewtonPoly_def {Ξ : Finset (Fin 2 → F)} (idx : VertPointIndexing Ξ)
    (i : Fin (abscissae Ξ).card) (j : Fin (vertSlice Ξ (idx.x i)).card) :
    vertNewtonPoly idx i j =
      MvPolynomial.C ((MvPolynomial.eval (idx.pt i j) (rawVertNewtonPoly idx i j))⁻¹) *
        rawVertNewtonPoly idx i j := rfl

theorem eval_rawHorizNewtonPoly_self {Ξ : Finset (Fin 2 → F)} (idx : HorizPointIndexing Ξ)
    (j : Fin (ordinates Ξ).card) (i : Fin (horizSlice Ξ (idx.y j)).card) :
    MvPolynomial.eval (idx.pt j i) (rawHorizNewtonPoly idx j i) ≠ 0 := by
  simp only [rawHorizNewtonPoly, map_mul, map_prod, map_sub, MvPolynomial.eval_X,
    MvPolynomial.eval_C, HorizPointIndexing.pt_def, mkPt_zero, mkPt_one]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun t _ ↦ ?_)
    (Finset.prod_ne_zero_iff.mpr fun s _ ↦ ?_)
  · refine sub_ne_zero.mpr fun heq ↦ ?_
    have hfin := idx.y.injective heq
    have hval := congrArg Fin.val hfin
    dsimp only at hval
    omega
  · refine sub_ne_zero.mpr fun heq ↦ ?_
    have hfin := (idx.x j).injective heq
    have hval := congrArg Fin.val hfin
    dsimp only at hval
    omega

theorem eval_horizNewtonPoly_self {Ξ : Finset (Fin 2 → F)} (idx : HorizPointIndexing Ξ)
    (j : Fin (ordinates Ξ).card) (i : Fin (horizSlice Ξ (idx.y j)).card) :
    MvPolynomial.eval (idx.pt j i) (horizNewtonPoly idx j i) = 1 := by
  rw [horizNewtonPoly, map_mul, MvPolynomial.eval_C,
    inv_mul_cancel₀ (eval_rawHorizNewtonPoly_self idx j i)]

theorem eval_horizNewtonPoly_of_invLex_lt {Ξ : Finset (Fin 2 → F)} (idx : HorizPointIndexing Ξ)
    {j n : Fin (ordinates Ξ).card} {i : Fin (horizSlice Ξ (idx.y j)).card}
    {m : Fin (horizSlice Ξ (idx.y n)).card}
    (hlt : n.1 < j.1 ∨ (n = j ∧ m.1 < i.1)) :
    MvPolynomial.eval (idx.pt n m) (horizNewtonPoly idx j i) = 0 := by
  rw [horizNewtonPoly, map_mul, mul_eq_zero]
  right
  rw [rawHorizNewtonPoly, map_mul, mul_eq_zero]
  rcases hlt with hnj | ⟨rfl, hmi⟩
  · left
    rw [map_prod, Finset.prod_eq_zero_iff]
    refine ⟨⟨n.1, hnj⟩, Finset.mem_univ _, ?_⟩
    simp [HorizPointIndexing.pt_def]
  · right
    rw [map_prod, Finset.prod_eq_zero_iff]
    refine ⟨⟨m.1, hmi⟩, Finset.mem_univ _, ?_⟩
    simp [HorizPointIndexing.pt_def]

/-- Kronecker-delta evaluation of `horizNewtonPoly` on point indices `(n, m)` less than or equal
to `(j, i)` in `invLex` order. -/
theorem eval_horizNewtonPoly_of_invLex_le {Ξ : Finset (Fin 2 → F)} (idx : HorizPointIndexing Ξ)
    {j n : Fin (ordinates Ξ).card} {i : Fin (horizSlice Ξ (idx.y j)).card}
    {m : Fin (horizSlice Ξ (idx.y n)).card}
    (hle : n.1 < j.1 ∨ (n = j ∧ m.1 ≤ i.1)) :
    MvPolynomial.eval (idx.pt n m) (horizNewtonPoly idx j i) =
      if (⟨j, i⟩ : Σ k : Fin (ordinates Ξ).card, Fin (horizSlice Ξ (idx.y k)).card) = ⟨n, m⟩ then
        1
      else 0 := by
  split_ifs with h
  · rcases h
    exact eval_horizNewtonPoly_self idx j i
  · rcases hle with hnj | ⟨rfl, hmi⟩
    · exact eval_horizNewtonPoly_of_invLex_lt idx (Or.inl hnj)
    · refine eval_horizNewtonPoly_of_invLex_lt idx (Or.inr ⟨rfl, lt_of_le_of_ne hmi fun hm ↦ ?_⟩)
      exact h (congrArg _ (Fin.ext hm.symm))

theorem rawHorizNewtonPoly_monic_and_degree (mo : MonomialOrder (Fin 2))
    {Ξ : Finset (Fin 2 → F)} (idx : HorizPointIndexing Ξ)
    (j : Fin (ordinates Ξ).card) (i : Fin (horizSlice Ξ (idx.y j)).card) :
    mo.degree (rawHorizNewtonPoly idx j i) = bivariateExp i.1 j.1 ∧
      mo.Monic (rawHorizNewtonPoly idx j i) := by
  have hlin (r : Fin 2) (c : F) :
      mo.degree (MvPolynomial.X r - MvPolynomial.C c) = Finsupp.single r 1 ∧
        mo.Monic (MvPolynomial.X r - MvPolynomial.C c) := by
    simpa [sliceVanishingPoly] using sliceVanishingPoly_monic_and_degree mo r {c}
  have hprod : ∀ {n : ℕ} (r : Fin 2) (f : Fin n → F),
      mo.degree (∏ t : Fin n, (MvPolynomial.X r - MvPolynomial.C (f t))) = Finsupp.single r n ∧
        mo.Monic (∏ t : Fin n, (MvPolynomial.X r - MvPolynomial.C (f t))) := by
    intro n r f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.prod_univ_succ]
      have h1 := hlin r (f 0)
      have h2 := ih (fun t ↦ f t.succ)
      have hmul := h1.2.mul h2.2
      have hdeg := mo.degree_mul h1.2.ne_zero h2.2.ne_zero
      refine ⟨?_, hmul⟩
      rw [hdeg, h1.1, h2.1, ← Finsupp.single_add, add_comm 1 n]
  have hy := hprod 1 (fun t : Fin j.1 ↦ idx.y ⟨t.1, lt_trans t.2 j.2⟩)
  have hx := hprod 0 (fun s : Fin i.1 ↦ idx.x j ⟨s.1, lt_trans s.2 i.2⟩)
  have hmul := hy.2.mul hx.2
  have hdeg := mo.degree_mul hy.2.ne_zero hx.2.ne_zero
  refine ⟨?_, hmul⟩
  rw [rawHorizNewtonPoly, hdeg, hy.1, hx.1]
  ext k; fin_cases k <;> simp [bivariateExp_zero_apply, bivariateExp_one_apply]

theorem horizNewtonPoly_degree (mo : MonomialOrder (Fin 2))
    {Ξ : Finset (Fin 2 → F)} (idx : HorizPointIndexing Ξ)
    (j : Fin (ordinates Ξ).card) (i : Fin (horizSlice Ξ (idx.y j)).card) :
    mo.degree (horizNewtonPoly idx j i) = bivariateExp i.1 j.1 := by
  have hnz : (MvPolynomial.eval (idx.pt j i) (rawHorizNewtonPoly idx j i))⁻¹ ≠ 0 :=
    inv_ne_zero (eval_rawHorizNewtonPoly_self idx j i)
  have hr := rawHorizNewtonPoly_monic_and_degree mo idx j i
  have hCdeg : mo.degree (MvPolynomial.C (MvPolynomial.eval (idx.pt j i)
      (rawHorizNewtonPoly idx j i))⁻¹) = 0 := mo.degree_C _
  rw [horizNewtonPoly, mo.degree_mul (MvPolynomial.C_ne_zero.mpr hnz) hr.2.ne_zero,
    hCdeg, zero_add, hr.1]

theorem horizNewtonPoly_ne_zero {Ξ : Finset (Fin 2 → F)} (idx : HorizPointIndexing Ξ)
    (j : Fin (ordinates Ξ).card) (i : Fin (horizSlice Ξ (idx.y j)).card) :
    horizNewtonPoly idx j i ≠ 0 := by
  intro h0
  have h1 := eval_horizNewtonPoly_self idx j i
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

theorem eval_rawVertNewtonPoly_self {Ξ : Finset (Fin 2 → F)} (idx : VertPointIndexing Ξ)
    (i : Fin (abscissae Ξ).card) (j : Fin (vertSlice Ξ (idx.x i)).card) :
    MvPolynomial.eval (idx.pt i j) (rawVertNewtonPoly idx i j) ≠ 0 := by
  simp only [rawVertNewtonPoly, map_mul, map_prod, map_sub, MvPolynomial.eval_X,
    MvPolynomial.eval_C, VertPointIndexing.pt_def, mkPt_zero, mkPt_one]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun s _ ↦ ?_)
    (Finset.prod_ne_zero_iff.mpr fun t _ ↦ ?_)
  · refine sub_ne_zero.mpr fun heq ↦ ?_
    have hfin := idx.x.injective heq
    have hval := congrArg Fin.val hfin
    dsimp only at hval
    omega
  · refine sub_ne_zero.mpr fun heq ↦ ?_
    have hfin := (idx.y i).injective heq
    have hval := congrArg Fin.val hfin
    dsimp only at hval
    omega

theorem eval_vertNewtonPoly_self {Ξ : Finset (Fin 2 → F)} (idx : VertPointIndexing Ξ)
    (i : Fin (abscissae Ξ).card) (j : Fin (vertSlice Ξ (idx.x i)).card) :
    MvPolynomial.eval (idx.pt i j) (vertNewtonPoly idx i j) = 1 := by
  rw [vertNewtonPoly, map_mul, MvPolynomial.eval_C,
    inv_mul_cancel₀ (eval_rawVertNewtonPoly_self idx i j)]

theorem eval_vertNewtonPoly_of_lex_lt {Ξ : Finset (Fin 2 → F)} (idx : VertPointIndexing Ξ)
    {i m : Fin (abscissae Ξ).card} {j : Fin (vertSlice Ξ (idx.x i)).card}
    {n : Fin (vertSlice Ξ (idx.x m)).card}
    (hlt : m.1 < i.1 ∨ (m = i ∧ n.1 < j.1)) :
    MvPolynomial.eval (idx.pt m n) (vertNewtonPoly idx i j) = 0 := by
  rw [vertNewtonPoly, map_mul, mul_eq_zero]
  right
  rw [rawVertNewtonPoly, map_mul, mul_eq_zero]
  rcases hlt with hmi | ⟨rfl, hnj⟩
  · left
    rw [map_prod, Finset.prod_eq_zero_iff]
    refine ⟨⟨m.1, hmi⟩, Finset.mem_univ _, ?_⟩
    simp [VertPointIndexing.pt_def]
  · right
    rw [map_prod, Finset.prod_eq_zero_iff]
    refine ⟨⟨n.1, hnj⟩, Finset.mem_univ _, ?_⟩
    simp [VertPointIndexing.pt_def]

/-- Kronecker-delta evaluation of `vertNewtonPoly` on point indices `(m, n)` less than or equal
to `(i, j)` in `lex` order. -/
theorem eval_vertNewtonPoly_of_lex_le {Ξ : Finset (Fin 2 → F)} (idx : VertPointIndexing Ξ)
    {i m : Fin (abscissae Ξ).card} {j : Fin (vertSlice Ξ (idx.x i)).card}
    {n : Fin (vertSlice Ξ (idx.x m)).card}
    (hle : m.1 < i.1 ∨ (m = i ∧ n.1 ≤ j.1)) :
    MvPolynomial.eval (idx.pt m n) (vertNewtonPoly idx i j) =
      if (⟨i, j⟩ : Σ k : Fin (abscissae Ξ).card, Fin (vertSlice Ξ (idx.x k)).card) = ⟨m, n⟩ then
        1
      else 0 := by
  split_ifs with h
  · rcases h
    exact eval_vertNewtonPoly_self idx i j
  · rcases hle with hmi | ⟨rfl, hnj⟩
    · exact eval_vertNewtonPoly_of_lex_lt idx (Or.inl hmi)
    · refine eval_vertNewtonPoly_of_lex_lt idx (Or.inr ⟨rfl, lt_of_le_of_ne hnj fun hn ↦ ?_⟩)
      exact h (congrArg _ (Fin.ext hn.symm))

theorem rawVertNewtonPoly_monic_and_degree (mo : MonomialOrder (Fin 2))
    {Ξ : Finset (Fin 2 → F)} (idx : VertPointIndexing Ξ)
    (i : Fin (abscissae Ξ).card) (j : Fin (vertSlice Ξ (idx.x i)).card) :
    mo.degree (rawVertNewtonPoly idx i j) = bivariateExp i.1 j.1 ∧
      mo.Monic (rawVertNewtonPoly idx i j) := by
  have hlin (r : Fin 2) (c : F) :
      mo.degree (MvPolynomial.X r - MvPolynomial.C c) = Finsupp.single r 1 ∧
        mo.Monic (MvPolynomial.X r - MvPolynomial.C c) := by
    simpa [sliceVanishingPoly] using sliceVanishingPoly_monic_and_degree mo r {c}
  have hprod : ∀ {n : ℕ} (r : Fin 2) (f : Fin n → F),
      mo.degree (∏ t : Fin n, (MvPolynomial.X r - MvPolynomial.C (f t))) = Finsupp.single r n ∧
        mo.Monic (∏ t : Fin n, (MvPolynomial.X r - MvPolynomial.C (f t))) := by
    intro n r f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.prod_univ_succ]
      have h1 := hlin r (f 0)
      have h2 := ih (fun t ↦ f t.succ)
      have hmul := h1.2.mul h2.2
      have hdeg := mo.degree_mul h1.2.ne_zero h2.2.ne_zero
      refine ⟨?_, hmul⟩
      rw [hdeg, h1.1, h2.1, ← Finsupp.single_add, add_comm 1 n]
  have hx := hprod 0 (fun s : Fin i.1 ↦ idx.x ⟨s.1, lt_trans s.2 i.2⟩)
  have hy := hprod 1 (fun t : Fin j.1 ↦ idx.y i ⟨t.1, lt_trans t.2 j.2⟩)
  have hmul := hx.2.mul hy.2
  have hdeg := mo.degree_mul hx.2.ne_zero hy.2.ne_zero
  refine ⟨?_, hmul⟩
  rw [rawVertNewtonPoly, hdeg, hx.1, hy.1]
  ext k; fin_cases k <;> simp [bivariateExp_zero_apply, bivariateExp_one_apply]

theorem vertNewtonPoly_degree (mo : MonomialOrder (Fin 2))
    {Ξ : Finset (Fin 2 → F)} (idx : VertPointIndexing Ξ)
    (i : Fin (abscissae Ξ).card) (j : Fin (vertSlice Ξ (idx.x i)).card) :
    mo.degree (vertNewtonPoly idx i j) = bivariateExp i.1 j.1 := by
  have hnz : (MvPolynomial.eval (idx.pt i j) (rawVertNewtonPoly idx i j))⁻¹ ≠ 0 :=
    inv_ne_zero (eval_rawVertNewtonPoly_self idx i j)
  have hr := rawVertNewtonPoly_monic_and_degree mo idx i j
  have hCdeg : mo.degree (MvPolynomial.C (MvPolynomial.eval (idx.pt i j)
      (rawVertNewtonPoly idx i j))⁻¹) = 0 := mo.degree_C _
  rw [vertNewtonPoly, mo.degree_mul (MvPolynomial.C_ne_zero.mpr hnz) hr.2.ne_zero,
    hCdeg, zero_add, hr.1]

theorem vertNewtonPoly_ne_zero {Ξ : Finset (Fin 2 → F)} (idx : VertPointIndexing Ξ)
    (i : Fin (abscissae Ξ).card) (j : Fin (vertSlice Ξ (idx.x i)).card) :
    vertNewtonPoly idx i j ≠ 0 := by
  intro h0
  have h1 := eval_vertNewtonPoly_self idx i j
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

end HorizontalVerticalNewtonBases

section TowerIdealAndDRIMB

open scoped MonomialOrder

variable {F : Type*} [Field F]

/-- Lower-set monomial exponent set `expLowerSet S = {bivariateExp p.1 p.2 | p ∈ S}`
associated to a finite lower set `S ⊂ ℕ × ℕ`. -/
noncomputable def expLowerSet (S : Finset (ℕ × ℕ)) : Finset (Fin 2 →₀ ℕ) :=
  S.image (fun p ↦ bivariateExp p.1 p.2)

@[simp, grind =]
theorem mem_expLowerSet {S : Finset (ℕ × ℕ)} {α : Fin 2 →₀ ℕ} :
    α ∈ expLowerSet S ↔ (α 0, α 1) ∈ S := by
  simp only [expLowerSet, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    simpa [bivariateExp_zero_apply, bivariateExp_one_apply] using hab
  · intro h
    exact ⟨α 0, α 1, h, bivariateExp_apply_zero_one α⟩

theorem card_expLowerSet (S : Finset (ℕ × ℕ)) : (expLowerSet S).card = S.card := by
  refine Finset.card_image_of_injective S ?_
  intro a b hab
  have h0 := congrFun (congrArg DFunLike.coe hab) 0
  have h1 := congrFun (congrArg DFunLike.coe hab) 1
  simp only [bivariateExp_zero_apply, bivariateExp_one_apply] at h0 h1
  exact Prod.ext h0 h1

/-- An arbitrary finite point set `Ξ ⊂ F^2` has no nonzero polynomial in `I(Ξ)` whose leading
exponent lies in `expLowerSet (lowerSetX Ξ)` whenever `mo` satisfies the step-reduction bound
`hstep` and `hmo2`. -/
private theorem degree_notMem_expLowerSet_of_step
    {Ξ : Finset (Fin 2 → F)}
    {mo : MonomialOrder (Fin 2)}
    (hstep : ∀ (c : HorizLineCover Ξ) (j : ℕ) (hj : j < (ordinates Ξ).card)
      (t : ℕ) (ht : t ≤ j) (i a b : ℕ),
      i ≤ c.m ⟨j, hj⟩ → bivariateExp a b ≼[mo] bivariateExp i (j - t) →
        a ≤ c.m ⟨t, by omega⟩)
    (hmo2 : ∀ a b i : ℕ, bivariateExp a b ≼[mo] bivariateExp i 0 → a ≤ i ∧ (a = i → b = 0))
    {f : MvPolynomial (Fin 2) F} (hfI : f ∈ MvPolynomial.vanishingIdeal F (Ξ : Set (Fin 2 → F)))
    (hf0 : f ≠ 0) :
    mo.degree f ∉ expLowerSet (lowerSetX Ξ) := by
  classical
  intro hdeg
  rw [mem_expLowerSet] at hdeg
  obtain ⟨c⟩ := instNonemptyHorizLineCover Ξ
  rw [c.lowerSetX_eq_lowerSetLx, mem_lowerSetLx] at hdeg
  obtain ⟨hj_lt', hi_le⟩ := hdeg
  set i : ℕ := (mo.degree f) 0
  set j : ℕ := (mo.degree f) 1
  have hj_lt : j < (ordinates Ξ).card := by
    simpa [List.length_ofFn] using hj_lt'
  have hi_le' : i ≤ c.m ⟨j, hj_lt⟩ := by
    simpa using hi_le
  have hsupp_bound : ∀ (t : ℕ) (ht : t ≤ j) (q : MvPolynomial (Fin 2) F),
      q ≠ 0 → mo.degree q = bivariateExp i (j - t) →
      ∀ (a b : ℕ), bivariateExp a b ∈ q.support →
      a ≤ c.m ⟨t, by omega⟩ ∧ (t = j → a ≤ i ∧ (a = i → b = 0)) := by
    intro t ht q _ hqdeg a b hab
    have hle := mo.degree_le_iff.mp le_rfl (bivariateExp a b) hab
    rw [hqdeg] at hle
    refine ⟨hstep c j hj_lt t ht i a b hi_le' hle, fun htj ↦ ?_⟩
    subst htj
    simp only [Nat.sub_self] at hle
    exact hmo2 a b i hle
  have evalY_eq_sum : ∀ (y₀ : F) (q : MvPolynomial (Fin 2) F),
      MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C y₀] q =
        ∑ α ∈ q.support, Polynomial.C (q.coeff α * y₀ ^ α 1) * Polynomial.X ^ α 0 := by
    intro y₀ q
    conv_lhs => rw [q.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_two]
    simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hdiv : ∀ (t : ℕ) (ht : t ≤ j), ∃ q : MvPolynomial (Fin 2) F,
      f = (∏ k : Fin t, (MvPolynomial.X 1 - MvPolynomial.C (c.y ⟨k.1, by omega⟩))) * q ∧
      q ≠ 0 ∧ mo.degree q = bivariateExp i (j - t) ∧
      ∀ p ∈ Ξ, (∀ k : Fin t, p 1 ≠ c.y ⟨k.1, by omega⟩) → MvPolynomial.eval p q = 0 := by
    intro t
    induction t with
    | zero =>
      intro ht
      refine ⟨f, by simp, hf0, ?_, fun p hp _ ↦ ?_⟩
      · change mo.degree f = bivariateExp ((mo.degree f) 0) ((mo.degree f) 1 - 0)
        simp [bivariateExp_apply_zero_one]
      · exact MvPolynomial.mem_vanishingIdeal_iff.mp hfI p hp
    | succ t ih =>
      intro ht
      obtain ⟨q, hfq, hq0, hqdeg, hqeval⟩ := ih (Nat.le_of_succ_le ht)
      set y₀ : F := c.y ⟨t, by omega⟩
      let evalY : MvPolynomial (Fin 2) F →+* Polynomial F :=
        MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C y₀]
      have hevalY_eval (x : F) :
          (evalY q).eval x = MvPolynomial.eval (mkPt x y₀) q := by
        have hcomp : (Polynomial.evalRingHom x).comp evalY =
            MvPolynomial.eval (mkPt x y₀) := by
          apply MvPolynomial.ringHom_ext
          · intro r; simp [evalY]
          · intro r; fin_cases r <;> simp [evalY, mkPt_zero, mkPt_one]
        exact RingHom.congr_fun hcomp q
      have hP_deg : (evalY q).natDegree ≤ c.m ⟨t, by omega⟩ := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
        rw [evalY_eq_sum y₀ q, ← Polynomial.lcoeff_apply, map_sum]
        refine Finset.sum_eq_zero fun α hα ↦ ?_
        have hbound := hsupp_bound t (Nat.le_of_succ_le ht) q hq0 hqdeg (α 0) (α 1)
          (by simpa [bivariateExp_apply_zero_one] using hα)
        have hne : α 0 ≠ d := by omega
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        split_ifs with h
        · exact absurd h.symm hne
        · rfl
      have hP_roots : ∀ x ∈ c.H ⟨t, by omega⟩, (evalY q).eval x = 0 := by
        intro x hx
        rw [hevalY_eval]
        refine hqeval (mkPt x y₀) (mem_horizSlice.mp ?_) fun k ↦ ?_
        · rwa [← HorizLineCover.H_def]
        · rw [mkPt_one]
          intro heq
          have hfin := c.y.injective heq
          have hval := congrArg Fin.val hfin
          dsimp only at hval
          omega
      have hP_zero : evalY q = 0 := by
        by_contra hP0
        have hcard_roots : (c.H ⟨t, by omega⟩).card ≤ (evalY q).roots.card := by
          have hle1 : (c.H ⟨t, by omega⟩).card ≤ (evalY q).roots.toFinset.card :=
            Finset.card_le_card fun x hx ↦
              Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr (hP_roots x hx))
          exact hle1.trans (Multiset.toFinset_card_le _)
        have hle_deg := hcard_roots.trans (Polynomial.card_roots' (evalY q))
        have hm := c.m_add_one ⟨t, by omega⟩
        omega
      have hdiv_lin : (MvPolynomial.X 1 - MvPolynomial.C y₀) ∣ q := by
        let toP : MvPolynomial (Fin 2) F →+* Polynomial (Polynomial F) :=
          MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
            ![Polynomial.C Polynomial.X, Polynomial.X]
        let fromP : Polynomial (Polynomial F) →+* MvPolynomial (Fin 2) F :=
          Polynomial.eval₂RingHom
            (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)
        have hleft : fromP.comp toP = RingHom.id _ := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [toP, fromP]
          · intro r; fin_cases r <;> simp [toP, fromP]
        have heval_toP : (Polynomial.evalRingHom (Polynomial.C y₀)).comp toP = evalY := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [toP, evalY]
          · intro r; fin_cases r <;> simp [toP, evalY]
        have hroot : (toP q).IsRoot (Polynomial.C y₀) := by
          change (Polynomial.evalRingHom (Polynomial.C y₀)) (toP q) = 0
          rw [← RingHom.comp_apply, heval_toP, hP_zero]
        obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
        refine ⟨fromP q', ?_⟩
        calc
          q = (fromP.comp toP) q := (RingHom.congr_fun hleft q).symm
          _ = fromP (toP q) := rfl
          _ = fromP ((Polynomial.X - Polynomial.C (Polynomial.C y₀)) * q') := by rw [hq']
          _ = (MvPolynomial.X 1 - MvPolynomial.C y₀) * fromP q' := by
            simp [fromP]
      obtain ⟨q', hq'⟩ := hdiv_lin
      have hq'0 : q' ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hq'
        exact hq0 hq'
      have hlin_deg : mo.degree (MvPolynomial.X 1 - MvPolynomial.C y₀) = bivariateExp 0 1 := by
        have h := (sliceVanishingPoly_monic_and_degree mo 1 {y₀}).1
        simpa [sliceVanishingPoly, bivariateExp_def] using h
      have hdeg_mul := mo.degree_mul
        (sliceVanishingPoly_monic_and_degree mo 1 {y₀}).2.ne_zero hq'0
      have hdeg_eq : mo.degree q = bivariateExp 0 1 + mo.degree q' := by
        simpa [sliceVanishingPoly, hq', hlin_deg] using hdeg_mul
      have hq'deg : mo.degree q' = bivariateExp i (j - (t + 1)) := by
        rw [hqdeg] at hdeg_eq
        ext r; fin_cases r
        · have h0 := congrFun (congrArg DFunLike.coe hdeg_eq) 0
          simp only [Finsupp.coe_add, Pi.add_apply, bivariateExp_zero_apply, zero_add] at h0
          simp [bivariateExp_zero_apply, h0]
        · have h1 := congrFun (congrArg DFunLike.coe hdeg_eq) 1
          simp only [Finsupp.coe_add, Pi.add_apply, bivariateExp_one_apply] at h1
          have hb1 : (bivariateExp i (j - t)) 1 = j - t := bivariateExp_one_apply i (j - t)
          have h1' : (mo.degree q') 1 = j - (t + 1) := by omega
          simp [bivariateExp_one_apply, h1']
      refine ⟨q', ?_, hq'0, hq'deg, fun p hpΞ hpne ↦ ?_⟩
      · calc
          f = (∏ k : Fin t, (MvPolynomial.X 1 - MvPolynomial.C (c.y ⟨k.1, by omega⟩))) * q := hfq
          _ = (∏ k : Fin t, (MvPolynomial.X 1 - MvPolynomial.C (c.y ⟨k.1, by omega⟩))) *
              ((MvPolynomial.X 1 - MvPolynomial.C y₀) * q') := by rw [hq']
          _ = (∏ k : Fin (t + 1),
              (MvPolynomial.X 1 - MvPolynomial.C (c.y ⟨k.1, by omega⟩))) * q' := by
            rw [Fin.prod_univ_castSucc, mul_assoc]
            rfl
      · have hp_eq := hqeval p hpΞ fun k ↦ hpne k.castSucc
        rw [hq', map_mul, mul_eq_zero] at hp_eq
        rcases hp_eq with hlin | hq'p
        · have hny : p 1 = y₀ := by
            simpa [sub_eq_zero] using hlin
          exact absurd hny (hpne ⟨t, Nat.lt_succ_self t⟩)
        · exact hq'p
  obtain ⟨q, _, hq0, hqdeg, hqeval⟩ := hdiv j le_rfl
  set yj : F := c.y ⟨j, hj_lt⟩
  let evalY : MvPolynomial (Fin 2) F →+* Polynomial F :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C yj]
  have hevalY_eval (x : F) : (evalY q).eval x = MvPolynomial.eval (mkPt x yj) q := by
    have hcomp : (Polynomial.evalRingHom x).comp evalY = MvPolynomial.eval (mkPt x yj) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [evalY]
      · intro r; fin_cases r <;> simp [evalY, mkPt_zero, mkPt_one]
    exact RingHom.congr_fun hcomp q
  have hcoeff_i : (evalY q).coeff i = q.coeff (bivariateExp i 0) := by
    rw [evalY_eq_sum yj q, ← Polynomial.lcoeff_apply, map_sum]
    have hmem_deg : bivariateExp i 0 ∈ q.support := by
      have hqdeg' : mo.degree q = bivariateExp i 0 := by simpa using hqdeg
      rw [← hqdeg']
      exact mo.degree_mem_support hq0
    rw [Finset.sum_eq_single (bivariateExp i 0)]
    · simp [Polynomial.lcoeff_apply, bivariateExp_zero_apply, bivariateExp_one_apply]
    · intro α hα hne
      have hbound := hsupp_bound j le_rfl q hq0 hqdeg (α 0) (α 1)
        (by simpa [bivariateExp_apply_zero_one] using hα)
      have ha_ne : α 0 ≠ i := by
        intro hae
        apply hne
        have hb0 := (hbound.2 rfl).2 hae
        rw [← bivariateExp_apply_zero_one α, hae, hb0]
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · exact absurd h.symm ha_ne
      · rfl
    · intro hnot
      exact absurd hmem_deg hnot
  have hP0 : evalY q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hcoeff_i
    have hqdeg' : mo.degree q = bivariateExp i 0 := by simpa using hqdeg
    have hmem := mo.degree_mem_support hq0
    rw [hqdeg', MvPolynomial.mem_support_iff] at hmem
    exact hmem hcoeff_i.symm
  have hP_deg : (evalY q).natDegree ≤ i := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
    rw [evalY_eq_sum yj q, ← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hbound := hsupp_bound j le_rfl q hq0 hqdeg (α 0) (α 1)
      (by simpa [bivariateExp_apply_zero_one] using hα)
    have ha_ne : α 0 ≠ d := by
      have := (hbound.2 rfl).1
      omega
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · exact absurd h.symm ha_ne
    · rfl
  have hP_roots : ∀ x ∈ c.H ⟨j, hj_lt⟩, (evalY q).eval x = 0 := by
    intro x hx
    rw [hevalY_eval]
    refine hqeval (mkPt x yj) (mem_horizSlice.mp ?_) fun k ↦ ?_
    · rwa [← HorizLineCover.H_def]
    · rw [mkPt_one]
      intro heq
      have hfin := c.y.injective heq
      have hval := congrArg Fin.val hfin
      dsimp only at hval
      omega
  have hcard_roots : (c.H ⟨j, hj_lt⟩).card ≤ (evalY q).roots.card := by
    have hle1 : (c.H ⟨j, hj_lt⟩).card ≤ (evalY q).roots.toFinset.card :=
      Finset.card_le_card fun x hx ↦
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr (hP_roots x hx))
    exact hle1.trans (Multiset.toFinset_card_le _)
  have hle_deg := hcard_roots.trans (Polynomial.card_roots' (evalY q))
  have hm := c.m_add_one ⟨j, hj_lt⟩
  omega

/-- Variable-swapped monomial order on `Fin 2 →₀ ℕ` obtained by precomposing `mo` with
`Equiv.swap 0 1`. -/
private noncomputable def swapOrder (mo : MonomialOrder (Fin 2)) : MonomialOrder (Fin 2) where
  syn := mo.syn
  addCommMonoidSyn := mo.addCommMonoidSyn
  linearOrderSyn := mo.linearOrderSyn
  isOrderedAddMonoid_syn := mo.isOrderedAddMonoid_syn
  toSyn := (Finsupp.domCongr (Equiv.swap (0 : Fin 2) 1)).trans mo.toSyn
  toSyn_monotone _ _ hab := mo.toSyn_monotone (fun k ↦ hab (Equiv.swap (0 : Fin 2) 1 k))
  wellFoundedLT_syn := mo.wellFoundedLT_syn

private theorem bivariateExp_le_swapOrder_iff {mo : MonomialOrder (Fin 2)} (a b c d : ℕ) :
    bivariateExp a b ≼[swapOrder mo] bivariateExp c d ↔
      bivariateExp b a ≼[mo] bivariateExp d c := by
  have heq (x y : ℕ) :
      Finsupp.domCongr (Equiv.swap (0 : Fin 2) 1) (bivariateExp x y) = bivariateExp y x := by
    ext r; fin_cases r <;> simp [Finsupp.domCongr_apply, bivariateExp_zero_apply,
      bivariateExp_one_apply]
  change mo.toSyn (Finsupp.domCongr (Equiv.swap (0 : Fin 2) 1) (bivariateExp a b)) ≤
    mo.toSyn (Finsupp.domCongr (Equiv.swap (0 : Fin 2) 1) (bivariateExp c d)) ↔ _
  rw [heq a b, heq c d]

/-- Swap symmetry on `F[X, Y]` exchanging `X 0` and `X 1`. -/
private noncomputable def swapPolyEquiv :
    MvPolynomial (Fin 2) F ≃ₐ[F] MvPolynomial (Fin 2) F :=
  MvPolynomial.renameEquiv F (Equiv.swap (0 : Fin 2) 1)

private theorem aeval_swapPolyEquiv (p : Fin 2 → F)
    (f : MvPolynomial (Fin 2) F) :
    MvPolynomial.aeval p (swapPolyEquiv (F := F) f) = MvPolynomial.aeval (swapPt p) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [swapPolyEquiv]
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f i _ =>
    simp only [map_mul, swapPolyEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp

private theorem mem_vanishingIdeal_swapPolyEquiv_iff
    {Ξ : Finset (Fin 2 → F)} {f : MvPolynomial (Fin 2) F} :
    swapPolyEquiv (F := F) f ∈ MvPolynomial.vanishingIdeal F (Ξ : Set (Fin 2 → F)) ↔
      f ∈ MvPolynomial.vanishingIdeal F (swapFinset Ξ : Set (Fin 2 → F)) := by
  simp only [MvPolynomial.mem_vanishingIdeal_iff, SetLike.mem_coe]
  constructor
  · intro h q hq
    have hq' := h (swapPt q) (mem_swapFinset.mp hq)
    rwa [aeval_swapPolyEquiv, swapPt_swapPt] at hq'
  · intro h p hp
    rw [aeval_swapPolyEquiv]
    exact h (swapPt p) (mem_swapFinset.mpr (by simpa using hp))

private theorem coeff_swapPolyEquiv (f : MvPolynomial (Fin 2) F)
    (a b : ℕ) :
    (swapPolyEquiv (F := F) f).coeff (bivariateExp a b) = f.coeff (bivariateExp b a) := by
  have hswap_inj : Function.Injective (Equiv.swap (0 : Fin 2) 1) :=
    (Equiv.swap (0 : Fin 2) 1).injective
  have heq : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) (bivariateExp b a) =
      bivariateExp a b := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain]
    ext r; fin_cases r <;> simp [Finsupp.equivMapDomain_apply, bivariateExp_zero_apply,
      bivariateExp_one_apply]
  rw [← heq]
  simp only [swapPolyEquiv, MvPolynomial.renameEquiv_apply,
    MvPolynomial.coeff_rename_mapDomain _ hswap_inj]

private theorem mem_support_swapPolyEquiv (f : MvPolynomial (Fin 2) F)
    {a b : ℕ} :
    bivariateExp a b ∈ (swapPolyEquiv (F := F) f).support ↔ bivariateExp b a ∈ f.support := by
  simp only [MvPolynomial.mem_support_iff, coeff_swapPolyEquiv]

private theorem degree_swapPolyEquiv_swapOrder
    (mo : MonomialOrder (Fin 2)) (f : MvPolynomial (Fin 2) F) :
    mo.degree (swapPolyEquiv (F := F) f) =
      bivariateExp (((swapOrder mo).degree f) 1) (((swapOrder mo).degree f) 0) := by
  by_cases hf0 : f = 0
  · subst hf0; simp [bivariateExp_zero_zero]
  · refine mo.toSyn.injective (le_antisymm ?_ ?_)
    · refine mo.degree_le_iff.mpr fun α hα ↦ ?_
      rw [← bivariateExp_apply_zero_one α, mem_support_swapPolyEquiv] at hα
      have hle := (swapOrder mo).le_degree hα
      rw [← bivariateExp_apply_zero_one ((swapOrder mo).degree f)] at hle
      change bivariateExp (α 1) (α 0) ≼[swapOrder mo]
        bivariateExp (((swapOrder mo).degree f) 0) (((swapOrder mo).degree f) 1) at hle
      rw [bivariateExp_le_swapOrder_iff] at hle
      simpa [bivariateExp_apply_zero_one] using hle
    · refine mo.le_degree ?_
      rw [mem_support_swapPolyEquiv, bivariateExp_apply_zero_one]
      exact (swapOrder mo).degree_mem_support hf0

private theorem groebnerEscalierExp_swapFinset {Ξ : Finset (Fin 2 → F)}
    (mo : MonomialOrder (Fin 2)) :
    groebnerEscalierExp mo Ξ =
      (fun α ↦ bivariateExp (α 1) (α 0)) '' groebnerEscalierExp (swapOrder mo) (swapFinset Ξ) := by
  have hiff (a b : ℕ) : bivariateExp a b ∈ groebnerEscalierExp mo Ξ ↔
      bivariateExp b a ∈ groebnerEscalierExp (swapOrder mo) (swapFinset Ξ) := by
    simp only [mem_groebnerEscalierExp_iff]
    constructor
    · intro h f hfI hf0 hle
      have hfI' : swapPolyEquiv (F := F) f ∈ MvPolynomial.vanishingIdeal F (Ξ : Set (Fin 2 → F)) :=
        mem_vanishingIdeal_swapPolyEquiv_iff.mpr hfI
      have hf0' : swapPolyEquiv (F := F) f ≠ 0 := fun h0 ↦
        hf0 ((swapPolyEquiv (F := F)).injective (by simpa using h0))
      apply h (swapPolyEquiv (F := F) f) hfI' hf0'
      rw [degree_swapPolyEquiv_swapOrder]
      intro r; fin_cases r
      · simpa [bivariateExp_zero_apply] using hle 1
      · simpa [bivariateExp_one_apply] using hle 0
    · intro h g hgI hg0 hle
      let f := (swapPolyEquiv (F := F)).symm g
      have hgf : swapPolyEquiv (F := F) f = g := (swapPolyEquiv (F := F)).apply_symm_apply g
      have hfI : f ∈ MvPolynomial.vanishingIdeal F (swapFinset Ξ : Set (Fin 2 → F)) :=
        mem_vanishingIdeal_swapPolyEquiv_iff.mp (hgf.symm ▸ hgI)
      have hf0 : f ≠ 0 := fun h0 ↦ hg0 (by rw [← hgf, h0, map_zero])
      apply h f hfI hf0
      rw [← hgf, degree_swapPolyEquiv_swapOrder] at hle
      intro r; fin_cases r
      · simpa [bivariateExp_one_apply] using hle 1
      · simpa [bivariateExp_zero_apply] using hle 0
  ext α
  rw [← bivariateExp_apply_zero_one α, hiff (α 0) (α 1)]
  constructor
  · intro h
    refine ⟨bivariateExp (α 1) (α 0), h, ?_⟩
    simp [bivariateExp_zero_apply, bivariateExp_one_apply, bivariateExp_apply_zero_one]
  · rintro ⟨β, hβ, hbeq⟩
    have h0 := congrFun (congrArg DFunLike.coe hbeq) 0
    have h1 := congrFun (congrArg DFunLike.coe hbeq) 1
    simp only [bivariateExp_zero_apply, bivariateExp_one_apply] at h0 h1
    have hfin : bivariateExp (α 1) (α 0) = β := by
      ext r; fin_cases r <;> simp [bivariateExp_zero_apply, bivariateExp_one_apply, h0, h1]
    rwa [hfin]

private theorem lex_hmo1 (a b i k : ℕ)
    (h : bivariateExp a b ≼[MonomialOrder.lex] bivariateExp i k) : a ≤ i + k := by
  rw [bivariateExp_le_lex_iff] at h
  rcases h with hlt | ⟨rfl, _⟩ <;> omega

private theorem lex_hmo2 (a b i : ℕ)
    (h : bivariateExp a b ≼[MonomialOrder.lex] bivariateExp i 0) : a ≤ i ∧ (a = i → b = 0) := by
  rw [bivariateExp_le_lex_iff] at h
  rcases h with hlt | ⟨rfl, hb⟩
  · exact ⟨by omega, fun heq ↦ by omega⟩
  · exact ⟨le_rfl, fun _ ↦ by omega⟩

private theorem degLex_hmo1 (a b i k : ℕ)
    (h : bivariateExp a b ≼[MonomialOrder.degLex] bivariateExp i k) : a ≤ i + k := by
  rw [bivariateExp_le_degLex_iff] at h
  rcases h with hlt | ⟨heq, _⟩ <;> omega

private theorem degLex_hmo2 (a b i : ℕ)
    (h : bivariateExp a b ≼[MonomialOrder.degLex] bivariateExp i 0) : a ≤ i ∧ (a = i → b = 0) := by
  rw [bivariateExp_le_degLex_iff] at h
  rcases h with hlt | ⟨heq, ha⟩
  · exact ⟨by omega, fun h ↦ by omega⟩
  · exact ⟨ha, fun h ↦ by omega⟩

private theorem swap_invLex_hmo1 (a b i k : ℕ)
    (h : bivariateExp a b ≼[swapOrder invLex] bivariateExp i k) : a ≤ i + k := by
  rw [bivariateExp_le_swapOrder_iff, bivariateExp_le_invLex_iff] at h
  rcases h with hlt | ⟨rfl, _⟩ <;> omega

private theorem swap_invLex_hmo2 (a b i : ℕ)
    (h : bivariateExp a b ≼[swapOrder invLex] bivariateExp i 0) : a ≤ i ∧ (a = i → b = 0) := by
  rw [bivariateExp_le_swapOrder_iff, bivariateExp_le_invLex_iff] at h
  rcases h with hlt | ⟨rfl, hb⟩
  · exact ⟨by omega, fun h ↦ by omega⟩
  · exact ⟨le_rfl, fun _ ↦ by omega⟩

private theorem swap_degRevLex_hmo1 (a b i k : ℕ)
    (h : bivariateExp a b ≼[swapOrder TauCeti.MonomialOrder.degRevLex] bivariateExp i k) :
    a ≤ i + k := by
  rw [bivariateExp_le_swapOrder_iff, bivariateExp_le_degRevLex_iff] at h
  rcases h with hlt | ⟨heq, _⟩ <;> omega

private theorem swap_degRevLex_hmo2 (a b i : ℕ)
    (h : bivariateExp a b ≼[swapOrder TauCeti.MonomialOrder.degRevLex] bivariateExp i 0) :
    a ≤ i ∧ (a = i → b = 0) := by
  rw [bivariateExp_le_swapOrder_iff, bivariateExp_le_degRevLex_iff] at h
  rcases h with hlt | ⟨heq, hi⟩
  · exact ⟨by omega, fun h ↦ by omega⟩
  · exact ⟨by omega, fun h ↦ by omega⟩

private theorem groebnerEscalierExp_eq_expLowerSet_lowerSetX_of_step {Ξ : Finset (Fin 2 → F)}
    {mo : MonomialOrder (Fin 2)}
    (hstep : ∀ (c : HorizLineCover Ξ) (j : ℕ) (hj : j < (ordinates Ξ).card)
      (t : ℕ) (ht : t ≤ j) (i a b : ℕ),
      i ≤ c.m ⟨j, hj⟩ → bivariateExp a b ≼[mo] bivariateExp i (j - t) →
        a ≤ c.m ⟨t, by omega⟩)
    (hmo2 : ∀ a b i : ℕ, bivariateExp a b ≼[mo] bivariateExp i 0 → a ≤ i ∧ (a = i → b = 0)) :
    groebnerEscalierExp mo Ξ = (expLowerSet (lowerSetX Ξ) : Set (Fin 2 →₀ ℕ)) := by
  have hsub : (expLowerSet (lowerSetX Ξ) : Set (Fin 2 →₀ ℕ)) ⊆ groebnerEscalierExp mo Ξ := by
    intro α hα
    rw [mem_groebnerEscalierExp_iff]
    intro f hfI hf0 hle
    have hnot := degree_notMem_expLowerSet_of_step hstep hmo2 hfI hf0
    apply hnot
    rw [Finset.mem_coe, mem_expLowerSet] at hα
    rw [mem_expLowerSet]
    exact (isLowerFinset_lowerSetX Ξ).mem_of_le hα (hle 0) (hle 1)
  have hncard : (groebnerEscalierExp mo Ξ).ncard ≤
      ((expLowerSet (lowerSetX Ξ) : Set (Fin 2 →₀ ℕ))).ncard := by
    rw [ncard_groebnerEscalierExp, Set.ncard_coe_finset, card_expLowerSet, card_lowerSetX]
  exact (Set.eq_of_subset_of_ncard_le hsub hncard (finite_groebnerEscalierExp mo Ξ)).symm

omit [Field F] in
private theorem step_of_isGeneralizedXTowerSet {Ξ : Finset (Fin 2 → F)}
    (hΞ : IsGeneralizedXTowerSet Ξ) {mo : MonomialOrder (Fin 2)}
    (hmo1 : ∀ a b i k : ℕ, bivariateExp a b ≼[mo] bivariateExp i k → a ≤ i + k) :
    ∀ (c : HorizLineCover Ξ) (j : ℕ) (hj : j < (ordinates Ξ).card)
      (t : ℕ) (ht : t ≤ j) (i a b : ℕ),
      i ≤ c.m ⟨j, hj⟩ → bivariateExp a b ≼[mo] bivariateExp i (j - t) →
        a ≤ c.m ⟨t, by omega⟩ := by
  intro c j hj t ht i a b hi_le hab
  have hstrict : StrictAnti c.m := by
    intro u v huv
    have hsa := ((isGeneralizedXTowerSet_iff_strictAnti c).mp hΞ).2 huv
    have hu := c.m_add_one u
    have hv := c.m_add_one v
    change (c.H v).card < (c.H u).card at hsa
    omega
  have hind : ∀ (d : ℕ) (u v : Fin (ordinates Ξ).card),
      v.1 = u.1 + d → c.m v + d ≤ c.m u := by
    intro d
    induction d with
    | zero =>
      intro u v h0
      have heq : u = v := Fin.ext (by omega)
      subst heq; omega
    | succ d ih =>
      intro u v h1
      let u1 : Fin (ordinates Ξ).card := ⟨u.1 + 1, by omega⟩
      have hlt : u < u1 := Fin.lt_def.mpr (by simp [u1])
      have hg1 : c.m u1 + 1 ≤ c.m u := hstrict hlt
      have hg2 : c.m v + d ≤ c.m u1 := ih u1 v (by simp [u1]; omega)
      omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht
  have hmt := hind d ⟨t, by omega⟩ ⟨j, hj⟩ hd
  have ha1 := hmo1 a b i (j - t) hab
  omega

omit [Field F] in
private theorem step_lex (Ξ : Finset (Fin 2 → F)) :
    ∀ (c : HorizLineCover Ξ) (j : ℕ) (hj : j < (ordinates Ξ).card)
      (t : ℕ) (ht : t ≤ j) (i a b : ℕ),
      i ≤ c.m ⟨j, hj⟩ → bivariateExp a b ≼[MonomialOrder.lex] bivariateExp i (j - t) →
        a ≤ c.m ⟨t, by omega⟩ := by
  intro c j hj t ht i a b hi_le hab
  rw [bivariateExp_le_lex_iff] at hab
  have ha_le_i : a ≤ i := by rcases hab with hlt | ⟨rfl, _⟩ <;> omega
  have hanti : c.m ⟨j, hj⟩ ≤ c.m ⟨t, by omega⟩ :=
    c.antitone_m (Fin.le_iff_val_le_val.mpr ht)
  omega

omit [Field F] in
private theorem step_swap_invLex (Ξ : Finset (Fin 2 → F)) :
    ∀ (c : HorizLineCover Ξ) (j : ℕ) (hj : j < (ordinates Ξ).card)
      (t : ℕ) (ht : t ≤ j) (i a b : ℕ),
      i ≤ c.m ⟨j, hj⟩ → bivariateExp a b ≼[swapOrder invLex] bivariateExp i (j - t) →
        a ≤ c.m ⟨t, by omega⟩ := by
  intro c j hj t ht i a b hi_le hab
  rw [bivariateExp_le_swapOrder_iff, bivariateExp_le_invLex_iff] at hab
  have ha_le_i : a ≤ i := by rcases hab with hlt | ⟨rfl, _⟩ <;> omega
  have hanti : c.m ⟨j, hj⟩ ≤ c.m ⟨t, by omega⟩ :=
    c.antitone_m (Fin.le_iff_val_le_val.mpr ht)
  omega

private theorem groebnerEscalierExp_eq_expLowerSet_lowerSetX_of_hmo {Ξ : Finset (Fin 2 → F)}
    (hΞ : IsGeneralizedXTowerSet Ξ) {mo : MonomialOrder (Fin 2)}
    (hmo1 : ∀ a b i k : ℕ, bivariateExp a b ≼[mo] bivariateExp i k → a ≤ i + k)
    (hmo2 : ∀ a b i : ℕ, bivariateExp a b ≼[mo] bivariateExp i 0 → a ≤ i ∧ (a = i → b = 0)) :
    groebnerEscalierExp mo Ξ = (expLowerSet (lowerSetX Ξ) : Set (Fin 2 →₀ ℕ)) :=
  groebnerEscalierExp_eq_expLowerSet_lowerSetX_of_step
    (step_of_isGeneralizedXTowerSet hΞ hmo1) hmo2

/-- For any finite point set `Ξ ⊂ F^2`, the `MonomialOrder.lex` Gröbner escalier exponent set of
`I(Ξ)` equals `expLowerSet (lowerSetX Ξ)`. -/
theorem groebnerEscalierExp_lex_eq_expLowerSet_lowerSetX (Ξ : Finset (Fin 2 → F)) :
    groebnerEscalierExp MonomialOrder.lex Ξ = (expLowerSet (lowerSetX Ξ) : Set (Fin 2 →₀ ℕ)) :=
  groebnerEscalierExp_eq_expLowerSet_lowerSetX_of_step (step_lex Ξ) lex_hmo2

/-- For any generalized `x`-tower set `Ξ ⊂ F^2`, `groebnerEscalierExp mo Ξ` equals
`expLowerSet (lowerSetX Ξ)` when `mo` is `MonomialOrder.lex` or `MonomialOrder.degLex`. -/
theorem groebnerEscalierExp_eq_expLowerSet_lowerSetX {Ξ : Finset (Fin 2 → F)}
    (hΞ : IsGeneralizedXTowerSet Ξ) {mo : MonomialOrder (Fin 2)}
    (hmo : mo = MonomialOrder.lex ∨ mo = MonomialOrder.degLex) :
    groebnerEscalierExp mo Ξ = (expLowerSet (lowerSetX Ξ) : Set (Fin 2 →₀ ℕ)) := by
  rcases hmo with rfl | rfl
  · exact groebnerEscalierExp_eq_expLowerSet_lowerSetX_of_hmo hΞ lex_hmo1 lex_hmo2
  · exact groebnerEscalierExp_eq_expLowerSet_lowerSetX_of_hmo hΞ degLex_hmo1 degLex_hmo2

/-- For any finite point set `Ξ ⊂ F^2`, the `invLex` Gröbner escalier exponent set of `I(Ξ)`
equals `expLowerSet (lowerSetY Ξ)`. -/
theorem groebnerEscalierExp_invLex_eq_expLowerSet_lowerSetY (Ξ : Finset (Fin 2 → F)) :
    groebnerEscalierExp invLex Ξ = (expLowerSet (lowerSetY Ξ) : Set (Fin 2 →₀ ℕ)) := by
  rw [groebnerEscalierExp_swapFinset,
    groebnerEscalierExp_eq_expLowerSet_lowerSetX_of_step
      (step_swap_invLex (swapFinset Ξ)) swap_invLex_hmo2]
  have hswap_mem (a b : ℕ) : (a, b) ∈ lowerSetX (swapFinset Ξ) ↔ (b, a) ∈ lowerSetY Ξ := by
    rw [← map_swap_lowerSetX Ξ, Finset.mem_map]
    exact ⟨fun h ↦ ⟨(a, b), h, rfl⟩, fun ⟨⟨u, v⟩, huv, h⟩ ↦ by cases h; exact huv⟩
  ext α
  simp only [Set.mem_image, Finset.mem_coe, mem_expLowerSet]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    rw [bivariateExp_zero_apply, bivariateExp_one_apply]
    exact (hswap_mem (β 0) (β 1)).mp hβ
  · intro hα
    refine ⟨bivariateExp (α 1) (α 0), ?_, ?_⟩
    · rw [bivariateExp_zero_apply, bivariateExp_one_apply]
      exact (hswap_mem (α 1) (α 0)).mpr hα
    · simp [bivariateExp_zero_apply, bivariateExp_one_apply, bivariateExp_apply_zero_one]

/-- For any generalized `y`-tower set `Ξ ⊂ F^2`, `groebnerEscalierExp mo Ξ` equals
`expLowerSet (lowerSetY Ξ)` when `mo` is `invLex` or `TauCeti.MonomialOrder.degRevLex`. -/
theorem groebnerEscalierExp_eq_expLowerSet_lowerSetY {Ξ : Finset (Fin 2 → F)}
    (hΞ : IsGeneralizedYTowerSet Ξ) {mo : MonomialOrder (Fin 2)}
    (hmo : mo = invLex ∨ mo = TauCeti.MonomialOrder.degRevLex) :
    groebnerEscalierExp mo Ξ = (expLowerSet (lowerSetY Ξ) : Set (Fin 2 →₀ ℕ)) := by
  rw [groebnerEscalierExp_swapFinset]
  have hswap : IsGeneralizedXTowerSet (swapFinset Ξ) := isGeneralizedXTowerSet_swapFinset_iff.mpr hΞ
  have heq : groebnerEscalierExp (swapOrder mo) (swapFinset Ξ) =
      (expLowerSet (lowerSetX (swapFinset Ξ)) : Set (Fin 2 →₀ ℕ)) := by
    rcases hmo with rfl | rfl
    · exact groebnerEscalierExp_eq_expLowerSet_lowerSetX_of_hmo hswap swap_invLex_hmo1
        swap_invLex_hmo2
    · exact groebnerEscalierExp_eq_expLowerSet_lowerSetX_of_hmo hswap swap_degRevLex_hmo1
        swap_degRevLex_hmo2
  rw [heq]
  have hswap_mem (a b : ℕ) : (a, b) ∈ lowerSetX (swapFinset Ξ) ↔ (b, a) ∈ lowerSetY Ξ := by
    rw [← map_swap_lowerSetX Ξ, Finset.mem_map]
    exact ⟨fun h ↦ ⟨(a, b), h, rfl⟩, fun ⟨⟨u, v⟩, huv, h⟩ ↦ by cases h; exact huv⟩
  ext α
  simp only [Set.mem_image, Finset.mem_coe, mem_expLowerSet]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    rw [bivariateExp_zero_apply, bivariateExp_one_apply]
    exact (hswap_mem (β 0) (β 1)).mp hβ
  · intro hα
    refine ⟨bivariateExp (α 1) (α 0), ?_, ?_⟩
    · rw [bivariateExp_zero_apply, bivariateExp_one_apply]
      exact (hswap_mem (α 1) (α 0)).mpr hα
    · simp [bivariateExp_zero_apply, bivariateExp_one_apply, bivariateExp_apply_zero_one]

private theorem image_bivariateMonomial_eq_groebnerEscalier_of_eq {mo : MonomialOrder (Fin 2)}
    {Ξ : Finset (Fin 2 → F)} {A : Finset (ℕ × ℕ)}
    (h : groebnerEscalierExp mo Ξ = (expLowerSet A : Set (Fin 2 →₀ ℕ))) :
    IsDRIMB mo Ξ ((fun α : ℕ × ℕ ↦ bivariateMonomial (R := F) α.1 α.2) '' (A : Set (ℕ × ℕ))) := by
  rw [isDRIMB_iff, groebnerEscalier_def, h]
  ext p
  simp only [Set.mem_image, Finset.mem_coe, mem_expLowerSet, Prod.exists]
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨bivariateExp a b, ?_, ?_⟩
    · simpa [bivariateExp_zero_apply, bivariateExp_one_apply] using hab
    · exact (bivariateMonomial_eq_monomial a b).symm
  · rintro ⟨α, hα, rfl⟩
    refine ⟨α 0, α 1, hα, ?_⟩
    rw [bivariateMonomial_eq_monomial, bivariateExp_apply_zero_one]

/-- For any finite point set `Ξ ⊂ F^2`, `{x^i y^j : (i, j) ∈ S_x(Ξ)}` is the DRIMB with respect
to `MonomialOrder.lex`. -/
theorem isDRIMB_lex (Ξ : Finset (Fin 2 → F)) :
    IsDRIMB MonomialOrder.lex Ξ
      ((fun α : ℕ × ℕ ↦ bivariateMonomial (R := F) α.1 α.2) '' (lowerSetX Ξ : Set (ℕ × ℕ))) :=
  image_bivariateMonomial_eq_groebnerEscalier_of_eq
    (groebnerEscalierExp_lex_eq_expLowerSet_lowerSetX Ξ)

/-- For any finite point set `Ξ ⊂ F^2`, `{x^i y^j : (i, j) ∈ S_y(Ξ)}` is the DRIMB with respect
to `invLex`. -/
theorem isDRIMB_invLex (Ξ : Finset (Fin 2 → F)) :
    IsDRIMB invLex Ξ
      ((fun α : ℕ × ℕ ↦ bivariateMonomial (R := F) α.1 α.2) '' (lowerSetY Ξ : Set (ℕ × ℕ))) :=
  image_bivariateMonomial_eq_groebnerEscalier_of_eq
    (groebnerEscalierExp_invLex_eq_expLowerSet_lowerSetY Ξ)

/-- DRIMB for generalized `x`-tower sets with respect to `MonomialOrder.lex` or
`MonomialOrder.degLex`. -/
theorem isDRIMB_expLowerSet_lowerSetX {Ξ : Finset (Fin 2 → F)}
    (hΞ : IsGeneralizedXTowerSet Ξ) {mo : MonomialOrder (Fin 2)}
    (hmo : mo = MonomialOrder.lex ∨ mo = MonomialOrder.degLex) :
    IsDRIMB mo Ξ
      ((fun α : ℕ × ℕ ↦ bivariateMonomial (R := F) α.1 α.2) '' (lowerSetX Ξ : Set (ℕ × ℕ))) :=
  image_bivariateMonomial_eq_groebnerEscalier_of_eq
    (groebnerEscalierExp_eq_expLowerSet_lowerSetX hΞ hmo)

/-- DRIMB for generalized `y`-tower sets with respect to `invLex` or
`TauCeti.MonomialOrder.degRevLex`. -/
theorem isDRIMB_expLowerSet_lowerSetY {Ξ : Finset (Fin 2 → F)}
    (hΞ : IsGeneralizedYTowerSet Ξ) {mo : MonomialOrder (Fin 2)}
    (hmo : mo = invLex ∨ mo = TauCeti.MonomialOrder.degRevLex) :
    IsDRIMB mo Ξ
      ((fun α : ℕ × ℕ ↦ bivariateMonomial (R := F) α.1 α.2) '' (lowerSetY Ξ : Set (ℕ × ℕ))) :=
  image_bivariateMonomial_eq_groebnerEscalier_of_eq
    (groebnerEscalierExp_eq_expLowerSet_lowerSetY hΞ hmo)

/-- For any `x`-tower set `Ξ ⊂ F^2`, the DRIMB with respect to `MonomialOrder.degLex` or
`MonomialOrder.lex` is `{x^i y^j : (i, j) ∈ S_x(Ξ)}`. -/
theorem isDRIMB_of_isXTowerSet {Ξ : Finset (Fin 2 → F)}
    (hΞ : IsXTowerSet Ξ) {mo : MonomialOrder (Fin 2)}
    (hmo : mo = MonomialOrder.lex ∨ mo = MonomialOrder.degLex) :
    IsDRIMB mo Ξ
      ((fun α : ℕ × ℕ ↦ bivariateMonomial (R := F) α.1 α.2) '' (lowerSetX Ξ : Set (ℕ × ℕ))) :=
  isDRIMB_expLowerSet_lowerSetX hΞ.isGeneralizedXTowerSet hmo

/-- For any `y`-tower set `Ξ ⊂ F^2`, the DRIMB with respect to `TauCeti.MonomialOrder.degRevLex`
or `invLex` is `{x^i y^j : (i, j) ∈ S_y(Ξ)}`. -/
theorem isDRIMB_of_isYTowerSet {Ξ : Finset (Fin 2 → F)}
    (hΞ : IsYTowerSet Ξ) {mo : MonomialOrder (Fin 2)}
    (hmo : mo = invLex ∨ mo = TauCeti.MonomialOrder.degRevLex) :
    IsDRIMB mo Ξ
      ((fun α : ℕ × ℕ ↦ bivariateMonomial (R := F) α.1 α.2) '' (lowerSetY Ξ : Set (ℕ × ℕ))) :=
  isDRIMB_expLowerSet_lowerSetY hΞ.isGeneralizedYTowerSet hmo

/-- For any quasi-`x`-tower set `Ξ ⊂ F^2`, the DRIMB with respect to `MonomialOrder.degLex` or
`MonomialOrder.lex` is `{x^i y^j : (i, j) ∈ S_x(Ξ)}`. -/
theorem isDRIMB_of_isQuasiXTowerSet {Ξ : Finset (Fin 2 → F)}
    (hΞ : IsQuasiXTowerSet Ξ) {mo : MonomialOrder (Fin 2)}
    (hmo : mo = MonomialOrder.lex ∨ mo = MonomialOrder.degLex) :
    IsDRIMB mo Ξ
      ((fun α : ℕ × ℕ ↦ bivariateMonomial (R := F) α.1 α.2) '' (lowerSetX Ξ : Set (ℕ × ℕ))) :=
  isDRIMB_expLowerSet_lowerSetX hΞ.1 hmo

/-- For any quasi-`y`-tower set `Ξ ⊂ F^2`, the DRIMB with respect to
`TauCeti.MonomialOrder.degRevLex` or `invLex` is `{x^i y^j : (i, j) ∈ S_y(Ξ)}`. -/
theorem isDRIMB_of_isQuasiYTowerSet {Ξ : Finset (Fin 2 → F)}
    (hΞ : IsQuasiYTowerSet Ξ) {mo : MonomialOrder (Fin 2)}
    (hmo : mo = invLex ∨ mo = TauCeti.MonomialOrder.degRevLex) :
    IsDRIMB mo Ξ
      ((fun α : ℕ × ℕ ↦ bivariateMonomial (R := F) α.1 α.2) '' (lowerSetY Ξ : Set (ℕ × ℕ))) :=
  isDRIMB_expLowerSet_lowerSetY hΞ.1 hmo

/-- The finite set of horizontal Newton polynomials `Q_x = {ϕ_{ij}^x : (i, j) ∈ S_x(Ξ)}`. -/
noncomputable def horizNewtonBasisFinset {Ξ : Finset (Fin 2 → F)}
    (idx : HorizPointIndexing Ξ) : Finset (MvPolynomial (Fin 2) F) := by
  classical
  exact (Finset.univ : Finset (Σ j : Fin (ordinates Ξ).card,
      Fin (horizSlice Ξ (idx.y j)).card)).image
    (fun k ↦ horizNewtonPoly idx k.1 k.2)

/-- The finite set of vertical Newton polynomials `Q_y = {ϕ_{ij}^y : (i, j) ∈ S_y(Ξ)}`. -/
noncomputable def vertNewtonBasisFinset {Ξ : Finset (Fin 2 → F)}
    (idx : VertPointIndexing Ξ) : Finset (MvPolynomial (Fin 2) F) := by
  classical
  exact (Finset.univ : Finset (Σ i : Fin (abscissae Ξ).card,
      Fin (vertSlice Ξ (idx.x i)).card)).image
    (fun k ↦ vertNewtonPoly idx k.1 k.2)

theorem horizNewtonPoly_mem_horizNewtonBasisFinset {Ξ : Finset (Fin 2 → F)}
    (idx : HorizPointIndexing Ξ) (j : Fin (ordinates Ξ).card)
    (i : Fin (horizSlice Ξ (idx.y j)).card) :
    horizNewtonPoly idx j i ∈ horizNewtonBasisFinset idx := by
  classical
  exact Finset.mem_image.mpr ⟨⟨j, i⟩, Finset.mem_univ _, rfl⟩

@[simp]
theorem mem_horizNewtonBasisFinset_iff {Ξ : Finset (Fin 2 → F)}
    {idx : HorizPointIndexing Ξ} {q : MvPolynomial (Fin 2) F} :
    q ∈ horizNewtonBasisFinset idx ↔
      ∃ (j : Fin (ordinates Ξ).card) (i : Fin (horizSlice Ξ (idx.y j)).card),
        horizNewtonPoly idx j i = q := by
  classical
  simp [horizNewtonBasisFinset]

theorem mem_horizNewtonBasisFinset_sigma_iff {Ξ : Finset (Fin 2 → F)}
    {idx : HorizPointIndexing Ξ} {q : MvPolynomial (Fin 2) F} :
    q ∈ horizNewtonBasisFinset idx ↔
      ∃ k : Σ j : Fin (ordinates Ξ).card, Fin (horizSlice Ξ (idx.y j)).card,
        horizNewtonPoly idx k.1 k.2 = q := by
  classical
  simp [horizNewtonBasisFinset]

theorem vertNewtonPoly_mem_vertNewtonBasisFinset {Ξ : Finset (Fin 2 → F)}
    (idx : VertPointIndexing Ξ) (i : Fin (abscissae Ξ).card)
    (j : Fin (vertSlice Ξ (idx.x i)).card) :
    vertNewtonPoly idx i j ∈ vertNewtonBasisFinset idx := by
  classical
  exact Finset.mem_image.mpr ⟨⟨i, j⟩, Finset.mem_univ _, rfl⟩

@[simp]
theorem mem_vertNewtonBasisFinset_iff {Ξ : Finset (Fin 2 → F)}
    {idx : VertPointIndexing Ξ} {q : MvPolynomial (Fin 2) F} :
    q ∈ vertNewtonBasisFinset idx ↔
      ∃ (i : Fin (abscissae Ξ).card) (j : Fin (vertSlice Ξ (idx.x i)).card),
        vertNewtonPoly idx i j = q := by
  classical
  simp [vertNewtonBasisFinset]

theorem mem_vertNewtonBasisFinset_sigma_iff {Ξ : Finset (Fin 2 → F)}
    {idx : VertPointIndexing Ξ} {q : MvPolynomial (Fin 2) F} :
    q ∈ vertNewtonBasisFinset idx ↔
      ∃ k : Σ i : Fin (abscissae Ξ).card, Fin (vertSlice Ξ (idx.x i)).card,
        vertNewtonPoly idx k.1 k.2 = q := by
  classical
  simp [vertNewtonBasisFinset]

omit [Field F] in
theorem horizSigma_card {Ξ : Finset (Fin 2 → F)} (idx : HorizPointIndexing Ξ) :
    (Finset.univ : Finset (Σ j : Fin (ordinates Ξ).card,
      Fin (horizSlice Ξ (idx.y j)).card)).card = Ξ.card := by
  classical
  rw [Finset.card_univ, Fintype.card_sigma]
  have hsum : ∑ j : Fin (ordinates Ξ).card, (horizSlice Ξ (idx.y j)).card =
      ∑ y ∈ ordinates Ξ, (horizSlice Ξ y).card := by
    refine Finset.sum_bij (fun j _ ↦ idx.y j) ?_ ?_ ?_ ?_
    · intro j _
      exact idx.toHorizLineCover.y_mem_ordinates j
    · intro a _ b _ hab
      exact idx.y.injective hab
    · intro y hy
      have hy' : y ∈ Finset.univ.map idx.y := by
        rwa [idx.toHorizLineCover.map_y]
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hy'
      exact ⟨j, Finset.mem_univ j, hj⟩
    · intro j _; rfl
  have hcard_eq : (∑ y ∈ ordinates Ξ, (horizSlice Ξ y).card) = Ξ.card := by
    have hbij : (ordinates Ξ).biUnion
        (fun y ↦ (horizSlice Ξ y).map ⟨fun x ↦ mkPt x y, fun _ _ h ↦ (mkPt_inj.mp h).1⟩) =
        Ξ := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_map, mem_horizSlice]
      constructor
      · rintro ⟨y, _, x, hx, rfl⟩; exact hx
      · intro hp
        exact ⟨p 1, mem_ordinates.mpr ⟨p, hp, rfl⟩, p 0, by rwa [mkPt_eta], mkPt_eta p⟩
    have hdisj : (ordinates Ξ : Set F).PairwiseDisjoint
        (fun y ↦ (horizSlice Ξ y).map ⟨fun x ↦ mkPt x y, fun _ _ h ↦ (mkPt_inj.mp h).1⟩) := by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro p ha hb
      simp only [Finset.mem_map] at ha hb
      rcases ha with ⟨xa, _, rfl⟩
      rcases hb with ⟨xb, _, hpt⟩
      exact hab (mkPt_inj.mp hpt).2.symm
    have hcb := Finset.card_biUnion hdisj
    rw [hbij] at hcb
    simpa [Finset.card_map] using hcb.symm
  simpa [Fintype.card_fin] using hsum.trans hcard_eq

omit [Field F] in
theorem vertSigma_card {Ξ : Finset (Fin 2 → F)} (idx : VertPointIndexing Ξ) :
    (Finset.univ : Finset (Σ i : Fin (abscissae Ξ).card,
      Fin (vertSlice Ξ (idx.x i)).card)).card = Ξ.card := by
  classical
  rw [Finset.card_univ, Fintype.card_sigma]
  have hsum : ∑ i : Fin (abscissae Ξ).card, (vertSlice Ξ (idx.x i)).card =
      ∑ x ∈ abscissae Ξ, (vertSlice Ξ x).card := by
    refine Finset.sum_bij (fun i _ ↦ idx.x i) ?_ ?_ ?_ ?_
    · intro i _
      exact idx.toVertLineCover.x_mem_abscissae i
    · intro a _ b _ hab
      exact idx.x.injective hab
    · intro x hx
      have hx' : x ∈ Finset.univ.map idx.x := by
        rwa [idx.toVertLineCover.map_x]
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hx'
      exact ⟨i, Finset.mem_univ i, hi⟩
    · intro i _; rfl
  have hcard_eq : (∑ x ∈ abscissae Ξ, (vertSlice Ξ x).card) = Ξ.card := by
    have hbij : (abscissae Ξ).biUnion
        (fun x ↦ (vertSlice Ξ x).map ⟨fun y ↦ mkPt x y, fun _ _ h ↦ (mkPt_inj.mp h).2⟩) =
        Ξ := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_map, mem_vertSlice]
      constructor
      · rintro ⟨x, _, y, hy, rfl⟩; exact hy
      · intro hp
        exact ⟨p 0, mem_abscissae.mpr ⟨p, hp, rfl⟩, p 1, by rwa [mkPt_eta], mkPt_eta p⟩
    have hdisj : (abscissae Ξ : Set F).PairwiseDisjoint
        (fun x ↦ (vertSlice Ξ x).map ⟨fun y ↦ mkPt x y, fun _ _ h ↦ (mkPt_inj.mp h).2⟩) := by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro p ha hb
      simp only [Finset.mem_map] at ha hb
      rcases ha with ⟨ya, _, rfl⟩
      rcases hb with ⟨yb, _, hpt⟩
      exact hab (mkPt_inj.mp hpt).1.symm
    have hcb := Finset.card_biUnion hdisj
    rw [hbij] at hcb
    simpa [Finset.card_map] using hcb.symm
  simpa [Fintype.card_fin] using hsum.trans hcard_eq

theorem card_horizNewtonBasisFinset {Ξ : Finset (Fin 2 → F)}
    (idx : HorizPointIndexing Ξ)
    (hinj : Function.Injective (fun k : Σ j : Fin (ordinates Ξ).card,
      Fin (horizSlice Ξ (idx.y j)).card ↦ horizNewtonPoly idx k.1 k.2)) :
    (horizNewtonBasisFinset idx).card = Ξ.card := by
  classical
  rw [horizNewtonBasisFinset, Finset.card_image_of_injective _ hinj]
  exact horizSigma_card idx

theorem card_vertNewtonBasisFinset {Ξ : Finset (Fin 2 → F)}
    (idx : VertPointIndexing Ξ)
    (hinj : Function.Injective (fun k : Σ i : Fin (abscissae Ξ).card,
      Fin (vertSlice Ξ (idx.x i)).card ↦ vertNewtonPoly idx k.1 k.2)) :
    (vertNewtonBasisFinset idx).card = Ξ.card := by
  classical
  rw [vertNewtonBasisFinset, Finset.card_image_of_injective _ hinj]
  exact vertSigma_card idx

/-- Key coordinatewise support bound for products `∏ (X r - C (f t))`. -/
theorem support_prod_sub_X_C {n : ℕ} (r : Fin 2) (f : Fin n → F) (α : Fin 2 →₀ ℕ)
    (hα : α ∈ (∏ t : Fin n, (MvPolynomial.X r - MvPolynomial.C (f t))).support) :
    α r ≤ n ∧ ∀ s : Fin 2, s ≠ r → α s = 0 := by
  classical
  induction n generalizing α with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, MvPolynomial.support_one,
      Finset.mem_singleton] at hα
    subst hα; simp
  | succ n ih =>
    rw [Fin.prod_univ_succ] at hα
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hα) with ⟨β, hβ, γ, hγ, rfl⟩
    have hih := ih (fun t ↦ f t.succ) γ hγ
    have hlin : β = Finsupp.single r 1 ∨ β = 0 := by
      rw [sub_eq_add_neg] at hβ
      rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with hbX | hbC
      · left; exact Finset.mem_singleton.mp (MvPolynomial.support_X.subset hbX)
      · right
        rw [← map_neg, MvPolynomial.C_apply] at hbC
        exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hbC)
    rcases hlin with rfl | rfl
    · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
      refine ⟨by omega, fun s hs ↦ ?_⟩
      simp [hs.symm, hih.2 s hs]
    · simp only [zero_add]
      exact ⟨by omega, fun s hs ↦ hih.2 s hs⟩

theorem support_sliceVanishingPoly_subset (r : Fin 2) (S : Finset F) {α : Fin 2 →₀ ℕ}
    (hα : α ∈ (sliceVanishingPoly r S).support) :
    α r ≤ S.card ∧ ∀ s : Fin 2, s ≠ r → α s = 0 := by
  classical
  let e := S.equivFin
  have hprod : sliceVanishingPoly r S =
      ∏ t : Fin S.card, (MvPolynomial.X r - MvPolynomial.C (e.symm t : F)) := by
    rw [sliceVanishingPoly_def, ← Finset.prod_coe_sort S]
    exact (Fintype.prod_equiv e.symm _ (fun a : S ↦ MvPolynomial.X r - MvPolynomial.C (a : F))
      (fun _ ↦ rfl)).symm
  rw [hprod] at hα
  exact support_prod_sub_X_C r (fun t ↦ (e.symm t : F)) α hα

end TowerIdealAndDRIMB

end Papers.arxiv_1003_2493

