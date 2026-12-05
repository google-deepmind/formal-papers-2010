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

public import Papers.arxiv_1003_2493.BuchbergerMoller
public import Papers.arxiv_1003_2493.TowerNewtonBases
public import Papers.arxiv_1003_2493.QuasiTowerGroebnerBasis
import Mathlib.Tactic

/-!
# The QTBM Algorithm and Running Examples

This module completes the formalization of Tian Dong, Xiaoying Wang, Shugong Zhang, and Peng Li,
*Bivariate Quasi-Tower Sets and Their Associated Lagrange Interpolation Bases*
(`arXiv:1003.2493v2`), under standard Lean axioms, bridging the pivot-normalized Buchberger–Möller
Newton basis (`bmNormalizedBasis`) to `IsStrictlyOrderedDRINB`, formalizing the QTBM algorithm
(Algorithm 2) for both quasi-`x`-tower and quasi-`y`-tower sets, and verifying Example 2 and
Example 3 on `exampleXi`.

## Main declarations

* `Papers.arxiv_1003_2493.isStrictlyOrderedDRINB_bmNormalizedBasis`: shows that for any bivariate
  finite point set `Ξ` and enumeration `ξ : Fin Ξ.card ↪ (Fin 2 → F)` with `Set.range ξ = Ξ`, the
  pivot-normalized Buchberger–Möller output `bmNormalizedBasis m ξ` satisfies
  `IsStrictlyOrderedDRINB`.
* `Papers.arxiv_1003_2493.qtbmHorizPointEquiv`,
  `Papers.arxiv_1003_2493.qtbmHorizPolyVec`,
  `Papers.arxiv_1003_2493.qtbmVertPointEquiv`,
  `Papers.arxiv_1003_2493.qtbmVertPolyVec`,
  `Papers.arxiv_1003_2493.qtbmHorizReducedGroebnerBasis`,
  `Papers.arxiv_1003_2493.qtbmVertReducedGroebnerBasis`,
  `Papers.arxiv_1003_2493.qtbmHorizAlgorithm`,
  `Papers.arxiv_1003_2493.qtbmVertAlgorithm`,
  `Papers.arxiv_1003_2493.qtbmHorizAlgorithm_correct`,
  `Papers.arxiv_1003_2493.qtbmVertAlgorithm_correct`: formalization and full correctness of the
  QTBM algorithm (Algorithm 2, steps `QTBM1`–`QTBM5`) for quasi-`x`-tower and quasi-`y`-tower
  sets, proving that warm-start border reduction returns the exact reduced Gröbner basis without
  entering the escalier-extension branch.
* `Papers.arxiv_1003_2493.exampleXi_lowerSetX`,
  `Papers.arxiv_1003_2493.exampleXi_drimb`,
  `Papers.arxiv_1003_2493.exampleXiIndexing`,
  `Papers.arxiv_1003_2493.exampleXi_newtonBasis_samples`,
  `Papers.arxiv_1003_2493.exampleXi_borderExp_eq`,
  `Papers.arxiv_1003_2493.exampleXi_evalMatrix_submatrix`,
  `Papers.arxiv_1003_2493.exampleXi_qtbm_correct`,
  `Papers.arxiv_1003_2493.exampleXi_yVanishing_mem_qtbm`: verification of Example 2 (Eqs. (3)
  and (4)) and Example 3 on `exampleXi`.

## Source correspondence

Corresponds to `DWZL2010.tex`:
* Section 1 & Section 5 (`DWZL2010.tex:168–176, 904–940`):
  `isStrictlyOrderedDRINB_bmNormalizedBasis`.
* Section 4, Example 2 (lines 871–897): `exampleXi_lowerSetX`,
  `exampleXi_drimb`, `exampleXiIndexing`, `exampleXi_newtonBasis_samples`.
* Section 5, Algorithm 2 (`QTBM`, steps `QTBM1`–`QTBM5`, lines 945–974):
  `qtbmHorizReducedGroebnerBasis`, `qtbmVertReducedGroebnerBasis`, `qtbmHorizAlgorithm`,
  `qtbmVertAlgorithm`, `qtbmHorizEvalMatrix_unitriangular`, `qtbmVertEvalMatrix_unitriangular`,
  `qtbmHorizAlgorithm_correct`, `qtbmVertAlgorithm_correct`.
* Section 5, Example 3 (lines 976–999): `exampleXi_borderExp_eq`, `exampleXi_evalMatrix_submatrix`,
  `exampleXi_qtbm_correct`, `exampleXi_yVanishing_mem_qtbm`.

## Formalization notes

* See `Papers/arxiv_1003_2493/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1003_2493

section QTBMAlgorithm

open scoped MonomialOrder

variable {F : Type*} [Field F]

/-- For any finite bivariate point set `Ξ` and injective enumeration `ξ : Fin Ξ.card ↪ (Fin 2 → F)`
with `Set.range ξ = Ξ`, the pivot-normalized Buchberger–Möller basis `bmNormalizedBasis m ξ`
forms a `IsStrictlyOrderedDRINB` on `Ξ` with respect to `m`. -/
theorem isStrictlyOrderedDRINB_bmNormalizedBasis [DecidableEq (MvPolynomial (Fin 2) F)]
    (m : MonomialOrder (Fin 2)) {Ξ : Finset (Fin 2 → F)}
    (ξ : Fin Ξ.card ↪ (Fin 2 → F)) (hrange : Set.range ξ = (Ξ : Set (Fin 2 → F))) :
    IsStrictlyOrderedDRINB m Ξ (Finset.univ.image (bmNormalizedBasis m ξ)) := by
  let Q := Finset.univ.image (bmNormalizedBasis m ξ)
  have hstrict := bmNormalizedBasis_strictMono m ξ
  have hinj : Function.Injective (bmNormalizedBasis m ξ) := fun a b hab ↦
    hstrict.injective (congrArg (m.toSyn ∘ m.degree) hab)
  have hcoeQ : (Q : Set (MvPolynomial (Fin 2) F)) = Set.range (bmNormalizedBasis m ξ) := by
    simp [Q]
  have hspan : Submodule.span F (Q : Set (MvPolynomial (Fin 2) F)) = interpSpace m Ξ := by
    rw [hcoeQ, span_bmNormalizedBasis, hrange, interpSpace_def, groebnerEscalierExp_def]
  have hcard : Q.card = Ξ.card := by
    simp [Q, Finset.card_image_of_injective _ hinj]
  let pFun : Fin Ξ.card → Q := fun j ↦
    ⟨bmNormalizedBasis m ξ j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  have hp_inj : Function.Injective pFun := fun a b hab ↦ hinj (congrArg Subtype.val hab)
  have hp_bij : Function.Bijective pFun :=
    (Fintype.bijective_iff_injective_and_card pFun).mpr ⟨hp_inj, by simp [hcard]⟩
  let pEquiv : Fin Ξ.card ≃ Q := Equiv.ofBijective pFun hp_bij
  let ξFun : Fin Ξ.card → Ξ := fun i ↦
    ⟨ξ (bmPivotPerm m ξ i), Finset.mem_coe.mp (hrange ▸ Set.mem_range_self _)⟩
  have hξ_inj : Function.Injective ξFun := fun a b hab ↦
    (bmPivotPerm m ξ).injective (ξ.injective (congrArg Subtype.val hab))
  have hξ_bij : Function.Bijective ξFun :=
    (Fintype.bijective_iff_injective_and_card ξFun).mpr ⟨hξ_inj, by simp⟩
  let ξEquiv : Fin Ξ.card ≃ Ξ := Equiv.ofBijective ξFun hξ_bij
  exact ⟨hspan, hcard, pEquiv, ξEquiv, hstrict, fun i j hij ↦ bmNormalizedBasis_eval_le m ξ hij⟩

/-- Canonical horizontal point ordering: bijection `Fin Ξ.card ↪ (Fin 2 → F)` via
`horizPairEquiv idx` (increasing `invLex` order on `(i, j)`). -/
noncomputable def qtbmHorizPointEquiv {Ξ : Finset (Fin 2 → F)} (idx : HorizPointIndexing Ξ) :
    Fin Ξ.card ↪ (Fin 2 → F) where
  toFun k := idx.pt (horizPairEquiv idx k).1 (horizPairEquiv idx k).2
  inj' a b hab := by
    have hpt := HorizPointIndexing.pt_def idx
    have h1 : (horizPairEquiv idx a).1 = (horizPairEquiv idx b).1 := by
      apply idx.y.injective
      simpa [hpt] using congrFun hab 1
    have h2 : (horizPairEquiv idx a).2.1 = (horizPairEquiv idx b).2.1 := by
      have h0 : idx.x (horizPairEquiv idx a).1 (horizPairEquiv idx a).2 =
          idx.x (horizPairEquiv idx b).1 (horizPairEquiv idx b).2 := by
        simpa [hpt] using congrFun hab 0
      rcases ha : horizPairEquiv idx a with ⟨a1, a2⟩
      rcases hb : horizPairEquiv idx b with ⟨b1, b2⟩
      rw [ha, hb] at h1 h0
      dsimp only at h1 h0
      subst h1
      exact congrArg Fin.val ((idx.x a1).injective h0)
    rcases ha : horizPairEquiv idx a with ⟨a1, a2⟩
    rcases hb : horizPairEquiv idx b with ⟨b1, b2⟩
    rw [ha, hb] at h1 h2
    dsimp only at h1 h2
    subst h1
    have h2' : a2 = b2 := Fin.ext h2
    subst h2'
    exact (horizPairEquiv idx).injective (ha.trans hb.symm)

omit [Field F] in
@[simp]
theorem qtbmHorizPointEquiv_apply {Ξ : Finset (Fin 2 → F)} (idx : HorizPointIndexing Ξ)
    (k : Fin Ξ.card) :
    qtbmHorizPointEquiv idx k =
      idx.pt (horizPairEquiv idx k).1 (horizPairEquiv idx k).2 := by rfl

omit [Field F] in
theorem range_qtbmHorizPointEquiv {Ξ : Finset (Fin 2 → F)} (idx : HorizPointIndexing Ξ) :
    Set.range (qtbmHorizPointEquiv idx) = (Ξ : Set (Fin 2 → F)) := by
  ext p
  simp only [Set.mem_range, qtbmHorizPointEquiv_apply, Finset.mem_coe]
  constructor
  · rintro ⟨k, rfl⟩; exact idx.pt_mem _ _
  · intro hp
    have hp1 : p 1 ∈ Finset.univ.map idx.y := by
      rw [idx.toHorizLineCover.map_y]; exact mem_ordinates.mpr ⟨p, hp, rfl⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hp1
    have hp0 : p 0 ∈ Finset.univ.map (idx.x j) := by
      rw [idx.map_x j, mem_horizSlice, hj, mkPt_eta]; exact hp
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hp0
    let pair : Σ j : Fin (ordinates Ξ).card, Fin (horizSlice Ξ (idx.y j)).card := ⟨j, i⟩
    refine ⟨(horizPairEquiv idx).symm pair, ?_⟩
    rw [(horizPairEquiv idx).apply_symm_apply]
    change idx.pt j i = p
    rw [HorizPointIndexing.pt_def]
    ext k; fin_cases k <;> simp [hi, hj]

/-- Horizontal Newton basis vector `Q[h] = ϕ_{i, j}^x` ordered by increasing `invLex` on
`(i, j)`. -/
noncomputable def qtbmHorizPolyVec {Ξ : Finset (Fin 2 → F)} (idx : HorizPointIndexing Ξ) :
    Fin Ξ.card → MvPolynomial (Fin 2) F :=
  fun k ↦ horizNewtonPoly idx (horizPairEquiv idx k).1 (horizPairEquiv idx k).2

@[simp]
theorem qtbmHorizPolyVec_apply {Ξ : Finset (Fin 2 → F)} (idx : HorizPointIndexing Ξ)
    (k : Fin Ξ.card) :
    qtbmHorizPolyVec idx k =
      horizNewtonPoly idx (horizPairEquiv idx k).1 (horizPairEquiv idx k).2 := by rfl

/-- Canonical vertical point ordering: bijection `Fin Ξ.card ↪ (Fin 2 → F)` via
`vertPairEquiv idx` (increasing `lex` order on `(i, j)`). -/
noncomputable def qtbmVertPointEquiv {Ξ : Finset (Fin 2 → F)} (idx : VertPointIndexing Ξ) :
    Fin Ξ.card ↪ (Fin 2 → F) where
  toFun k := idx.pt (vertPairEquiv idx k).1 (vertPairEquiv idx k).2
  inj' a b hab := by
    have hpt := VertPointIndexing.pt_def idx
    have h0 : (vertPairEquiv idx a).1 = (vertPairEquiv idx b).1 := by
      apply idx.x.injective
      simpa [hpt] using congrFun hab 0
    have h1 : (vertPairEquiv idx a).2.1 = (vertPairEquiv idx b).2.1 := by
      have h1' : idx.y (vertPairEquiv idx a).1 (vertPairEquiv idx a).2 =
          idx.y (vertPairEquiv idx b).1 (vertPairEquiv idx b).2 := by
        simpa [hpt] using congrFun hab 1
      rcases ha : vertPairEquiv idx a with ⟨a1, a2⟩
      rcases hb : vertPairEquiv idx b with ⟨b1, b2⟩
      rw [ha, hb] at h0 h1'
      dsimp only at h0 h1'
      subst h0
      exact congrArg Fin.val ((idx.y a1).injective h1')
    rcases ha : vertPairEquiv idx a with ⟨a1, a2⟩
    rcases hb : vertPairEquiv idx b with ⟨b1, b2⟩
    rw [ha, hb] at h0 h1
    dsimp only at h0 h1
    subst h0
    have h1' : a2 = b2 := Fin.ext h1
    subst h1'
    exact (vertPairEquiv idx).injective (ha.trans hb.symm)

omit [Field F] in
@[simp]
theorem qtbmVertPointEquiv_apply {Ξ : Finset (Fin 2 → F)} (idx : VertPointIndexing Ξ)
    (k : Fin Ξ.card) :
    qtbmVertPointEquiv idx k =
      idx.pt (vertPairEquiv idx k).1 (vertPairEquiv idx k).2 := by rfl

omit [Field F] in
theorem range_qtbmVertPointEquiv {Ξ : Finset (Fin 2 → F)} (idx : VertPointIndexing Ξ) :
    Set.range (qtbmVertPointEquiv idx) = (Ξ : Set (Fin 2 → F)) := by
  ext p
  simp only [Set.mem_range, qtbmVertPointEquiv_apply, Finset.mem_coe]
  constructor
  · rintro ⟨k, rfl⟩; exact idx.pt_mem _ _
  · intro hp
    have hp0 : p 0 ∈ Finset.univ.map idx.x := by
      rw [idx.toVertLineCover.map_x]; exact mem_abscissae.mpr ⟨p, hp, rfl⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hp0
    have hp1 : p 1 ∈ Finset.univ.map (idx.y i) := by
      rw [idx.map_y i, mem_vertSlice, hi, mkPt_eta]; exact hp
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hp1
    let pair : Σ i : Fin (abscissae Ξ).card, Fin (vertSlice Ξ (idx.x i)).card := ⟨i, j⟩
    refine ⟨(vertPairEquiv idx).symm pair, ?_⟩
    rw [(vertPairEquiv idx).apply_symm_apply]
    change idx.pt i j = p
    rw [VertPointIndexing.pt_def]
    ext k; fin_cases k <;> simp [hi, hj]

/-- Vertical Newton basis vector `Q[h] = ϕ_{i, j}^y` ordered by increasing `lex` on `(i, j)`. -/
noncomputable def qtbmVertPolyVec {Ξ : Finset (Fin 2 → F)} (idx : VertPointIndexing Ξ) :
    Fin Ξ.card → MvPolynomial (Fin 2) F :=
  fun k ↦ vertNewtonPoly idx (vertPairEquiv idx k).1 (vertPairEquiv idx k).2

@[simp]
theorem qtbmVertPolyVec_apply {Ξ : Finset (Fin 2 → F)} (idx : VertPointIndexing Ξ)
    (k : Fin Ξ.card) :
    qtbmVertPolyVec idx k =
      vertNewtonPoly idx (vertPairEquiv idx k).1 (vertPairEquiv idx k).2 := by rfl

/-- Horizontal QTBM reduced Gröbner basis `G` computed by warm-start border reduction from
`(N = expLowerSet (lowerSetX Ξ), Q = qtbmHorizPolyVec idx, C = bmEvalMatrix)`. -/
noncomputable def qtbmHorizReducedGroebnerBasis (mo : MonomialOrder (Fin 2))
    {Ξ : Finset (Fin 2 → F)} (idx : HorizPointIndexing Ξ) : List (MvPolynomial (Fin 2) F) :=
  bmWarmStartReduce mo (qtbmHorizPointEquiv idx) (expLowerSet (lowerSetX Ξ))
    (qtbmHorizPolyVec idx)

/-- Vertical QTBM reduced Gröbner basis `G` computed by warm-start border reduction from
`(N = expLowerSet (lowerSetY Ξ), Q = qtbmVertPolyVec idx, C = bmEvalMatrix)`. -/
noncomputable def qtbmVertReducedGroebnerBasis (mo : MonomialOrder (Fin 2))
    {Ξ : Finset (Fin 2 → F)} (idx : VertPointIndexing Ξ) : List (MvPolynomial (Fin 2) F) :=
  bmWarmStartReduce mo (qtbmVertPointEquiv idx) (expLowerSet (lowerSetY Ξ))
    (qtbmVertPolyVec idx)

/-- Full output triple `(G, N, Q)` of the horizontal QTBM procedure (`degLex` / `lex` regime). -/
noncomputable def qtbmHorizAlgorithm (mo : MonomialOrder (Fin 2)) {Ξ : Finset (Fin 2 → F)}
    (idx : HorizPointIndexing Ξ) :
    List (MvPolynomial (Fin 2) F) × Set (MvPolynomial (Fin 2) F) ×
      Finset (MvPolynomial (Fin 2) F) :=
  (qtbmHorizReducedGroebnerBasis mo idx,
    (fun α : ℕ × ℕ ↦ bivariateMonomial (R := F) α.1 α.2) '' (lowerSetX Ξ : Set (ℕ × ℕ)),
    horizNewtonBasisFinset idx)

/-- Full output triple `(G, N, Q)` of the vertical QTBM procedure (`degRevLex` / `invLex`
regime). -/
noncomputable def qtbmVertAlgorithm (mo : MonomialOrder (Fin 2)) {Ξ : Finset (Fin 2 → F)}
    (idx : VertPointIndexing Ξ) :
    List (MvPolynomial (Fin 2) F) × Set (MvPolynomial (Fin 2) F) ×
      Finset (MvPolynomial (Fin 2) F) :=
  (qtbmVertReducedGroebnerBasis mo idx,
    (fun α : ℕ × ℕ ↦ bivariateMonomial (R := F) α.1 α.2) '' (lowerSetY Ξ : Set (ℕ × ℕ)),
    vertNewtonBasisFinset idx)

/-- The horizontal evaluation matrix `C_{h, k} = ϕ_h^x(u_k^x)` is upper-unitriangular
(`C h h = 1` and `C h k = 0` for `k < h`). -/
theorem qtbmHorizEvalMatrix_unitriangular {Ξ : Finset (Fin 2 → F)}
    (idx : HorizPointIndexing Ξ) :
    (∀ h : Fin Ξ.card,
      bmEvalMatrix (qtbmHorizPointEquiv idx) (qtbmHorizPolyVec idx) h h = 1) ∧
    (∀ h k : Fin Ξ.card, k < h →
      bmEvalMatrix (qtbmHorizPointEquiv idx) (qtbmHorizPolyVec idx) h k = 0) := by
  refine ⟨fun h ↦ ?_, fun h k hkh ↦ ?_⟩
  · rw [bmEvalMatrix_apply, qtbmHorizPointEquiv_apply, qtbmHorizPolyVec_apply]
    exact eval_horizNewtonPoly_self idx _ _
  · rw [bmEvalMatrix_apply, qtbmHorizPointEquiv_apply, qtbmHorizPolyVec_apply]
    exact eval_horizNewtonPoly_of_invLex_lt idx (horizPairEquiv_strictMono idx hkh)

/-- The vertical evaluation matrix `C_{h, k} = ϕ_h^y(u_k^y)` is upper-unitriangular
(`C h h = 1` and `C h k = 0` for `k < h`). -/
theorem qtbmVertEvalMatrix_unitriangular {Ξ : Finset (Fin 2 → F)}
    (idx : VertPointIndexing Ξ) :
    (∀ h : Fin Ξ.card,
      bmEvalMatrix (qtbmVertPointEquiv idx) (qtbmVertPolyVec idx) h h = 1) ∧
    (∀ h k : Fin Ξ.card, k < h →
      bmEvalMatrix (qtbmVertPointEquiv idx) (qtbmVertPolyVec idx) h k = 0) := by
  refine ⟨fun h ↦ ?_, fun h k hkh ↦ ?_⟩
  · rw [bmEvalMatrix_apply, qtbmVertPointEquiv_apply, qtbmVertPolyVec_apply]
    exact eval_vertNewtonPoly_self idx _ _
  · rw [bmEvalMatrix_apply, qtbmVertPointEquiv_apply, qtbmVertPolyVec_apply]
    exact eval_vertNewtonPoly_of_lex_lt idx (vertPairEquiv_strictMono idx hkh)

/-- Correctness of the horizontal QTBM procedure `qtbmHorizAlgorithm` for any generalized
`x`-tower set (including `x`-tower and quasi-`x`-tower sets) with respect to `MonomialOrder.lex`
or `MonomialOrder.degLex`:
1. Warm-start border reduction terminates without entering the escalier-extension branch (`N`, `Q`,
   and `B` remain unchanged).
2. `G` is the reduced monic Gröbner basis of `I(Ξ)` w.r.t. `mo` (matching `(bmAlgorithm mo ξ).1`).
3. `N` is the DRIMB and `Q` is a DRINB on `Ξ` w.r.t. `mo`. -/
theorem qtbmHorizAlgorithm_correct {Ξ : Finset (Fin 2 → F)} (hΞ : IsGeneralizedXTowerSet Ξ)
    (idx : HorizPointIndexing Ξ) {mo : MonomialOrder (Fin 2)}
    (hmo : mo = MonomialOrder.lex ∨ mo = MonomialOrder.degLex) :
    let out := qtbmHorizAlgorithm mo idx
    let st := bmLoop mo (qtbmHorizPointEquiv idx)
      (bmWarmStartState mo (qtbmHorizPointEquiv idx) (expLowerSet (lowerSetX Ξ))
        (qtbmHorizPolyVec idx))
    st.N = bmSortExp mo (expLowerSet (lowerSetX Ξ)) ∧
    st.Q = List.ofFn (qtbmHorizPolyVec idx) ∧
    mo.IsReducedGroebnerBasis {g | g ∈ out.1}
      (MvPolynomial.vanishingIdeal F (Ξ : Set (Fin 2 → F))) ∧
    out.1 = (bmAlgorithm mo (qtbmHorizPointEquiv idx)).1 ∧
    IsDRIMB mo Ξ out.2.1 ∧
    IsDRINB mo Ξ out.2.2 := by
  have hμ : 0 < Ξ.card := Finset.card_pos.mpr hΞ.1
  have hrange := range_qtbmHorizPointEquiv idx
  have hN : ((expLowerSet (lowerSetX Ξ) : Finset (Fin 2 →₀ ℕ)) : Set (Fin 2 →₀ ℕ)) =
      mo.standardMonomials
        (MvPolynomial.vanishingIdeal F (Set.range (qtbmHorizPointEquiv idx))) := by
    rw [hrange, ← groebnerEscalierExp_def, groebnerEscalierExp_eq_expLowerSet_lowerSetX hΞ hmo]
  have hDRINB := isDRINB_horizNewtonBasisFinset hΞ idx hmo
  have hQsupp : ∀ h : Fin Ξ.card,
      (↑(qtbmHorizPolyVec idx h).support : Set (Fin 2 →₀ ℕ)) ⊆
        (expLowerSet (lowerSetX Ξ) : Set (Fin 2 →₀ ℕ)) := by
    intro h
    have hmem : qtbmHorizPolyVec idx h ∈ interpSpace mo Ξ := by
      rw [← hDRINB.1.1]
      exact Submodule.subset_span (horizNewtonPoly_mem_horizNewtonBasisFinset idx _ _)
    rw [mem_interpSpace_iff, groebnerEscalierExp_eq_expLowerSet_lowerSetX hΞ hmo] at hmem
    exact hmem
  obtain ⟨hC_diag, hC_sub⟩ := qtbmHorizEvalMatrix_unitriangular idx
  have hNQB :=
    bmLoop_warmStart_preserves_NQB mo (qtbmHorizPointEquiv idx) hμ hN hQsupp hC_diag hC_sub
  have hRGB := bmWarmStartReduce_isReducedGroebnerBasis mo (qtbmHorizPointEquiv idx)
    hμ hN hQsupp hC_diag hC_sub
  have hBM := bmWarmStartReduce_eq_bmAlgorithm_fst mo (qtbmHorizPointEquiv idx)
    hμ hN hQsupp hC_diag hC_sub
  rw [hrange] at hRGB
  exact ⟨hNQB.1, hNQB.2.1, hRGB, hBM, isDRIMB_expLowerSet_lowerSetX hΞ hmo, hDRINB⟩

/-- Correctness of the vertical QTBM procedure `qtbmVertAlgorithm` for any generalized `y`-tower
set (including `y`-tower and quasi-`y`-tower sets) with respect to `invLex` or
`TauCeti.MonomialOrder.degRevLex`. -/
theorem qtbmVertAlgorithm_correct {Ξ : Finset (Fin 2 → F)} (hΞ : IsGeneralizedYTowerSet Ξ)
    (idx : VertPointIndexing Ξ) {mo : MonomialOrder (Fin 2)}
    (hmo : mo = invLex ∨ mo = TauCeti.MonomialOrder.degRevLex) :
    let out := qtbmVertAlgorithm mo idx
    let st := bmLoop mo (qtbmVertPointEquiv idx)
      (bmWarmStartState mo (qtbmVertPointEquiv idx) (expLowerSet (lowerSetY Ξ))
        (qtbmVertPolyVec idx))
    st.N = bmSortExp mo (expLowerSet (lowerSetY Ξ)) ∧
    st.Q = List.ofFn (qtbmVertPolyVec idx) ∧
    mo.IsReducedGroebnerBasis {g | g ∈ out.1}
      (MvPolynomial.vanishingIdeal F (Ξ : Set (Fin 2 → F))) ∧
    out.1 = (bmAlgorithm mo (qtbmVertPointEquiv idx)).1 ∧
    IsDRIMB mo Ξ out.2.1 ∧
    IsDRINB mo Ξ out.2.2 := by
  have hμ : 0 < Ξ.card := Finset.card_pos.mpr hΞ.1
  have hrange := range_qtbmVertPointEquiv idx
  have hN : ((expLowerSet (lowerSetY Ξ) : Finset (Fin 2 →₀ ℕ)) : Set (Fin 2 →₀ ℕ)) =
      mo.standardMonomials
        (MvPolynomial.vanishingIdeal F (Set.range (qtbmVertPointEquiv idx))) := by
    rw [hrange, ← groebnerEscalierExp_def, groebnerEscalierExp_eq_expLowerSet_lowerSetY hΞ hmo]
  have hDRINB := isDRINB_vertNewtonBasisFinset hΞ idx hmo
  have hQsupp : ∀ h : Fin Ξ.card,
      (↑(qtbmVertPolyVec idx h).support : Set (Fin 2 →₀ ℕ)) ⊆
        (expLowerSet (lowerSetY Ξ) : Set (Fin 2 →₀ ℕ)) := by
    intro h
    have hmem : qtbmVertPolyVec idx h ∈ interpSpace mo Ξ := by
      rw [← hDRINB.1.1]
      exact Submodule.subset_span (vertNewtonPoly_mem_vertNewtonBasisFinset idx _ _)
    rw [mem_interpSpace_iff, groebnerEscalierExp_eq_expLowerSet_lowerSetY hΞ hmo] at hmem
    exact hmem
  obtain ⟨hC_diag, hC_sub⟩ := qtbmVertEvalMatrix_unitriangular idx
  have hNQB :=
    bmLoop_warmStart_preserves_NQB mo (qtbmVertPointEquiv idx) hμ hN hQsupp hC_diag hC_sub
  have hRGB := bmWarmStartReduce_isReducedGroebnerBasis mo (qtbmVertPointEquiv idx)
    hμ hN hQsupp hC_diag hC_sub
  have hBM := bmWarmStartReduce_eq_bmAlgorithm_fst mo (qtbmVertPointEquiv idx)
    hμ hN hQsupp hC_diag hC_sub
  rw [hrange] at hRGB
  exact ⟨hNQB.1, hNQB.2.1, hRGB, hBM, isDRIMB_expLowerSet_lowerSetY hΞ hmo, hDRINB⟩

end QTBMAlgorithm

section ExampleQTT2AndSection5

open scoped MonomialOrder

/-- The 21-point quasi-`x`-tower set `exampleXi` has horizontal lower exponent set
`S_x(Ξ) = L_x(6, 4, 3, 2, 1)`. -/
theorem exampleXi_lowerSetX : lowerSetX exampleXi = lowerSetLx [6, 4, 3, 2, 1] := by
  rw [lowerSetX_def, exampleXi_rowCardList_eq]
  rfl

/-- The DRIMB for `exampleXi` with respect to `MonomialOrder.degLex` and `MonomialOrder.lex` is the
21-monomial set `{x^i y^j : (i, j) ∈ L_x(6, 4, 3, 2, 1)}`. -/
theorem exampleXi_drimb {mo : MonomialOrder (Fin 2)}
    (hmo : mo = MonomialOrder.lex ∨ mo = MonomialOrder.degLex) :
    IsDRIMB mo exampleXi
      ((fun α : ℕ × ℕ ↦ bivariateMonomial (R := ℚ) α.1 α.2) ''
        (lowerSetLx [6, 4, 3, 2, 1] : Set (ℕ × ℕ))) := by
  rw [← exampleXi_lowerSetX]
  exact isDRIMB_of_isQuasiXTowerSet isQuasiXTowerSet_exampleXi hmo

private def mkFinsetNatEmb {S : Finset ℚ} {n : ℕ} (f : ℕ → ℚ)
    (hlt : ∀ a b, a < b → b < n → f a < f b) (hcard : S.card = n) : Fin S.card ↪ ℚ where
  toFun i := f i.1
  inj' a b hab := by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h2
    · exact (hlt a.1 b.1 h1 (hcard ▸ b.2)).ne hab
    · exact (hlt b.1 a.1 h2 (hcard ▸ a.2)).ne hab.symm

@[simp]
private theorem mkFinsetNatEmb_apply {S : Finset ℚ} {n : ℕ} (f : ℕ → ℚ)
    (hlt : ∀ a b, a < b → b < n → f a < f b) (hcard : S.card = n) (i : Fin S.card) :
    mkFinsetNatEmb f hlt hcard i = f i.1 := rfl

private theorem card_and_map_mkFinsetNatEmb {S : Finset ℚ} {n : ℕ} (f : ℕ → ℚ)
    (hlt : ∀ a b, a < b → b < n → f a < f b)
    (hS : S = (Finset.range n).image f) :
    S.card = n ∧
      ∀ hcard : S.card = n, Finset.univ.map (mkFinsetNatEmb f hlt hcard) = S := by
  have hinj_on : Set.InjOn f (Finset.range n : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact (hlt a b h1 hb).ne hab
    · exact (hlt b a h2 ha).ne hab.symm
  have hcard : S.card = n := by
    rw [hS, Finset.card_image_of_injOn hinj_on, Finset.card_range]
  refine ⟨hcard, fun hc ↦ ?_⟩
  ext z
  simp only [Finset.mem_map, Finset.mem_univ, true_and, mkFinsetNatEmb_apply]
  rw [Finset.ext_iff.mp hS z, Finset.mem_image]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.1, Finset.mem_range.mpr (hc ▸ i.2), rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k, hc.symm ▸ Finset.mem_range.mp hk⟩, rfl⟩

private def exampleXiOrdFun : ℕ → ℚ
  | 0 => 2 / 5
  | 1 => 3 / 5
  | 2 => 11 / 10
  | 3 => 29 / 20
  | _ => 9 / 5

private theorem strictMono_exampleXiOrdFun :
    ∀ a b, a < b → b < 5 → exampleXiOrdFun a < exampleXiOrdFun b := by
  intro a b hab hb
  interval_cases b <;> interval_cases a <;> simp only [exampleXiOrdFun] <;> norm_num

private theorem exampleXi_ordinates_eq_range :
    ordinates exampleXi = (Finset.range 5).image exampleXiOrdFun := by
  ext z
  rw [exampleXi_ordinates_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
    · exact ⟨4, by omega, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    interval_cases k <;> simp [exampleXiOrdFun]

/-- The ordinate set of `exampleXi` has cardinality `5`. -/
theorem exampleXi_ordinates_card : (ordinates exampleXi).card = 5 :=
  (card_and_map_mkFinsetNatEmb exampleXiOrdFun strictMono_exampleXiOrdFun
    exampleXi_ordinates_eq_range).1

private def exampleXiRowLenFun : ℕ → ℕ
  | 0 => 7
  | 1 => 5
  | 2 => 4
  | 3 => 3
  | _ => 2

private def exampleXiRowFun : ℕ → ℕ → ℚ
  | 0, 0 => 1 / 5 | 0, 1 => 2 / 5 | 0, 2 => 4 / 5 | 0, 3 => 1
  | 0, 4 => 6 / 5 | 0, 5 => 8 / 5 | 0, _ => 2
  | 1, 0 => 0 | 1, 1 => 3 / 5 | 1, 2 => 7 / 5 | 1, 3 => 9 / 5 | 1, _ => 11 / 5
  | 2, 0 => 3 / 5 | 2, 1 => 1 | 2, 2 => 6 / 5 | 2, _ => 9 / 5
  | 3, 0 => 6 / 5 | 3, 1 => 9 / 5 | 3, _ => 12 / 5
  | _, 0 => 1 / 5 | _, _ => 7 / 5

private theorem strictMono_exampleXiRowFun {k : ℕ} (hk : k < 5) :
    ∀ a b, a < b → b < exampleXiRowLenFun k →
      exampleXiRowFun k a < exampleXiRowFun k b := by
  intro a b hab hb
  interval_cases k <;> simp only [exampleXiRowLenFun] at hb <;>
    interval_cases b <;> interval_cases a <;> simp only [exampleXiRowFun] <;> norm_num

private theorem exampleXi_horizSlice_eq_range {k : ℕ} (hk : k < 5) :
    horizSlice exampleXi (exampleXiOrdFun k) =
      (Finset.range (exampleXiRowLenFun k)).image (exampleXiRowFun k) := by
  interval_cases k <;> simp only [exampleXiOrdFun, exampleXiRowLenFun]
  · ext z
    rw [exampleXi_horizSlice_0]
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
      · exact ⟨4, by omega, rfl⟩
      · exact ⟨5, by omega, rfl⟩
      · exact ⟨6, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩; interval_cases i <;> simp [exampleXiRowFun]
  · ext z
    rw [exampleXi_horizSlice_1]
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
      · exact ⟨4, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩; interval_cases i <;> simp [exampleXiRowFun]
  · ext z
    rw [exampleXi_horizSlice_2]
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩; interval_cases i <;> simp [exampleXiRowFun]
  · ext z
    rw [exampleXi_horizSlice_3]
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩; interval_cases i <;> simp [exampleXiRowFun]
  · ext z
    rw [exampleXi_horizSlice_4]
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩; interval_cases i <;> simp [exampleXiRowFun]

private theorem exampleXi_horizSlice_card {k : ℕ} (hk : k < 5) :
    (horizSlice exampleXi (exampleXiOrdFun k)).card = exampleXiRowLenFun k :=
  (card_and_map_mkFinsetNatEmb (exampleXiRowFun k) (strictMono_exampleXiRowFun hk)
    (exampleXi_horizSlice_eq_range hk)).1

/-- Explicit horizontal point indexing of `exampleXi` enumerating ordinates
`[2/5, 3/5, 11/10, 29/20, 9/5]` and increasing abscissae along each horizontal line. -/
noncomputable def exampleXiIndexing : HorizPointIndexing exampleXi where
  y := mkFinsetNatEmb exampleXiOrdFun strictMono_exampleXiOrdFun exampleXi_ordinates_card
  map_y := (card_and_map_mkFinsetNatEmb exampleXiOrdFun strictMono_exampleXiOrdFun
    exampleXi_ordinates_eq_range).2 exampleXi_ordinates_card
  antitone_card := by
    intro a b hab
    simp only [mkFinsetNatEmb_apply]
    have ha : a.1 < 5 := exampleXi_ordinates_card ▸ a.2
    have hb : b.1 < 5 := exampleXi_ordinates_card ▸ b.2
    rw [exampleXi_horizSlice_card ha, exampleXi_horizSlice_card hb]
    have hab_val : a.1 ≤ b.1 := Fin.le_iff_val_le_val.mp hab
    interval_cases b.1 <;> interval_cases a.1 <;> simp only [exampleXiRowLenFun] <;> omega
  x j := mkFinsetNatEmb (exampleXiRowFun j.1)
    (strictMono_exampleXiRowFun (exampleXi_ordinates_card ▸ j.2))
    (exampleXi_horizSlice_card (exampleXi_ordinates_card ▸ j.2))
  map_x j := (card_and_map_mkFinsetNatEmb (exampleXiRowFun j.1)
    (strictMono_exampleXiRowFun (exampleXi_ordinates_card ▸ j.2))
    (exampleXi_horizSlice_eq_range (exampleXi_ordinates_card ▸ j.2))).2
    (exampleXi_horizSlice_card (exampleXi_ordinates_card ▸ j.2))

private theorem exampleXiIndexing_y_apply (j : Fin (ordinates exampleXi).card) :
    exampleXiIndexing.y j = exampleXiOrdFun j.1 := rfl

private theorem exampleXiIndexing_x_apply (j : Fin (ordinates exampleXi).card)
    (i : Fin (horizSlice exampleXi (exampleXiIndexing.y j)).card) :
    exampleXiIndexing.x j i = exampleXiRowFun j.1 i.1 := rfl

/-- The 21-point quasi-`x`-tower set `exampleXi` has cardinality `21`. -/
theorem exampleXi_card : exampleXi.card = 21 := by
  have hsig := (horizSigma_card exampleXiIndexing).symm
  rw [Finset.card_univ, Fintype.card_sigma] at hsig
  simp only [Fintype.card_fin] at hsig
  rw [hsig]
  have hsum : (∑ j : Fin (ordinates exampleXi).card,
      (horizSlice exampleXi (exampleXiIndexing.y j)).card) =
      ∑ k : Fin 5, exampleXiRowLenFun k.1 := by
    refine Fintype.sum_equiv (Fin.castOrderIso exampleXi_ordinates_card).toEquiv _ _ fun j ↦ ?_
    simp only [exampleXiIndexing_y_apply]
    exact exampleXi_horizSlice_card (exampleXi_ordinates_card ▸ j.2)
  rw [hsum]
  decide

theorem exampleXiIndexing_card_H_0 (h : 0 < (ordinates exampleXi).card) :
    (horizSlice exampleXi (exampleXiIndexing.y ⟨0, h⟩)).card = 7 := by
  rw [exampleXiIndexing_y_apply]
  exact exampleXi_horizSlice_card (k := 0) (by decide)

theorem exampleXiIndexing_card_H_1 (h : 1 < (ordinates exampleXi).card) :
    (horizSlice exampleXi (exampleXiIndexing.y ⟨1, h⟩)).card = 5 := by
  rw [exampleXiIndexing_y_apply]
  exact exampleXi_horizSlice_card (k := 1) (by decide)

theorem exampleXiIndexing_card_H_2 (h : 2 < (ordinates exampleXi).card) :
    (horizSlice exampleXi (exampleXiIndexing.y ⟨2, h⟩)).card = 4 := by
  rw [exampleXiIndexing_y_apply]
  exact exampleXi_horizSlice_card (k := 2) (by decide)

/-- Sample Newton basis polynomials `ϕ_{0,0}^x, ϕ_{1,0}^x, ϕ_{2,0}^x, ϕ_{0,1}^x, ϕ_{1,1}^x,
ϕ_{0,2}^x` for `exampleXi` under `exampleXiIndexing`. -/
theorem exampleXi_newtonBasis_samples :
    let idx := exampleXiIndexing
    let j0 : Fin (ordinates exampleXi).card := ⟨0, by rw [exampleXi_ordinates_card]; decide⟩
    let j1 : Fin (ordinates exampleXi).card := ⟨1, by rw [exampleXi_ordinates_card]; decide⟩
    let j2 : Fin (ordinates exampleXi).card := ⟨2, by rw [exampleXi_ordinates_card]; decide⟩
    let X : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let Y : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    horizNewtonPoly idx j0 ⟨0, by rw [exampleXiIndexing_card_H_0]; decide⟩ = 1 ∧
    horizNewtonPoly idx j0 ⟨1, by rw [exampleXiIndexing_card_H_0]; decide⟩ =
      MvPolynomial.C 5 * (X - MvPolynomial.C (1 / 5)) ∧
    horizNewtonPoly idx j0 ⟨2, by rw [exampleXiIndexing_card_H_0]; decide⟩ =
      MvPolynomial.C (25 / 6) * (X - MvPolynomial.C (1 / 5)) *
        (X - MvPolynomial.C (2 / 5)) ∧
    horizNewtonPoly idx j1 ⟨0, by rw [exampleXiIndexing_card_H_1]; decide⟩ =
      MvPolynomial.C 5 * (Y - MvPolynomial.C (2 / 5)) ∧
    horizNewtonPoly idx j1 ⟨1, by rw [exampleXiIndexing_card_H_1]; decide⟩ =
      MvPolynomial.C (25 / 3) * X * (Y - MvPolynomial.C (2 / 5)) ∧
    horizNewtonPoly idx j2 ⟨0, by rw [exampleXiIndexing_card_H_2]; decide⟩ =
      MvPolynomial.C (20 / 7) * (Y - MvPolynomial.C (2 / 5)) *
        (Y - MvPolynomial.C (3 / 5)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [horizNewtonPoly_def, rawHorizNewtonPoly_def]
    simp
  · simp only [horizNewtonPoly_def, rawHorizNewtonPoly_def, HorizPointIndexing.pt_def,
      Fin.prod_univ_zero, Fin.prod_univ_one, one_mul, exampleXiIndexing_x_apply,
      Fin.val_zero, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, mkPt_zero,
      exampleXiRowFun]
    norm_num
  · simp only [horizNewtonPoly_def, rawHorizNewtonPoly_def, HorizPointIndexing.pt_def,
      Fin.prod_univ_zero, Fin.prod_univ_two, one_mul, exampleXiIndexing_x_apply,
      Fin.val_zero, Fin.val_one, map_mul, map_sub, MvPolynomial.eval_X,
      MvPolynomial.eval_C, mkPt_zero, exampleXiRowFun]
    norm_num
    ring
  · rw [horizNewtonPoly_def, rawHorizNewtonPoly_def, HorizPointIndexing.pt_def]
    simp only [Fin.prod_univ_one, Fin.prod_univ_zero, mul_one, exampleXiIndexing_y_apply,
      Fin.val_zero, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, mkPt_one,
      exampleXiOrdFun]
    norm_num
  · rw [horizNewtonPoly_def, rawHorizNewtonPoly_def, HorizPointIndexing.pt_def]
    simp only [Fin.prod_univ_one, exampleXiIndexing_x_apply,
      Fin.val_zero, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
      mkPt_zero, mkPt_one, exampleXiRowFun, map_zero]
    simp only [exampleXiIndexing_y_apply, exampleXiOrdFun]
    norm_num
    ring
  · rw [horizNewtonPoly_def, rawHorizNewtonPoly_def, HorizPointIndexing.pt_def]
    simp only [Fin.prod_univ_two, Fin.prod_univ_zero, mul_one, exampleXiIndexing_y_apply,
      Fin.val_zero, Fin.val_one, map_mul, map_sub, MvPolynomial.eval_X,
      MvPolynomial.eval_C, mkPt_one, exampleXiOrdFun]
    norm_num
    ring

/-- Border exponent set `borderExp (expLowerSet (lowerSetX exampleXi))` computed on `exampleXi`
equals the 8-monomial border `{x^7, x^5y, x^6y, x^4y^2, x^3y^3, x^2y^4, y^5, xy^5}`. -/
theorem exampleXi_borderExp_eq :
    borderExp (expLowerSet (lowerSetX exampleXi)) =
      { bivariateExp 7 0, bivariateExp 5 1, bivariateExp 6 1, bivariateExp 4 2,
        bivariateExp 3 3, bivariateExp 2 4, bivariateExp 0 5, bivariateExp 1 5 } := by
  rw [exampleXi_lowerSetX]
  ext α
  rw [mem_borderExp_iff]
  simp only [mem_expLowerSet, mem_lowerSetLx, Finset.mem_insert, Finset.mem_singleton]
  have hmem_iff (a b : ℕ) :
      (∃ hj : b < ([6, 4, 3, 2, 1] : List ℕ).length, a ≤ ([6, 4, 3, 2, 1] : List ℕ)[b]) ↔
        (b = 0 ∧ a ≤ 6) ∨ (b = 1 ∧ a ≤ 4) ∨ (b = 2 ∧ a ≤ 3) ∨
          (b = 3 ∧ a ≤ 2) ∨ (b = 4 ∧ a ≤ 1) := by
    have hlen : ([6, 4, 3, 2, 1] : List ℕ).length = 5 := rfl
    constructor
    · rintro ⟨hb, ha⟩
      rw [hlen] at hb
      interval_cases b <;> simp_all
    · rintro (⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩) <;>
        exact ⟨by simp [hlen], by simp [ha]⟩
  constructor
  · rintro ⟨⟨t, ht, r, rfl⟩, hnot⟩
    rw [hmem_iff] at ht hnot
    have hr : r = 0 ∨ r = 1 := by fin_cases r <;> [left; right] <;> rfl
    rcases hr with rfl | rfl
    · have hs00 : (Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 = 1 := by simp
      have hs01 : (Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = 0 := by simp
      simp only [Finsupp.coe_add, Pi.add_apply, hs00, hs01, add_zero] at hnot
      rcases ht with ⟨ht1, ht0⟩ | ⟨ht1, ht0⟩ | ⟨ht1, ht0⟩ | ⟨ht1, ht0⟩ | ⟨ht1, ht0⟩
      · have : t 0 = 6 := by omega
        left; ext k; fin_cases k <;> simp [this, ht1]
      · have : t 0 = 4 := by omega
        right; left; ext k; fin_cases k <;> simp [this, ht1]
      · have : t 0 = 3 := by omega
        right; right; right; left; ext k; fin_cases k <;> simp [this, ht1]
      · have : t 0 = 2 := by omega
        right; right; right; right; left; ext k; fin_cases k <;> simp [this, ht1]
      · have : t 0 = 1 := by omega
        right; right; right; right; right; left
        ext k; fin_cases k <;> simp [this, ht1]
    · have hs10 : (Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = 0 := by simp
      have hs11 : (Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = 1 := by simp
      simp only [Finsupp.coe_add, Pi.add_apply, hs10, hs11, add_zero] at hnot
      rcases ht with ⟨ht1, ht0⟩ | ⟨ht1, ht0⟩ | ⟨ht1, ht0⟩ | ⟨ht1, ht0⟩ | ⟨ht1, ht0⟩
      · have : t 0 = 5 ∨ t 0 = 6 := by omega
        rcases this with h5 | h6
        · right; left; ext k; fin_cases k <;> simp [h5, ht1]
        · right; right; left; ext k; fin_cases k <;> simp [h6, ht1]
      · have : t 0 = 4 := by omega
        right; right; right; left; ext k; fin_cases k <;> simp [this, ht1]
      · have : t 0 = 3 := by omega
        right; right; right; right; left; ext k; fin_cases k <;> simp [this, ht1]
      · have : t 0 = 2 := by omega
        right; right; right; right; right; left; ext k; fin_cases k <;> simp [this, ht1]
      · have : t 0 = 0 ∨ t 0 = 1 := by omega
        rcases this with h0 | h1
        · right; right; right; right; right; right; left
          ext k; fin_cases k <;> simp [h0, ht1]
        · right; right; right; right; right; right; right
          ext k; fin_cases k <;> simp [h1, ht1]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · refine ⟨⟨bivariateExp 6 0, ?_, 0, ?_⟩, ?_⟩
      · rw [hmem_iff]; simp
      · ext k; fin_cases k <;> simp
      · rw [hmem_iff]; simp
    · refine ⟨⟨bivariateExp 5 0, ?_, 1, ?_⟩, ?_⟩
      · rw [hmem_iff]; simp
      · ext k; fin_cases k <;> simp
      · rw [hmem_iff]; simp
    · refine ⟨⟨bivariateExp 6 0, ?_, 1, ?_⟩, ?_⟩
      · rw [hmem_iff]; simp
      · ext k; fin_cases k <;> simp
      · rw [hmem_iff]; simp
    · refine ⟨⟨bivariateExp 3 2, ?_, 0, ?_⟩, ?_⟩
      · rw [hmem_iff]; simp
      · ext k; fin_cases k <;> simp
      · rw [hmem_iff]; simp
    · refine ⟨⟨bivariateExp 2 3, ?_, 0, ?_⟩, ?_⟩
      · rw [hmem_iff]; simp
      · ext k; fin_cases k <;> simp
      · rw [hmem_iff]; simp
    · refine ⟨⟨bivariateExp 1 4, ?_, 0, ?_⟩, ?_⟩
      · rw [hmem_iff]; simp
      · ext k; fin_cases k <;> simp
      · rw [hmem_iff]; simp
    · refine ⟨⟨bivariateExp 0 4, ?_, 1, ?_⟩, ?_⟩
      · rw [hmem_iff]; simp
      · ext k; fin_cases k <;> simp
      · rw [hmem_iff]; simp
    · refine ⟨⟨bivariateExp 1 4, ?_, 1, ?_⟩, ?_⟩
      · rw [hmem_iff]; simp
      · ext k; fin_cases k <;> simp
      · rw [hmem_iff]; simp

private theorem horizPairEquiv_first_three :
    let idx := exampleXiIndexing
    let j0 : Fin (ordinates exampleXi).card := ⟨0, by rw [exampleXi_ordinates_card]; decide⟩
    let i0 : Fin exampleXi.card := ⟨0, by rw [exampleXi_card]; decide⟩
    let i1 : Fin exampleXi.card := ⟨1, by rw [exampleXi_card]; decide⟩
    let i2 : Fin exampleXi.card := ⟨2, by rw [exampleXi_card]; decide⟩
    horizPairEquiv idx i0 = ⟨j0, ⟨0, by rw [exampleXiIndexing_card_H_0]; decide⟩⟩ ∧
    horizPairEquiv idx i1 = ⟨j0, ⟨1, by rw [exampleXiIndexing_card_H_0]; decide⟩⟩ ∧
    horizPairEquiv idx i2 = ⟨j0, ⟨2, by rw [exampleXiIndexing_card_H_0]; decide⟩⟩ := by
  let idx := exampleXiIndexing
  let j0 : Fin (ordinates exampleXi).card := ⟨0, by rw [exampleXi_ordinates_card]; decide⟩
  let p0 : Σ j : Fin (ordinates exampleXi).card,
      Fin (horizSlice exampleXi (idx.y j)).card :=
    ⟨j0, ⟨0, by rw [exampleXiIndexing_card_H_0]; decide⟩⟩
  let p1 : Σ j : Fin (ordinates exampleXi).card,
      Fin (horizSlice exampleXi (idx.y j)).card :=
    ⟨j0, ⟨1, by rw [exampleXiIndexing_card_H_0]; decide⟩⟩
  let p2 : Σ j : Fin (ordinates exampleXi).card,
      Fin (horizSlice exampleXi (idx.y j)).card :=
    ⟨j0, ⟨2, by rw [exampleXiIndexing_card_H_0]; decide⟩⟩
  let i0 : Fin exampleXi.card := ⟨0, by rw [exampleXi_card]; decide⟩
  let i1 : Fin exampleXi.card := ⟨1, by rw [exampleXi_card]; decide⟩
  let i2 : Fin exampleXi.card := ⟨2, by rw [exampleXi_card]; decide⟩
  have heq0 : horizPairEquiv idx i0 = p0 := by
    let k0 := (horizPairEquiv idx).symm p0
    have hk0 : k0 = i0 := by
      by_contra hne
      have hlt : i0 < k0 := Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hz ↦ hne (Fin.ext hz))
      have hsm := horizPairEquiv_strictMono idx hlt
      rw [show horizPairEquiv idx k0 = p0 from (horizPairEquiv idx).apply_symm_apply p0] at hsm
      rcases hsm with h1 | ⟨_, h2⟩
      · simp [p0, j0] at h1
      · simp [p0] at h2
    rw [← hk0]
    exact (horizPairEquiv idx).apply_symm_apply p0
  have heq1 : horizPairEquiv idx i1 = p1 := by
    let k1 := (horizPairEquiv idx).symm p1
    have hk1_ne0 : k1.1 ≠ 0 := fun hz ↦ by
      have hp : p1 = p0 := by
        rw [← (horizPairEquiv idx).apply_symm_apply p1,
          show (horizPairEquiv idx).symm p1 = i0 from Fin.ext hz, heq0]
      have hpval := congrArg (fun x ↦ x.2.1) hp
      dsimp only [p1, p0] at hpval
      omega
    have hk1 : k1 = i1 := by
      by_contra hne
      have hne1 : k1.1 ≠ 1 := fun h1 ↦ hne (Fin.ext h1)
      have hlt : i1 < k1 := Fin.lt_def.mpr (by dsimp only [i1]; omega)
      have hsm0 := horizPairEquiv_strictMono idx (show i0 < i1 by decide)
      have hsm1 := horizPairEquiv_strictMono idx hlt
      rw [heq0] at hsm0
      rw [show horizPairEquiv idx k1 = p1 from (horizPairEquiv idx).apply_symm_apply p1] at hsm1
      rcases hsm1 with h1 | ⟨hj_eq, h2⟩
      · simp [p1, j0] at h1
      · have hj_val : (horizPairEquiv idx i1).1.1 = 0 := congrArg Fin.val hj_eq
        rcases hsm0 with h0 | ⟨_, h0⟩
        · dsimp only [p0, j0] at h0; omega
        · dsimp only [p0, p1] at h0 h2; omega
    rw [← hk1]
    exact (horizPairEquiv idx).apply_symm_apply p1
  have heq2 : horizPairEquiv idx i2 = p2 := by
    let k2 := (horizPairEquiv idx).symm p2
    have hk2_ne0 : k2.1 ≠ 0 := fun hz ↦ by
      have hp : p2 = p0 := by
        rw [← (horizPairEquiv idx).apply_symm_apply p2,
          show (horizPairEquiv idx).symm p2 = i0 from Fin.ext hz, heq0]
      have hpval := congrArg (fun x ↦ x.2.1) hp
      dsimp only [p2, p0] at hpval
      omega
    have hk2_ne1 : k2.1 ≠ 1 := fun h1 ↦ by
      have hp : p2 = p1 := by
        rw [← (horizPairEquiv idx).apply_symm_apply p2,
          show (horizPairEquiv idx).symm p2 = i1 from Fin.ext h1, heq1]
      have hpval := congrArg (fun x ↦ x.2.1) hp
      dsimp only [p2, p1] at hpval
      omega
    have hk2 : k2 = i2 := by
      by_contra hne
      have hne2 : k2.1 ≠ 2 := fun h2 ↦ hne (Fin.ext h2)
      have hlt : i2 < k2 := Fin.lt_def.mpr (by dsimp only [i2]; omega)
      have hsm1 := horizPairEquiv_strictMono idx (show i1 < i2 by decide)
      have hsm2 := horizPairEquiv_strictMono idx hlt
      rw [heq1] at hsm1
      rw [show horizPairEquiv idx k2 = p2 from (horizPairEquiv idx).apply_symm_apply p2] at hsm2
      rcases hsm2 with h1 | ⟨hj_eq, h2⟩
      · simp [p2, j0] at h1
      · have hj_val : (horizPairEquiv idx i2).1.1 = 0 := congrArg Fin.val hj_eq
        rcases hsm1 with h0 | ⟨_, h0⟩
        · dsimp only [p1, j0] at h0; omega
        · dsimp only [p1, p2] at h0 h2; omega
    rw [← hk2]
    exact (horizPairEquiv idx).apply_symm_apply p2
  exact ⟨heq0, heq1, heq2⟩

/-- The upper-left `3 × 3` submatrix of the evaluation matrix `C` on `exampleXi` under
`exampleXiIndexing` has rows `(1, 1, 1)`, `(0, 1, 3)`, and `(0, 0, 1)`. -/
theorem exampleXi_evalMatrix_submatrix :
    let idx := exampleXiIndexing
    let C := bmEvalMatrix (qtbmHorizPointEquiv idx) (qtbmHorizPolyVec idx)
    let i0 : Fin exampleXi.card := ⟨0, by rw [exampleXi_card]; decide⟩
    let i1 : Fin exampleXi.card := ⟨1, by rw [exampleXi_card]; decide⟩
    let i2 : Fin exampleXi.card := ⟨2, by rw [exampleXi_card]; decide⟩
    Matrix.of (fun r c : Fin 3 ↦ C (![i0, i1, i2] r) (![i0, i1, i2] c)) =
      !![(1 : ℚ), 1, 1; 0, 1, 3; 0, 0, 1] := by
  dsimp only
  let idx := exampleXiIndexing
  let C := bmEvalMatrix (qtbmHorizPointEquiv idx) (qtbmHorizPolyVec idx)
  let i0 : Fin exampleXi.card := ⟨0, by rw [exampleXi_card]; decide⟩
  let i1 : Fin exampleXi.card := ⟨1, by rw [exampleXi_card]; decide⟩
  let i2 : Fin exampleXi.card := ⟨2, by rw [exampleXi_card]; decide⟩
  obtain ⟨hdiag, hsub⟩ := qtbmHorizEvalMatrix_unitriangular idx
  obtain ⟨hp0, hp1, hp2⟩ := horizPairEquiv_first_three
  obtain ⟨hs0, hs1, _, _, _, _⟩ := exampleXi_newtonBasis_samples
  have h01 : C i0 i1 = 1 := by
    dsimp only [C]
    rw [bmEvalMatrix_apply, qtbmHorizPointEquiv_apply, qtbmHorizPolyVec_apply, hp0, hs0, map_one]
  have h02 : C i0 i2 = 1 := by
    dsimp only [C]
    rw [bmEvalMatrix_apply, qtbmHorizPointEquiv_apply, qtbmHorizPolyVec_apply, hp0, hs0, map_one]
  have h12 : C i1 i2 = 3 := by
    dsimp only [C]
    rw [bmEvalMatrix_apply, qtbmHorizPointEquiv_apply, qtbmHorizPolyVec_apply, hp1, hp2, hs1,
      HorizPointIndexing.pt_def]
    dsimp only [idx]
    simp only [map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, mkPt_zero,
      exampleXiIndexing_x_apply, exampleXiRowFun]
    norm_num
  ext r c
  fin_cases r <;> fin_cases c <;> simp only [Matrix.of_apply]
  · exact hdiag i0
  · exact h01
  · exact h02
  · exact hsub i1 i0 (by decide)
  · exact hdiag i1
  · exact h12
  · exact hsub i2 i0 (by decide)
  · exact hsub i2 i1 (by decide)
  · exact hdiag i2

/-- Correctness of `qtbmHorizAlgorithm` instantiated on `exampleXi` with respect to
`MonomialOrder.degLex` and `MonomialOrder.lex`. -/
theorem exampleXi_qtbm_correct (idx : HorizPointIndexing exampleXi)
    {mo : MonomialOrder (Fin 2)}
    (hmo : mo = MonomialOrder.lex ∨ mo = MonomialOrder.degLex) :
    let out := qtbmHorizAlgorithm mo idx
    mo.IsReducedGroebnerBasis {g | g ∈ out.1}
      (MvPolynomial.vanishingIdeal ℚ (exampleXi : Set (Fin 2 → ℚ))) ∧
    out.1 = (bmAlgorithm mo (qtbmHorizPointEquiv idx)).1 ∧
    IsDRIMB mo exampleXi out.2.1 ∧
    IsDRINB mo exampleXi out.2.2 :=
  let ⟨_, _, h1, h2, h3, h4⟩ :=
    qtbmHorizAlgorithm_correct isQuasiXTowerSet_exampleXi.1 idx hmo
  ⟨h1, h2, h3, h4⟩

/-- The pure-`y` vanishing polynomial `(y - 2/5)(y - 3/5)(y - 11/10)(y - 29/20)(y - 9/5)` lies in
the reduced Gröbner basis `G` produced by `qtbmHorizReducedGroebnerBasis` on `exampleXi` with
respect to `MonomialOrder.degLex`. -/
theorem exampleXi_yVanishing_mem_qtbm (idx : HorizPointIndexing exampleXi) :
    sliceVanishingPoly 1 (ordinates exampleXi) ∈
      qtbmHorizReducedGroebnerBasis MonomialOrder.degLex idx := by
  have hrgb := (exampleXi_qtbm_correct idx (Or.inr rfl)).1
  let g := sliceVanishingPoly 1 (ordinates exampleXi)
  have hgI : g ∈ MvPolynomial.vanishingIdeal ℚ (exampleXi : Set (Fin 2 → ℚ)) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro p hp
    change MvPolynomial.eval p (sliceVanishingPoly 1 (ordinates exampleXi)) = 0
    rw [eval_sliceVanishingPoly_eq_zero_iff]
    exact mem_ordinates.mpr ⟨p, Finset.mem_coe.mp hp, rfl⟩
  have hgM : (MonomialOrder.degLex (σ := Fin 2)).Monic g :=
    (sliceVanishingPoly_monic_and_degree MonomialOrder.degLex 1 (ordinates exampleXi)).2
  have hcard : (ordinates exampleXi).card = 5 := exampleXi_ordinates_card
  have hg_deg : (MonomialOrder.degLex (σ := Fin 2)).degree g = bivariateExp 0 5 := by
    have h := (sliceVanishingPoly_monic_and_degree MonomialOrder.degLex 1 (ordinates exampleXi)).1
    rw [h, hcard]
    ext k; fin_cases k <;> simp [bivariateExp_def]
  have hmem_set : g ∈ {p | p ∈ qtbmHorizReducedGroebnerBasis MonomialOrder.degLex idx} := by
    obtain ⟨g', hg', hle'⟩ := hrgb.isGroebnerBasis.exists_degree_le_degree hgI hgM.ne_zero
    have hg'_ne : g' ≠ 0 := hrgb.ne_zero g' hg'
    have hle_eq : (MonomialOrder.degLex (σ := Fin 2)).degree g' =
        (MonomialOrder.degLex (σ := Fin 2)).degree g := by
      by_contra hne
      have h0 : (MonomialOrder.degLex (σ := Fin 2)).degree g' 0 = 0 := by
        have hle0 := hle'.2 0
        rw [hg_deg, bivariateExp_zero_apply] at hle0
        omega
      have h1_lt : (MonomialOrder.degLex (σ := Fin 2)).degree g' 1 < 5 := by
        have hle1 := hle'.2 1
        rw [hg_deg, bivariateExp_one_apply] at hle1
        have h1ne : (MonomialOrder.degLex (σ := Fin 2)).degree g' 1 ≠ 5 := fun h5 ↦ by
          apply hne
          ext k; fin_cases k <;> simp [hg_deg, h0, h5]
        omega
      have hstd : (MonomialOrder.degLex (σ := Fin 2)).degree g' ∈
          (MonomialOrder.degLex (σ := Fin 2)).standardMonomials
            (MvPolynomial.vanishingIdeal ℚ (exampleXi : Set (Fin 2 → ℚ))) := by
        rw [← groebnerEscalierExp_def,
          groebnerEscalierExp_eq_expLowerSet_lowerSetX isQuasiXTowerSet_exampleXi.1 (Or.inr rfl),
          Finset.mem_coe, mem_expLowerSet, exampleXi_lowerSetX, mem_lowerSetLx]
        refine ⟨by simpa using h1_lt, ?_⟩
        rw [h0]
        exact Nat.zero_le _
      exact MonomialOrder.mem_standardMonomials_iff.mp hstd g'
        (hrgb.isGroebnerBasis.subset hg') hg'_ne le_rfl
    have hg_eq : g = g' := by
      have hdiff_mem : g - g' ∈ MvPolynomial.vanishingIdeal ℚ (exampleXi : Set (Fin 2 → ℚ)) :=
        Ideal.sub_mem _ hgI (hrgb.isGroebnerBasis.subset hg')
      by_contra hne
      have hsub_ne : g - g' ≠ 0 := sub_ne_zero.mpr hne
      obtain ⟨h, hh, hleh⟩ := hrgb.isGroebnerBasis.exists_degree_le_degree hdiff_mem hsub_ne
      have hsupp_diff : (MonomialOrder.degLex (σ := Fin 2)).degree (g - g') ∈
          (g - g').support := MonomialOrder.degree_mem_support hsub_ne
      have hsupp_diff' : (MonomialOrder.degLex (σ := Fin 2)).degree (g - g') ∈
          (g + -g').support := by
        rwa [← sub_eq_add_neg]
      have hsupp_union : (MonomialOrder.degLex (σ := Fin 2)).degree (g - g') ∈
          g.support ∪ g'.support := by
        simpa [MvPolynomial.support_neg] using MvPolynomial.support_add hsupp_diff'
      rcases Finset.mem_union.mp hsupp_union with hg_s | hg'_s
      · have hne_deg : (MonomialOrder.degLex (σ := Fin 2)).degree (g - g') ≠
            (MonomialOrder.degLex (σ := Fin 2)).degree g := by
          intro heq
          rw [heq, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub] at hsupp_diff
          have hlc1 : g.coeff (bivariateExp 0 5) = 1 := by
            simpa [MonomialOrder.leadingCoeff, hg_deg] using hgM.leadingCoeff_eq_one
          have hlc2 : g'.coeff (bivariateExp 0 5) = 1 := by
            simpa [MonomialOrder.leadingCoeff, hle_eq, hg_deg] using
              (hrgb.monic g' hg').leadingCoeff_eq_one
          rw [hg_deg, hlc1, hlc2, sub_self] at hsupp_diff
          exact hsupp_diff rfl
        have hb := support_sliceVanishingPoly_subset 1 (ordinates exampleXi) hg_s
        have h0_diff : (MonomialOrder.degLex (σ := Fin 2)).degree (g - g') 0 = 0 :=
          hb.2 0 (by decide)
        have hlt5 : (MonomialOrder.degLex (σ := Fin 2)).degree (g - g') 1 < 5 := by
          have h1 := hb.1
          rw [hcard] at h1
          by_contra hge
          apply hne_deg
          ext k; fin_cases k <;> simp [hg_deg, h0_diff, show
            (MonomialOrder.degLex (σ := Fin 2)).degree (g - g') 1 = 5 by omega]
        have hstd : (MonomialOrder.degLex (σ := Fin 2)).degree (g - g') ∈
            (MonomialOrder.degLex (σ := Fin 2)).standardMonomials
              (MvPolynomial.vanishingIdeal ℚ (exampleXi : Set (Fin 2 → ℚ))) := by
          rw [← groebnerEscalierExp_def,
            groebnerEscalierExp_eq_expLowerSet_lowerSetX isQuasiXTowerSet_exampleXi.1 (Or.inr rfl),
            Finset.mem_coe, mem_expLowerSet, exampleXi_lowerSetX, mem_lowerSetLx]
          refine ⟨by simpa using hlt5, ?_⟩
          rw [h0_diff]
          exact Nat.zero_le _
        exact MonomialOrder.mem_standardMonomials_iff.mp hstd h
          (hrgb.isGroebnerBasis.subset hh) (hrgb.ne_zero h hh) hleh.2
      · have hne_deg : (MonomialOrder.degLex (σ := Fin 2)).degree (g - g') ≠
            (MonomialOrder.degLex (σ := Fin 2)).degree g' := by
          intro heq
          rw [heq, hle_eq, hg_deg, MvPolynomial.mem_support_iff,
            MvPolynomial.coeff_sub] at hsupp_diff
          have hlc1 : g.coeff (bivariateExp 0 5) = 1 := by
            simpa [MonomialOrder.leadingCoeff, hg_deg] using hgM.leadingCoeff_eq_one
          have hlc2 : g'.coeff (bivariateExp 0 5) = 1 := by
            simpa [MonomialOrder.leadingCoeff, hle_eq, hg_deg] using
              (hrgb.monic g' hg').leadingCoeff_eq_one
          rw [hlc1, hlc2, sub_self] at hsupp_diff
          exact hsupp_diff rfl
        exact hrgb.not_degree_le g' hg' _ hg'_s h hh (fun heq ↦ by
          subst heq
          exact hne_deg ((MonomialOrder.degLex (σ := Fin 2)).toSyn.injective
            (le_antisymm (MonomialOrder.degree_le_iff.mpr fun α hα ↦ by
              rw [sub_eq_add_neg] at hα
              rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with h1 | h2
              · have := (MonomialOrder.degLex (σ := Fin 2)).le_degree h1
                rwa [← hle_eq] at this
              · rw [MvPolynomial.support_neg] at h2
                exact (MonomialOrder.degLex (σ := Fin 2)).le_degree h2)
              ((MonomialOrder.degLex (σ := Fin 2)).toSyn_monotone hleh.2)))) hleh.2
    exact hg_eq ▸ hg'
  exact hmem_set

end ExampleQTT2AndSection5

end Papers.arxiv_1003_2493
