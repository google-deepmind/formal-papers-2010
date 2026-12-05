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

public import Papers.arxiv_1003_2493.TowerIdealTheory
import Mathlib.Tactic

/-!
# Quasi-Tower Newton Bases and Main Interpolation Basis Theorems

This module formalizes the DRINB theorems (Theorems 11, 13, and 15), the `lex`/`invLex` DRINB
parts of Lemma 14, and the 4-point `ℚ` counterexample to the single-ordering DRINB phrasing of
Section 1 from Tian Dong, Xiaoying Wang, Shugong Zhang, and Peng Li, *Bivariate Quasi-Tower Sets
and Their Associated Lagrange Interpolation Bases* (`arXiv:1003.2493v2`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_1003_2493.horizPairEquiv`, `Papers.arxiv_1003_2493.vertPairEquiv`:
  enumerations of `horizSlice` and `vertSlice` pairs in increasing `invLex` and `lex` order.
* `Papers.arxiv_1003_2493.isDRINB_horizNewtonBasisFinset_lex`,
  `Papers.arxiv_1003_2493.isDRINB_vertNewtonBasisFinset_invLex`:
  Lemma 14 showing `Q_x` and `Q_y` are DRINBs for arbitrary finite point sets `Ξ ⊂ F^2` w.r.t.
  `MonomialOrder.lex` and `invLex`.
* `Papers.arxiv_1003_2493.isDRINB_horizNewtonBasisFinset`,
  `Papers.arxiv_1003_2493.isDRINB_vertNewtonBasisFinset`:
  Theorems 11 and 13 showing that `Q_x` and `Q_y` are DRINBs for generalized/quasi-tower sets
  w.r.t. `degLex`/`lex` and `degRevLex`/`invLex`.
* `Papers.arxiv_1003_2493.main_quasiXTowerSet_interpolation_bases`,
  `Papers.arxiv_1003_2493.main_quasiYTowerSet_interpolation_bases`,
  `Papers.arxiv_1003_2493.main_quasiTowerSet_interpolation_bases`:
  Theorem 15 unifying DRIMB and DRINB characterizations for quasi-tower sets.
* `Papers.arxiv_1003_2493.drinbOrderCounterexample`,
  `Papers.arxiv_1003_2493.isQuasiXTowerSet_drinbOrderCounterexample`,
  `Papers.arxiv_1003_2493.not_isStrictlyOrderedDRINB_degLex_drinbOrderCounterexample`:
  explicit 4-point quasi-`x`-tower counterexample over `ℚ` showing that `Q_x` fails the single-order
  `IsStrictlyOrderedDRINB` condition under `MonomialOrder.degLex` even though it satisfies
  `IsDRINB` (and is triangular under `invLex`).

## Source correspondence

* Section 4, Theorem 11, Theorem 13, Theorem 15, and Lemma 14 (DRINB parts), together with the
  Section 1 DRINB ordering remark.
-/

@[expose] public section

namespace Papers.arxiv_1003_2493

section TowerNewtonBasesAndMain

open scoped MonomialOrder

variable {F : Type*} [Field F]

/-- Enumeration of `horizSlice` index pairs `(j, i)` in strictly increasing `invLex` order. -/
noncomputable def horizPairEquiv {Ξ : Finset (Fin 2 → F)} (idx : HorizPointIndexing Ξ) :
    Fin Ξ.card ≃ Σ j : Fin (ordinates Ξ).card, Fin (horizSlice Ξ (idx.y j)).card := by
  classical
  let toL : (Σ j : Fin (ordinates Ξ).card, Fin (horizSlice Ξ (idx.y j)).card) → ℕ ×ₗ ℕ :=
    fun k ↦ toLex (k.1.1, k.2.1)
  have htoL : Function.Injective toL := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ hab
    have h1 := congrArg (fun x ↦ (ofLex x).1) hab
    have h2 := congrArg (fun x ↦ (ofLex x).2) hab
    dsimp only [toL, ofLex_toLex] at h1 h2
    have ha1 : a1 = b1 := Fin.ext h1
    subst ha1
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))
  let s : Finset (ℕ ×ₗ ℕ) := Finset.univ.image toL
  have hs_card : s.card = Ξ.card := by
    rw [Finset.card_image_of_injective _ htoL, horizSigma_card]
  let e1 : Fin Ξ.card ≃ s := (s.orderIsoOfFin hs_card).toEquiv
  let e2 : s ≃ Σ j : Fin (ordinates Ξ).card, Fin (horizSlice Ξ (idx.y j)).card :=
    { toFun := fun x ↦ Classical.choose (Finset.mem_image.mp x.2)
      invFun := fun k ↦ ⟨toL k, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        exact (Classical.choose_spec (Finset.mem_image.mp x.2)).2
      right_inv := fun k ↦ by
        exact htoL (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩ : toL k ∈ s))).2 }
  exact e1.trans e2

omit [Field F] in
theorem horizPairEquiv_strictMono {Ξ : Finset (Fin 2 → F)}
    (idx : HorizPointIndexing Ξ) {a b : Fin Ξ.card} (hab : a < b) :
    (horizPairEquiv idx a).1.1 < (horizPairEquiv idx b).1.1 ∨
      ((horizPairEquiv idx a).1 = (horizPairEquiv idx b).1 ∧
        (horizPairEquiv idx a).2.1 < (horizPairEquiv idx b).2.1) := by
  classical
  let toL : (Σ j : Fin (ordinates Ξ).card, Fin (horizSlice Ξ (idx.y j)).card) → ℕ ×ₗ ℕ :=
    fun k ↦ toLex (k.1.1, k.2.1)
  have htoL : Function.Injective toL := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
    have h1 := congrArg (fun x ↦ (ofLex x).1) h
    have h2 := congrArg (fun x ↦ (ofLex x).2) h
    dsimp only [toL, ofLex_toLex] at h1 h2
    have ha1 : a1 = b1 := Fin.ext h1
    subst ha1
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))
  let s : Finset (ℕ ×ₗ ℕ) := Finset.univ.image toL
  have hs_card : s.card = Ξ.card := by
    rw [Finset.card_image_of_injective _ htoL, horizSigma_card]
  have hlt : ((s.orderIsoOfFin hs_card a : ℕ ×ₗ ℕ)) < (s.orderIsoOfFin hs_card b : ℕ ×ₗ ℕ) :=
    Subtype.coe_lt_coe.mpr ((s.orderIsoOfFin hs_card).strictMono hab)
  have hspec (k : Fin Ξ.card) :
      toL (horizPairEquiv idx k) = (s.orderIsoOfFin hs_card k : ℕ ×ₗ ℕ) :=
    (Classical.choose_spec (Finset.mem_image.mp (s.orderIsoOfFin hs_card k).2)).2
  rw [← hspec a, ← hspec b] at hlt
  rw [Prod.Lex.lt_iff] at hlt
  rcases hlt with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨Fin.ext h1, h2⟩

/-- Enumeration of `vertSlice` index pairs `(i, j)` in strictly increasing `lex` order. -/
noncomputable def vertPairEquiv {Ξ : Finset (Fin 2 → F)} (idx : VertPointIndexing Ξ) :
    Fin Ξ.card ≃ Σ i : Fin (abscissae Ξ).card, Fin (vertSlice Ξ (idx.x i)).card := by
  classical
  let toL : (Σ i : Fin (abscissae Ξ).card, Fin (vertSlice Ξ (idx.x i)).card) → ℕ ×ₗ ℕ :=
    fun k ↦ toLex (k.1.1, k.2.1)
  have htoL : Function.Injective toL := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ hab
    have h1 := congrArg (fun x ↦ (ofLex x).1) hab
    have h2 := congrArg (fun x ↦ (ofLex x).2) hab
    dsimp only [toL, ofLex_toLex] at h1 h2
    have ha1 : a1 = b1 := Fin.ext h1
    subst ha1
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))
  let s : Finset (ℕ ×ₗ ℕ) := Finset.univ.image toL
  have hs_card : s.card = Ξ.card := by
    rw [Finset.card_image_of_injective _ htoL, vertSigma_card]
  let e1 : Fin Ξ.card ≃ s := (s.orderIsoOfFin hs_card).toEquiv
  let e2 : s ≃ Σ i : Fin (abscissae Ξ).card, Fin (vertSlice Ξ (idx.x i)).card :=
    { toFun := fun x ↦ Classical.choose (Finset.mem_image.mp x.2)
      invFun := fun k ↦ ⟨toL k, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        exact (Classical.choose_spec (Finset.mem_image.mp x.2)).2
      right_inv := fun k ↦ by
        exact htoL (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩ : toL k ∈ s))).2 }
  exact e1.trans e2

omit [Field F] in
theorem vertPairEquiv_strictMono {Ξ : Finset (Fin 2 → F)}
    (idx : VertPointIndexing Ξ) {a b : Fin Ξ.card} (hab : a < b) :
    (vertPairEquiv idx a).1.1 < (vertPairEquiv idx b).1.1 ∨
      ((vertPairEquiv idx a).1 = (vertPairEquiv idx b).1 ∧
        (vertPairEquiv idx a).2.1 < (vertPairEquiv idx b).2.1) := by
  classical
  let toL : (Σ i : Fin (abscissae Ξ).card, Fin (vertSlice Ξ (idx.x i)).card) → ℕ ×ₗ ℕ :=
    fun k ↦ toLex (k.1.1, k.2.1)
  have htoL : Function.Injective toL := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
    have h1 := congrArg (fun x ↦ (ofLex x).1) h
    have h2 := congrArg (fun x ↦ (ofLex x).2) h
    dsimp only [toL, ofLex_toLex] at h1 h2
    have ha1 : a1 = b1 := Fin.ext h1
    subst ha1
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))
  let s : Finset (ℕ ×ₗ ℕ) := Finset.univ.image toL
  have hs_card : s.card = Ξ.card := by
    rw [Finset.card_image_of_injective _ htoL, vertSigma_card]
  have hlt : ((s.orderIsoOfFin hs_card a : ℕ ×ₗ ℕ)) < (s.orderIsoOfFin hs_card b : ℕ ×ₗ ℕ) :=
    Subtype.coe_lt_coe.mpr ((s.orderIsoOfFin hs_card).strictMono hab)
  have hspec (k : Fin Ξ.card) :
      toL (vertPairEquiv idx k) = (s.orderIsoOfFin hs_card k : ℕ ×ₗ ℕ) :=
    (Classical.choose_spec (Finset.mem_image.mp (s.orderIsoOfFin hs_card k).2)).2
  rw [← hspec a, ← hspec b] at hlt
  rw [Prod.Lex.lt_iff] at hlt
  rcases hlt with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨Fin.ext h1, h2⟩

private theorem isDRINB_horizNewtonBasisFinset_of_escalier {Ξ : Finset (Fin 2 → F)}
    (idx : HorizPointIndexing Ξ) {mo : MonomialOrder (Fin 2)}
    (hesc : groebnerEscalierExp mo Ξ = (expLowerSet (lowerSetX Ξ) : Set (Fin 2 →₀ ℕ))) :
    IsDRINB mo Ξ (horizNewtonBasisFinset idx) := by
  classical
  have hinj_poly : Function.Injective (fun k : Σ j : Fin (ordinates Ξ).card,
      Fin (horizSlice Ξ (idx.y j)).card ↦ horizNewtonPoly idx k.1 k.2) := by
    intro a b hab
    have hdeg := congrArg mo.degree hab
    rw [horizNewtonPoly_degree mo idx a.1 a.2, horizNewtonPoly_degree mo idx b.1 b.2] at hdeg
    have h0 := congrFun (congrArg DFunLike.coe hdeg) 0
    have h1 := congrFun (congrArg DFunLike.coe hdeg) 1
    simp only [bivariateExp_zero_apply, bivariateExp_one_apply] at h0 h1
    have ha1 : a.1 = b.1 := Fin.ext h1
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    dsimp only at ha1 h0; subst ha1
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h0))
  have hinj_pt : Function.Injective (fun k : Σ j : Fin (ordinates Ξ).card,
      Fin (horizSlice Ξ (idx.y j)).card ↦ idx.pt k.1 k.2) := by
    intro a b hab
    have h1 : idx.y a.1 = idx.y b.1 := by
      have := congrFun hab 1
      simpa [HorizPointIndexing.pt_def] using this
    have ha1 : a.1 = b.1 := idx.y.injective h1
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    dsimp only at ha1; subst ha1
    have h0 : idx.x a1 a2 = idx.x a1 b2 := by
      have := congrFun hab 0
      simpa [HorizPointIndexing.pt_def] using this
    exact Sigma.ext rfl (heq_of_eq ((idx.x a1).injective h0))
  have hdeg_set : mo.degree '' (horizNewtonBasisFinset idx : Set (MvPolynomial (Fin 2) F)) =
      groebnerEscalierExp mo Ξ := by
    rw [hesc]
    ext α
    simp only [Set.mem_image, Finset.mem_coe, mem_expLowerSet]
    rw [idx.toHorizLineCover.lowerSetX_eq_lowerSetLx, mem_lowerSetLx]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [mem_horizNewtonBasisFinset_iff] at hq
      rcases hq with ⟨j, i, rfl⟩
      rw [horizNewtonPoly_degree mo idx j i, bivariateExp_zero_apply, bivariateExp_one_apply]
      refine ⟨by simp, ?_⟩
      simp only [List.getElem_ofFn]
      have hm := idx.toHorizLineCover.m_add_one j
      rw [HorizLineCover.H_def] at hm
      have hi : i.1 < (horizSlice Ξ (idx.y j)).card := i.2
      change i.1 ≤ idx.toHorizLineCover.m j
      omega
    · rintro ⟨hj, hi⟩
      have hj' : α 1 < (ordinates Ξ).card := by simpa [List.length_ofFn] using hj
      have hi' : α 0 < (horizSlice Ξ (idx.y ⟨α 1, hj'⟩)).card := by
        simp only [List.getElem_ofFn] at hi
        have hm := idx.toHorizLineCover.m_add_one ⟨α 1, hj'⟩
        rw [HorizLineCover.H_def] at hm
        omega
      refine ⟨horizNewtonPoly idx ⟨α 1, hj'⟩ ⟨α 0, hi'⟩,
        horizNewtonPoly_mem_horizNewtonBasisFinset idx ⟨α 1, hj'⟩ ⟨α 0, hi'⟩, ?_⟩
      rw [horizNewtonPoly_degree mo idx ⟨α 1, hj'⟩ ⟨α 0, hi'⟩, bivariateExp_apply_zero_one]
  have hcard_Q : (horizNewtonBasisFinset idx).card = Ξ.card :=
    card_horizNewtonBasisFinset idx hinj_poly
  let e := horizPairEquiv idx
  let hQ_equiv : Fin Ξ.card ≃ horizNewtonBasisFinset idx :=
    { toFun := fun k ↦ ⟨horizNewtonPoly idx (e k).1 (e k).2,
        horizNewtonPoly_mem_horizNewtonBasisFinset idx _ _⟩
      invFun := fun q ↦ e.symm (Classical.choose (mem_horizNewtonBasisFinset_sigma_iff.mp q.2))
      left_inv := fun k ↦ by
        dsimp only
        have hspec := Classical.choose_spec (mem_horizNewtonBasisFinset_sigma_iff.mp
          (horizNewtonPoly_mem_horizNewtonBasisFinset idx (e k).1 (e k).2))
        rw [hinj_poly hspec]
        exact e.symm_apply_apply k
      right_inv := fun q ↦ by
        dsimp only
        have hspec := Classical.choose_spec (mem_horizNewtonBasisFinset_sigma_iff.mp q.2)
        apply Subtype.ext
        change horizNewtonPoly idx
          (e (e.symm (Classical.choose (mem_horizNewtonBasisFinset_sigma_iff.mp q.2)))).1
          (e (e.symm (Classical.choose (mem_horizNewtonBasisFinset_sigma_iff.mp q.2)))).2 = q.1
        rw [e.apply_symm_apply]
        exact hspec }
  let hΞ_equiv : Fin Ξ.card ≃ Ξ :=
    { toFun := fun k ↦ ⟨idx.pt (e k).1 (e k).2, idx.pt_mem _ _⟩
      invFun := fun p ↦ by
        have hp1 : p.1 1 ∈ Finset.univ.map idx.y := by
          rw [idx.toHorizLineCover.map_y]; exact mem_ordinates.mpr ⟨p.1, p.2, rfl⟩
        let j := Classical.choose (Finset.mem_map.mp hp1)
        have hj := (Classical.choose_spec (Finset.mem_map.mp hp1)).2
        have hp0 : p.1 0 ∈ Finset.univ.map (idx.x j) := by
          rw [idx.map_x j, mem_horizSlice]
          rw [hj, mkPt_eta]
          exact p.2
        exact e.symm ⟨j, Classical.choose (Finset.mem_map.mp hp0)⟩
      left_inv := fun k ↦ by
        dsimp only
        set p : Ξ := ⟨idx.pt (e k).1 (e k).2, idx.pt_mem _ _⟩
        have hp1 : p.1 1 ∈ Finset.univ.map idx.y := by
          rw [idx.toHorizLineCover.map_y]; exact mem_ordinates.mpr ⟨p.1, p.2, rfl⟩
        let j := Classical.choose (Finset.mem_map.mp hp1)
        have hj := (Classical.choose_spec (Finset.mem_map.mp hp1)).2
        have hp0 : p.1 0 ∈ Finset.univ.map (idx.x j) := by
          rw [idx.map_x j, mem_horizSlice]
          rw [hj, mkPt_eta]
          exact p.2
        let i := Classical.choose (Finset.mem_map.mp hp0)
        have hi := (Classical.choose_spec (Finset.mem_map.mp hp0)).2
        have hpt : idx.pt j i = p.1 := by
          change idx.x j i = p.1 0 at hi
          change idx.y j = p.1 1 at hj
          rw [HorizPointIndexing.pt_def]
          ext r; fin_cases r
          · simpa using hi
          · simpa using hj
        have hidx : (⟨j, i⟩ : Σ j : Fin (ordinates Ξ).card,
            Fin (horizSlice Ξ (idx.y j)).card) = e k := hinj_pt hpt
        rw [hidx]
        exact e.symm_apply_apply k
      right_inv := fun p ↦ by
        dsimp only
        have hp1 : p.1 1 ∈ Finset.univ.map idx.y := by
          rw [idx.toHorizLineCover.map_y]; exact mem_ordinates.mpr ⟨p.1, p.2, rfl⟩
        let j := Classical.choose (Finset.mem_map.mp hp1)
        have hj := (Classical.choose_spec (Finset.mem_map.mp hp1)).2
        have hp0 : p.1 0 ∈ Finset.univ.map (idx.x j) := by
          rw [idx.map_x j, mem_horizSlice]
          rw [hj, mkPt_eta]
          exact p.2
        let i := Classical.choose (Finset.mem_map.mp hp0)
        have hi := (Classical.choose_spec (Finset.mem_map.mp hp0)).2
        apply Subtype.ext
        change idx.pt (e (e.symm ⟨j, i⟩)).1 (e (e.symm ⟨j, i⟩)).2 = p.1
        rw [e.apply_symm_apply, HorizPointIndexing.pt_def]
        change idx.x j i = p.1 0 at hi
        change idx.y j = p.1 1 at hj
        ext r; fin_cases r
        · simpa using hi
        · simpa using hj }
  have htri : ∀ a b : Fin Ξ.card, a ≤ b →
      MvPolynomial.eval (hΞ_equiv a : Fin 2 → F) (hQ_equiv b : MvPolynomial (Fin 2) F) =
        if a = b then 1 else 0 := by
    intro a b hab
    dsimp only [hΞ_equiv, hQ_equiv]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp [eval_horizNewtonPoly_self]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_lt hlt))]
      exact eval_horizNewtonPoly_of_invLex_lt idx (horizPairEquiv_strictMono idx hlt)
  have hsub_span : Submodule.span F (horizNewtonBasisFinset idx : Set (MvPolynomial (Fin 2) F)) ≤
      interpSpace mo Ξ := by
    rw [Submodule.span_le]
    intro q hq
    rw [Finset.mem_coe, mem_horizNewtonBasisFinset_iff] at hq
    rcases hq with ⟨j, i, rfl⟩
    rw [SetLike.mem_coe, mem_interpSpace_iff]
    intro α hα
    rw [hesc, Finset.mem_coe, mem_expLowerSet]
    rw [horizNewtonPoly_def, rawHorizNewtonPoly_def] at hα
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hα) with ⟨α₀, hα₀, α₁, hα₁, rfl⟩
    have hα₀0 : α₀ = 0 := by
      rw [MvPolynomial.C_apply] at hα₀
      exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hα₀)
    subst hα₀0
    rw [zero_add]
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hα₁) with ⟨β, hβ, γ, hγ, rfl⟩
    have hβb := support_prod_sub_X_C 1 (fun t : Fin j.1 ↦ idx.y ⟨t.1, lt_trans t.2 j.2⟩) β hβ
    have hγb := support_prod_sub_X_C 0 (fun s : Fin i.1 ↦ idx.x j ⟨s.1, lt_trans s.2 i.2⟩) γ hγ
    have ha0 : (β + γ) 0 ≤ i.1 := by
      have := hβb.2 0 (by decide)
      have := hγb.1
      simp only [Finsupp.coe_add, Pi.add_apply]
      omega
    have ha1 : (β + γ) 1 ≤ j.1 := by
      have := hβb.1
      have := hγb.2 1 (by decide)
      simp only [Finsupp.coe_add, Pi.add_apply]
      omega
    have hij_mem : (i.1, j.1) ∈ lowerSetX Ξ := by
      rw [idx.toHorizLineCover.lowerSetX_eq_lowerSetLx, mem_lowerSetLx]
      refine ⟨by simp, ?_⟩
      simp only [List.getElem_ofFn]
      have hm := idx.toHorizLineCover.m_add_one j
      rw [HorizLineCover.H_def] at hm
      have hi2 := i.2
      change i.1 ≤ idx.toHorizLineCover.m j
      omega
    exact (isLowerFinset_lowerSetX Ξ).mem_of_le hij_mem ha0 ha1
  have hli : LinearIndependent F (fun k : Fin Ξ.card ↦ (hQ_equiv k : MvPolynomial (Fin 2) F)) :=
    linearIndependent_of_triangular_eval _ _ htri
  have hspan_eq : Submodule.span F (horizNewtonBasisFinset idx : Set (MvPolynomial (Fin 2) F)) =
      interpSpace mo Ξ := by
    have hfin_rank : Module.finrank F (interpSpace mo Ξ) = Ξ.card := finrank_interpSpace mo Ξ
    have hspan_rank : Module.finrank F
        (Submodule.span F (horizNewtonBasisFinset idx : Set (MvPolynomial (Fin 2) F))) =
          Ξ.card := by
      have hrange : Set.range (fun k : Fin Ξ.card ↦ (hQ_equiv k : MvPolynomial (Fin 2) F)) =
          (horizNewtonBasisFinset idx : Set (MvPolynomial (Fin 2) F)) := by
        ext q
        simp only [Set.mem_range, Finset.mem_coe]
        exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (hQ_equiv k).2,
          fun hq ↦ ⟨hQ_equiv.symm ⟨q, hq⟩, by simp⟩⟩
      rw [← hrange]
      simpa using finrank_span_eq_card hli
    exact Submodule.eq_of_le_of_finrank_eq hsub_span (hspan_rank.trans hfin_rank.symm)
  exact ⟨⟨hspan_eq, hcard_Q, hQ_equiv, hΞ_equiv, htri⟩,
    fun q hq ↦ by
      rw [mem_horizNewtonBasisFinset_iff] at hq
      rcases hq with ⟨j, i, rfl⟩
      exact horizNewtonPoly_ne_zero idx j i,
    hdeg_set⟩

/-- For any finite point set `Ξ ⊂ F^2`, `horizNewtonBasisFinset idx` is a DRINB for `Ξ` with
respect to `MonomialOrder.lex`. -/
theorem isDRINB_horizNewtonBasisFinset_lex (Ξ : Finset (Fin 2 → F))
    (idx : HorizPointIndexing Ξ) :
    IsDRINB MonomialOrder.lex Ξ (horizNewtonBasisFinset idx) :=
  isDRINB_horizNewtonBasisFinset_of_escalier idx
    (groebnerEscalierExp_lex_eq_expLowerSet_lowerSetX Ξ)

/-- For every generalized `x`-tower set `Ξ ⊂ F^2` (including `x`-tower and quasi-`x`-tower sets),
the horizontal Newton basis `horizNewtonBasisFinset idx` is a DRINB for `Ξ` with respect to
`MonomialOrder.degLex` and `MonomialOrder.lex`. -/
theorem isDRINB_horizNewtonBasisFinset {Ξ : Finset (Fin 2 → F)}
    (hΞ : IsGeneralizedXTowerSet Ξ) (idx : HorizPointIndexing Ξ)
    {mo : MonomialOrder (Fin 2)}
    (hmo : mo = MonomialOrder.lex ∨ mo = MonomialOrder.degLex) :
    IsDRINB mo Ξ (horizNewtonBasisFinset idx) :=
  isDRINB_horizNewtonBasisFinset_of_escalier idx
    (groebnerEscalierExp_eq_expLowerSet_lowerSetX hΞ hmo)

private theorem isDRINB_vertNewtonBasisFinset_of_escalier {Ξ : Finset (Fin 2 → F)}
    (idx : VertPointIndexing Ξ) {mo : MonomialOrder (Fin 2)}
    (hesc : groebnerEscalierExp mo Ξ = (expLowerSet (lowerSetY Ξ) : Set (Fin 2 →₀ ℕ))) :
    IsDRINB mo Ξ (vertNewtonBasisFinset idx) := by
  classical
  have hinj_poly : Function.Injective (fun k : Σ i : Fin (abscissae Ξ).card,
      Fin (vertSlice Ξ (idx.x i)).card ↦ vertNewtonPoly idx k.1 k.2) := by
    intro a b hab
    have hdeg := congrArg mo.degree hab
    rw [vertNewtonPoly_degree mo idx a.1 a.2, vertNewtonPoly_degree mo idx b.1 b.2] at hdeg
    have h0 := congrFun (congrArg DFunLike.coe hdeg) 0
    have h1 := congrFun (congrArg DFunLike.coe hdeg) 1
    simp only [bivariateExp_zero_apply, bivariateExp_one_apply] at h0 h1
    have ha1 : a.1 = b.1 := Fin.ext h0
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    dsimp only at ha1 h1; subst ha1
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h1))
  have hinj_pt : Function.Injective (fun k : Σ i : Fin (abscissae Ξ).card,
      Fin (vertSlice Ξ (idx.x i)).card ↦ idx.pt k.1 k.2) := by
    intro a b hab
    have h0 : idx.x a.1 = idx.x b.1 := by
      have := congrFun hab 0
      simpa [VertPointIndexing.pt_def] using this
    have ha1 : a.1 = b.1 := idx.x.injective h0
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    dsimp only at ha1; subst ha1
    have h1 : idx.y a1 a2 = idx.y a1 b2 := by
      have := congrFun hab 1
      simpa [VertPointIndexing.pt_def] using this
    exact Sigma.ext rfl (heq_of_eq ((idx.y a1).injective h1))
  have hdeg_set : mo.degree '' (vertNewtonBasisFinset idx : Set (MvPolynomial (Fin 2) F)) =
      groebnerEscalierExp mo Ξ := by
    rw [hesc]
    ext α
    simp only [Set.mem_image, Finset.mem_coe, mem_expLowerSet]
    rw [idx.toVertLineCover.lowerSetY_eq_lowerSetLy, mem_lowerSetLy]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [mem_vertNewtonBasisFinset_iff] at hq
      rcases hq with ⟨i, j, rfl⟩
      rw [vertNewtonPoly_degree mo idx i j, bivariateExp_zero_apply, bivariateExp_one_apply]
      refine ⟨by simp, ?_⟩
      simp only [List.getElem_ofFn]
      have hn := idx.toVertLineCover.n_add_one i
      rw [VertLineCover.V_def] at hn
      have hj : j.1 < (vertSlice Ξ (idx.x i)).card := j.2
      change j.1 ≤ idx.toVertLineCover.n i
      omega
    · rintro ⟨hi, hj⟩
      have hi' : α 0 < (abscissae Ξ).card := by simpa [List.length_ofFn] using hi
      have hj' : α 1 < (vertSlice Ξ (idx.x ⟨α 0, hi'⟩)).card := by
        simp only [List.getElem_ofFn] at hj
        have hn := idx.toVertLineCover.n_add_one ⟨α 0, hi'⟩
        rw [VertLineCover.V_def] at hn
        omega
      refine ⟨vertNewtonPoly idx ⟨α 0, hi'⟩ ⟨α 1, hj'⟩,
        vertNewtonPoly_mem_vertNewtonBasisFinset idx ⟨α 0, hi'⟩ ⟨α 1, hj'⟩, ?_⟩
      rw [vertNewtonPoly_degree mo idx ⟨α 0, hi'⟩ ⟨α 1, hj'⟩, bivariateExp_apply_zero_one]
  have hcard_Q : (vertNewtonBasisFinset idx).card = Ξ.card :=
    card_vertNewtonBasisFinset idx hinj_poly
  let e := vertPairEquiv idx
  let hQ_equiv : Fin Ξ.card ≃ vertNewtonBasisFinset idx :=
    { toFun := fun k ↦ ⟨vertNewtonPoly idx (e k).1 (e k).2,
        vertNewtonPoly_mem_vertNewtonBasisFinset idx _ _⟩
      invFun := fun q ↦ e.symm (Classical.choose (mem_vertNewtonBasisFinset_sigma_iff.mp q.2))
      left_inv := fun k ↦ by
        dsimp only
        have hspec := Classical.choose_spec (mem_vertNewtonBasisFinset_sigma_iff.mp
          (vertNewtonPoly_mem_vertNewtonBasisFinset idx (e k).1 (e k).2))
        rw [hinj_poly hspec]
        exact e.symm_apply_apply k
      right_inv := fun q ↦ by
        dsimp only
        have hspec := Classical.choose_spec (mem_vertNewtonBasisFinset_sigma_iff.mp q.2)
        apply Subtype.ext
        change vertNewtonPoly idx
          (e (e.symm (Classical.choose (mem_vertNewtonBasisFinset_sigma_iff.mp q.2)))).1
          (e (e.symm (Classical.choose (mem_vertNewtonBasisFinset_sigma_iff.mp q.2)))).2 = q.1
        rw [e.apply_symm_apply]
        exact hspec }
  let hΞ_equiv : Fin Ξ.card ≃ Ξ :=
    { toFun := fun k ↦ ⟨idx.pt (e k).1 (e k).2, idx.pt_mem _ _⟩
      invFun := fun p ↦ by
        have hp0 : p.1 0 ∈ Finset.univ.map idx.x := by
          rw [idx.toVertLineCover.map_x]; exact mem_abscissae.mpr ⟨p.1, p.2, rfl⟩
        let i := Classical.choose (Finset.mem_map.mp hp0)
        have hi := (Classical.choose_spec (Finset.mem_map.mp hp0)).2
        have hp1 : p.1 1 ∈ Finset.univ.map (idx.y i) := by
          rw [idx.map_y i, mem_vertSlice]
          rw [hi, mkPt_eta]
          exact p.2
        exact e.symm ⟨i, Classical.choose (Finset.mem_map.mp hp1)⟩
      left_inv := fun k ↦ by
        dsimp only
        set p : Ξ := ⟨idx.pt (e k).1 (e k).2, idx.pt_mem _ _⟩
        have hp0 : p.1 0 ∈ Finset.univ.map idx.x := by
          rw [idx.toVertLineCover.map_x]; exact mem_abscissae.mpr ⟨p.1, p.2, rfl⟩
        let i := Classical.choose (Finset.mem_map.mp hp0)
        have hi := (Classical.choose_spec (Finset.mem_map.mp hp0)).2
        have hp1 : p.1 1 ∈ Finset.univ.map (idx.y i) := by
          rw [idx.map_y i, mem_vertSlice]
          rw [hi, mkPt_eta]
          exact p.2
        let j := Classical.choose (Finset.mem_map.mp hp1)
        have hj := (Classical.choose_spec (Finset.mem_map.mp hp1)).2
        have hpt : idx.pt i j = p.1 := by
          change idx.x i = p.1 0 at hi
          change idx.y i j = p.1 1 at hj
          rw [VertPointIndexing.pt_def]
          ext r; fin_cases r
          · simpa using hi
          · simpa using hj
        have hidx : (⟨i, j⟩ : Σ i : Fin (abscissae Ξ).card,
            Fin (vertSlice Ξ (idx.x i)).card) = e k := hinj_pt hpt
        rw [hidx]
        exact e.symm_apply_apply k
      right_inv := fun p ↦ by
        dsimp only
        have hp0 : p.1 0 ∈ Finset.univ.map idx.x := by
          rw [idx.toVertLineCover.map_x]; exact mem_abscissae.mpr ⟨p.1, p.2, rfl⟩
        let i := Classical.choose (Finset.mem_map.mp hp0)
        have hi := (Classical.choose_spec (Finset.mem_map.mp hp0)).2
        have hp1 : p.1 1 ∈ Finset.univ.map (idx.y i) := by
          rw [idx.map_y i, mem_vertSlice]
          rw [hi, mkPt_eta]
          exact p.2
        let j := Classical.choose (Finset.mem_map.mp hp1)
        have hj := (Classical.choose_spec (Finset.mem_map.mp hp1)).2
        apply Subtype.ext
        change idx.pt (e (e.symm ⟨i, j⟩)).1 (e (e.symm ⟨i, j⟩)).2 = p.1
        rw [e.apply_symm_apply, VertPointIndexing.pt_def]
        change idx.x i = p.1 0 at hi
        change idx.y i j = p.1 1 at hj
        ext r; fin_cases r
        · simpa using hi
        · simpa using hj }
  have htri : ∀ a b : Fin Ξ.card, a ≤ b →
      MvPolynomial.eval (hΞ_equiv a : Fin 2 → F) (hQ_equiv b : MvPolynomial (Fin 2) F) =
        if a = b then 1 else 0 := by
    intro a b hab
    dsimp only [hΞ_equiv, hQ_equiv]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp [eval_vertNewtonPoly_self]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_lt hlt))]
      exact eval_vertNewtonPoly_of_lex_lt idx (vertPairEquiv_strictMono idx hlt)
  have hsub_span : Submodule.span F (vertNewtonBasisFinset idx : Set (MvPolynomial (Fin 2) F)) ≤
      interpSpace mo Ξ := by
    rw [Submodule.span_le]
    intro q hq
    rw [Finset.mem_coe, mem_vertNewtonBasisFinset_iff] at hq
    rcases hq with ⟨i, j, rfl⟩
    rw [SetLike.mem_coe, mem_interpSpace_iff]
    intro α hα
    rw [hesc, Finset.mem_coe, mem_expLowerSet]
    rw [vertNewtonPoly_def, rawVertNewtonPoly_def] at hα
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hα) with ⟨α₀, hα₀, α₁, hα₁, rfl⟩
    have hα₀0 : α₀ = 0 := by
      rw [MvPolynomial.C_apply] at hα₀
      exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hα₀)
    subst hα₀0
    rw [zero_add]
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hα₁) with ⟨β, hβ, γ, hγ, rfl⟩
    have hβb := support_prod_sub_X_C 0 (fun s : Fin i.1 ↦ idx.x ⟨s.1, lt_trans s.2 i.2⟩) β hβ
    have hγb := support_prod_sub_X_C 1 (fun t : Fin j.1 ↦ idx.y i ⟨t.1, lt_trans t.2 j.2⟩) γ hγ
    have ha0 : (β + γ) 0 ≤ i.1 := by
      have := hβb.1
      have := hγb.2 0 (by decide)
      simp only [Finsupp.coe_add, Pi.add_apply]
      omega
    have ha1 : (β + γ) 1 ≤ j.1 := by
      have := hβb.2 1 (by decide)
      have := hγb.1
      simp only [Finsupp.coe_add, Pi.add_apply]
      omega
    have hij_mem : (i.1, j.1) ∈ lowerSetY Ξ := by
      rw [idx.toVertLineCover.lowerSetY_eq_lowerSetLy, mem_lowerSetLy]
      refine ⟨by simp, ?_⟩
      simp only [List.getElem_ofFn]
      have hn := idx.toVertLineCover.n_add_one i
      rw [VertLineCover.V_def] at hn
      have hj2 := j.2
      change j.1 ≤ idx.toVertLineCover.n i
      omega
    exact (isLowerFinset_lowerSetY Ξ).mem_of_le hij_mem ha0 ha1
  have hli : LinearIndependent F (fun k : Fin Ξ.card ↦ (hQ_equiv k : MvPolynomial (Fin 2) F)) :=
    linearIndependent_of_triangular_eval _ _ htri
  have hspan_eq : Submodule.span F (vertNewtonBasisFinset idx : Set (MvPolynomial (Fin 2) F)) =
      interpSpace mo Ξ := by
    have hfin_rank : Module.finrank F (interpSpace mo Ξ) = Ξ.card := finrank_interpSpace mo Ξ
    have hspan_rank : Module.finrank F
        (Submodule.span F (vertNewtonBasisFinset idx : Set (MvPolynomial (Fin 2) F))) = Ξ.card := by
      have hrange : Set.range (fun k : Fin Ξ.card ↦ (hQ_equiv k : MvPolynomial (Fin 2) F)) =
          (vertNewtonBasisFinset idx : Set (MvPolynomial (Fin 2) F)) := by
        ext q
        simp only [Set.mem_range, Finset.mem_coe]
        exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (hQ_equiv k).2,
          fun hq ↦ ⟨hQ_equiv.symm ⟨q, hq⟩, by simp⟩⟩
      rw [← hrange]
      simpa using finrank_span_eq_card hli
    exact Submodule.eq_of_le_of_finrank_eq hsub_span (hspan_rank.trans hfin_rank.symm)
  exact ⟨⟨hspan_eq, hcard_Q, hQ_equiv, hΞ_equiv, htri⟩,
    fun q hq ↦ by
      rw [mem_vertNewtonBasisFinset_iff] at hq
      rcases hq with ⟨i, j, rfl⟩
      exact vertNewtonPoly_ne_zero idx i j,
    hdeg_set⟩

/-- For any finite point set `Ξ ⊂ F^2`, `vertNewtonBasisFinset idx` is a DRINB for `Ξ` with
respect to `invLex`. -/
theorem isDRINB_vertNewtonBasisFinset_invLex (Ξ : Finset (Fin 2 → F))
    (idx : VertPointIndexing Ξ) :
    IsDRINB invLex Ξ (vertNewtonBasisFinset idx) :=
  isDRINB_vertNewtonBasisFinset_of_escalier idx
    (groebnerEscalierExp_invLex_eq_expLowerSet_lowerSetY Ξ)

/-- For every generalized `y`-tower set `Ξ ⊂ F^2` (including `y`-tower and quasi-`y`-tower sets),
the vertical Newton basis `vertNewtonBasisFinset idx` is a DRINB for `Ξ` with respect to
`TauCeti.MonomialOrder.degRevLex` and `invLex`. -/
theorem isDRINB_vertNewtonBasisFinset {Ξ : Finset (Fin 2 → F)}
    (hΞ : IsGeneralizedYTowerSet Ξ) (idx : VertPointIndexing Ξ)
    {mo : MonomialOrder (Fin 2)}
    (hmo : mo = invLex ∨ mo = TauCeti.MonomialOrder.degRevLex) :
    IsDRINB mo Ξ (vertNewtonBasisFinset idx) :=
  isDRINB_vertNewtonBasisFinset_of_escalier idx
    (groebnerEscalierExp_eq_expLowerSet_lowerSetY hΞ hmo)

/-- For any quasi-`x`-tower set `Ξ ⊂ F^2`, `{x^i y^j : (i, j) ∈ S_x(Ξ)}` is the DRIMB and
`horizNewtonBasisFinset idx` is a DRINB with respect to `MonomialOrder.degLex` and
`MonomialOrder.lex`. -/
theorem main_quasiXTowerSet_interpolation_bases {Ξ : Finset (Fin 2 → F)}
    (hx : IsQuasiXTowerSet Ξ) {mo : MonomialOrder (Fin 2)}
    (hmo : mo = MonomialOrder.lex ∨ mo = MonomialOrder.degLex) :
    IsDRIMB mo Ξ
      ((fun α : ℕ × ℕ ↦ bivariateMonomial (R := F) α.1 α.2) ''
        (lowerSetX Ξ : Set (ℕ × ℕ))) ∧
    ∀ idx : HorizPointIndexing Ξ, IsDRINB mo Ξ (horizNewtonBasisFinset idx) :=
  ⟨isDRIMB_of_isQuasiXTowerSet hx hmo, fun idx ↦ isDRINB_horizNewtonBasisFinset hx.1 idx hmo⟩

/-- For any quasi-`y`-tower set `Ξ ⊂ F^2`, `{x^i y^j : (i, j) ∈ S_y(Ξ)}` is the DRIMB and
`vertNewtonBasisFinset idx` is a DRINB with respect to `TauCeti.MonomialOrder.degRevLex` and
`invLex`. -/
theorem main_quasiYTowerSet_interpolation_bases {Ξ : Finset (Fin 2 → F)}
    (hy : IsQuasiYTowerSet Ξ) {mo : MonomialOrder (Fin 2)}
    (hmo : mo = invLex ∨ mo = TauCeti.MonomialOrder.degRevLex) :
    IsDRIMB mo Ξ
      ((fun α : ℕ × ℕ ↦ bivariateMonomial (R := F) α.1 α.2) ''
        (lowerSetY Ξ : Set (ℕ × ℕ))) ∧
    ∀ idx : VertPointIndexing Ξ, IsDRINB mo Ξ (vertNewtonBasisFinset idx) :=
  ⟨isDRIMB_of_isQuasiYTowerSet hy hmo, fun idx ↦ isDRINB_vertNewtonBasisFinset hy.1 idx hmo⟩

/-- Unified interpolation basis characterization for any quasi-tower set `Ξ ⊂ F^2`, yielding
either horizontal DRIMB/DRINB bases under `lex`/`degLex` or vertical DRIMB/DRINB bases under
`invLex`/`degRevLex`. -/
theorem main_quasiTowerSet_interpolation_bases {Ξ : Finset (Fin 2 → F)}
    (hΞ : IsQuasiTowerSet Ξ) :
    (∀ {mo : MonomialOrder (Fin 2)}, mo = MonomialOrder.lex ∨ mo = MonomialOrder.degLex →
      IsDRIMB mo Ξ
        ((fun α : ℕ × ℕ ↦ bivariateMonomial (R := F) α.1 α.2) ''
          (lowerSetX Ξ : Set (ℕ × ℕ))) ∧
      ∀ idx : HorizPointIndexing Ξ, IsDRINB mo Ξ (horizNewtonBasisFinset idx)) ∨
    (∀ {mo : MonomialOrder (Fin 2)}, mo = invLex ∨ mo = TauCeti.MonomialOrder.degRevLex →
      IsDRIMB mo Ξ
        ((fun α : ℕ × ℕ ↦ bivariateMonomial (R := F) α.1 α.2) ''
          (lowerSetY Ξ : Set (ℕ × ℕ))) ∧
      ∀ idx : VertPointIndexing Ξ, IsDRINB mo Ξ (vertNewtonBasisFinset idx)) :=
  hΞ.elim (fun hx ↦ Or.inl fun {_} hmo ↦ main_quasiXTowerSet_interpolation_bases hx hmo)
    (fun hy ↦ Or.inr fun {_} hmo ↦ main_quasiYTowerSet_interpolation_bases hy hmo)

end TowerNewtonBasesAndMain

section DRINBOrderingCounterexample

open scoped MonomialOrder

/-- The 4-point quasi-`x`-tower set `{(0,0), (1,0), (2,0), (3,1)} ⊂ ℚ^2` demonstrating that the
strict single-order DRINB condition `p_0 ≺_{grlex} p_1 ≺_{grlex} p_2 ≺_{grlex} p_3` fails for
`Q_x` under `MonomialOrder.degLex` (even though `Q_x` satisfies `IsDRINB` and is triangular under
`invLex`). -/
def drinbOrderCounterexample : Finset (Fin 2 → ℚ) :=
  {mkPt 0 0, mkPt 1 0, mkPt 2 0, mkPt 3 1}

/-- The 4-point rational configuration `drinbOrderCounterexample` is a quasi-`x`-tower set. -/
theorem isQuasiXTowerSet_drinbOrderCounterexample :
    IsQuasiXTowerSet drinbOrderCounterexample := by
  have hord : ordinates drinbOrderCounterexample = {0, 1} := by
    ext y
    simp only [mem_ordinates, drinbOrderCounterexample, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, rfl | rfl | rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨mkPt 0 0, Or.inl rfl, rfl⟩
      · exact ⟨mkPt 3 1, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
  have hs0 : horizSlice drinbOrderCounterexample 0 = {0, 1, 2} := by
    ext x
    simp only [mem_horizSlice, drinbOrderCounterexample, Finset.mem_insert,
      Finset.mem_singleton, mkPt_inj]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h⟩) <;>
        first | (norm_num at h) | norm_num
    · rintro (rfl | rfl | rfl) <;> simp
  have hs1 : horizSlice drinbOrderCounterexample 1 = {3} := by
    ext x
    simp only [mem_horizSlice, drinbOrderCounterexample, Finset.mem_insert,
      Finset.mem_singleton, mkPt_inj]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, _⟩) <;>
        first | (norm_num at h) | norm_num
    · rintro rfl; simp
  have hrow : rowCardList drinbOrderCounterexample = [3, 1] := by
    rw [rowCardList_def, hord]
    have h01 : (0 : ℚ) ∉ ({1} : Finset ℚ) := by simp
    have hc0 : ({0, 1, 2} : Finset ℚ).card = 3 := by decide
    have hc1 : ({3} : Finset ℚ).card = 1 := Finset.card_singleton 3
    have hmem : (({0, 1} : Finset ℚ).val.map (fun y ↦
        (horizSlice drinbOrderCounterexample y).card)) = ({3, 1} : Multiset ℕ) := by
      rw [Finset.insert_val_of_notMem h01, Finset.singleton_val]
      simp [hs0, hs1, hc0, hc1]
    rw [hmem]
    have hperm : List.Perm (({3, 1} : Multiset ℕ).sort (· ≥ ·)) [3, 1] := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq]; rfl
    exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) (by decide)
  have hgen : IsGeneralizedXTowerSet drinbOrderCounterexample :=
    ⟨⟨mkPt 0 0, Finset.mem_insert_self _ _⟩, by rw [hrow]; decide⟩
  rw [isQuasiXTowerSet_iff_not_subset_topHorizSlice]
  obtain ⟨c⟩ := instNonemptyHorizLineCover drinbOrderCounterexample
  have h0 : 0 < (ordinates drinbOrderCounterexample).card := by rw [hord]; decide
  have hcard0 : (c.H ⟨0, h0⟩).card = 3 := by
    have h0eq : (List.ofFn (fun k ↦ (c.H k).card))[0]? =
        (rowCardList drinbOrderCounterexample)[0]? := by rw [c.ofFn_card_H]
    rw [hrow] at h0eq
    simpa [List.getElem?_ofFn, h0] using h0eq
  have hy0 : c.y ⟨0, h0⟩ = 0 := by
    have hmem : c.y ⟨0, h0⟩ ∈ ordinates drinbOrderCounterexample := c.y_mem_ordinates ⟨0, h0⟩
    have hmem' := (Finset.ext_iff.mp hord (c.y ⟨0, h0⟩)).mp hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem'
    rcases hmem' with hy | hy
    · exact hy
    · exfalso; rw [HorizLineCover.H_def, hy, hs1] at hcard0
      simp at hcard0
  refine ⟨hgen, c, h0, mkPt 3 1, by simp [drinbOrderCounterexample], ?_⟩
  rw [HorizLineCover.H_def, hy0, hs0]
  decide

/-- There exists a horizontal point indexing on `drinbOrderCounterexample` whose canonical
horizontal Newton basis satisfies `IsDRINB MonomialOrder.degLex` yet fails
`IsStrictlyOrderedDRINB MonomialOrder.degLex`. -/
theorem not_isStrictlyOrderedDRINB_degLex_drinbOrderCounterexample :
    ∃ idx : HorizPointIndexing drinbOrderCounterexample,
      IsDRINB MonomialOrder.degLex drinbOrderCounterexample (horizNewtonBasisFinset idx) ∧
      ¬ IsStrictlyOrderedDRINB MonomialOrder.degLex drinbOrderCounterexample
          (horizNewtonBasisFinset idx) := by
  have hord : ordinates drinbOrderCounterexample = {0, 1} := by
    ext y
    simp only [mem_ordinates, drinbOrderCounterexample, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, rfl | rfl | rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨mkPt 0 0, Or.inl rfl, rfl⟩
      · exact ⟨mkPt 3 1, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
  have hs0 : horizSlice drinbOrderCounterexample 0 = {0, 1, 2} := by
    ext x
    simp only [mem_horizSlice, drinbOrderCounterexample, Finset.mem_insert,
      Finset.mem_singleton, mkPt_inj]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h⟩) <;>
        first | (norm_num at h) | norm_num
    · rintro (rfl | rfl | rfl) <;> simp
  have hs1 : horizSlice drinbOrderCounterexample 1 = {3} := by
    ext x
    simp only [mem_horizSlice, drinbOrderCounterexample, Finset.mem_insert,
      Finset.mem_singleton, mkPt_inj]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, _⟩) <;>
        first | (norm_num at h) | norm_num
    · rintro rfl; simp
  have hcard_ord : (ordinates drinbOrderCounterexample).card = 2 := by rw [hord]; decide
  let yFn : Fin (ordinates drinbOrderCounterexample).card → ℚ := fun j ↦ if j.1 = 0 then 0 else 1
  let yEmb : Fin (ordinates drinbOrderCounterexample).card ↪ ℚ :=
    ⟨yFn, fun a b hab ↦ by
      dsimp only [yFn] at hab
      have h01 : ∀ k : Fin (ordinates drinbOrderCounterexample).card, k.1 = 0 ∨ k.1 = 1 :=
        fun k ↦ by omega
      rcases h01 a with ha | ha <;> rcases h01 b with hb | hb
      · exact Fin.ext (ha.trans hb.symm)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))] at hab
        norm_num at hab
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          ite_eq_left_iff.mpr (fun h ↦ absurd hb h)] at hab
        norm_num at hab
      · exact Fin.ext (ha.trans hb.symm)⟩
  have hy_eval (k : Fin (ordinates drinbOrderCounterexample).card) :
      yEmb k = if k.1 = 0 then 0 else 1 := rfl
  have hy0 : yEmb ⟨0, by rw [hcard_ord]; decide⟩ = 0 := rfl
  have hy1 : yEmb ⟨1, by rw [hcard_ord]; decide⟩ = 1 := rfl
  let cov : HorizLineCover drinbOrderCounterexample :=
    { y := yEmb
      map_y := by
        ext z
        simp only [Finset.mem_map, Finset.mem_univ, true_and]
        rw [Finset.ext_iff.mp hord z]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨j, rfl⟩
          rw [hy_eval]
          split_ifs <;> simp
        · rintro (rfl | rfl)
          · exact ⟨⟨0, by rw [hcard_ord]; decide⟩, hy0⟩
          · exact ⟨⟨1, by rw [hcard_ord]; decide⟩, hy1⟩
      antitone_card := by
        intro a b hab
        have h01 : ∀ k : Fin (ordinates drinbOrderCounterexample).card, k.1 = 0 ∨ k.1 = 1 :=
          fun k ↦ by omega
        rcases h01 a with ha | ha <;> rcases h01 b with hb | hb
        · have : a = b := Fin.ext (ha.trans hb.symm)
          subst this; exact le_rfl
        · have ha' : yEmb a = 0 := by rw [hy_eval, ite_eq_left_iff.mpr (fun h ↦ absurd ha h)]
          have hb' : yEmb b = 1 := by
            rw [hy_eval, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
          dsimp only
          rw [ha', hb', hs0, hs1]; decide
        · exfalso
          have := Fin.le_iff_val_le_val.mp hab
          omega
        · have : a = b := Fin.ext (ha.trans hb.symm)
          subst this; exact le_rfl }
  have hc0_cov : (horizSlice drinbOrderCounterexample (cov.y ⟨0, by rw [hcard_ord]; decide⟩)).card =
      3 := by
    change (horizSlice drinbOrderCounterexample 0).card = 3
    rw [hs0]; decide
  have hc1_cov : (horizSlice drinbOrderCounterexample (cov.y ⟨1, by rw [hcard_ord]; decide⟩)).card =
      1 := by
    change (horizSlice drinbOrderCounterexample 1).card = 1
    rw [hs1]; decide
  let xEmb : ∀ j : Fin (ordinates drinbOrderCounterexample).card,
      Fin (horizSlice drinbOrderCounterexample (cov.y j)).card ↪ ℚ :=
    fun j ↦ if hj : j.1 = 0 then
      ⟨fun i ↦ (i.1 : ℚ), fun a b hab ↦ Fin.ext (Nat.cast_injective hab)⟩
    else
      ⟨fun _ ↦ 3, fun a b _ ↦ by
        have hlt : j.1 = 1 := by omega
        have hj1 : j = ⟨1, by rw [hcard_ord]; decide⟩ := Fin.ext hlt
        subst hj1
        have ha := a.2; have hb := b.2
        omega⟩
  let idx : HorizPointIndexing drinbOrderCounterexample :=
    { toHorizLineCover := cov
      x := xEmb
      map_x := fun j ↦ by
        have hj : j.1 = 0 ∨ j.1 = 1 := by omega
        rcases hj with h0 | h1
        · have hj0 : j = ⟨0, by rw [hcard_ord]; decide⟩ := Fin.ext h0
          subst hj0
          have hy : cov.y ⟨0, by rw [hcard_ord]; decide⟩ = 0 := hy0
          ext z
          simp only [Finset.mem_map, Finset.mem_univ, true_and]
          have hz_iff :
              z ∈ horizSlice drinbOrderCounterexample (cov.y ⟨0, by rw [hcard_ord]; decide⟩) ↔
                z = 0 ∨ z = 1 ∨ z = 2 := by
            rw [hy, hs0]
            simp only [Finset.mem_insert, Finset.mem_singleton]
          rw [hz_iff]
          have hx_val : ∀ t : Fin (horizSlice drinbOrderCounterexample
              (cov.y ⟨0, by rw [hcard_ord]; decide⟩)).card,
              xEmb ⟨0, by rw [hcard_ord]; decide⟩ t = (t.1 : ℚ) := fun t ↦ rfl
          constructor
          · rintro ⟨i, rfl⟩
            rw [hx_val]
            have hi : i.1 < 3 := by omega
            interval_cases i.1 <;> norm_num
          · rintro (rfl | rfl | rfl)
            · exact ⟨⟨0, by omega⟩, by rw [hx_val]; rfl⟩
            · exact ⟨⟨1, by omega⟩, by rw [hx_val]; rfl⟩
            · exact ⟨⟨2, by omega⟩, by rw [hx_val]; rfl⟩
        · have hj1 : j = ⟨1, by rw [hcard_ord]; decide⟩ := Fin.ext h1
          subst hj1
          have hy : cov.y ⟨1, by rw [hcard_ord]; decide⟩ = 1 := hy1
          ext z
          simp only [Finset.mem_map, Finset.mem_univ, true_and]
          have hz_iff :
              z ∈ horizSlice drinbOrderCounterexample (cov.y ⟨1, by rw [hcard_ord]; decide⟩) ↔
                z = 3 := by
            rw [hy, hs1]
            simp only [Finset.mem_singleton]
          rw [hz_iff]
          have hx_val : ∀ t : Fin (horizSlice drinbOrderCounterexample
              (cov.y ⟨1, by rw [hcard_ord]; decide⟩)).card,
              xEmb ⟨1, by rw [hcard_ord]; decide⟩ t = 3 := fun t ↦ by
            dsimp only [xEmb]
            rw [dite_eq_right (by simp)]
            rfl
          constructor
          · rintro ⟨i, rfl⟩; exact hx_val i
          · rintro rfl; exact ⟨⟨0, by omega⟩, hx_val _⟩ }
  refine ⟨idx, isDRINB_horizNewtonBasisFinset isQuasiXTowerSet_drinbOrderCounterexample.1 idx
      (Or.inr rfl), fun hstrict ↦ ?_⟩
  rcases hstrict with ⟨_, _, p, ξ, hp_mono, htri⟩
  have hcardXi : drinbOrderCounterexample.card = 4 := by
    rw [drinbOrderCounterexample]
    decide
  let j0 : Fin (ordinates drinbOrderCounterexample).card := ⟨0, by rw [hcard_ord]; decide⟩
  let i2 : Fin (horizSlice drinbOrderCounterexample (idx.y j0)).card :=
    ⟨2, by change 2 < (horizSlice drinbOrderCounterexample 0).card; rw [hs0]; decide⟩
  let phi20 : MvPolynomial (Fin 2) ℚ := horizNewtonPoly idx j0 i2
  have hphi20_mem : phi20 ∈ horizNewtonBasisFinset idx :=
    horizNewtonPoly_mem_horizNewtonBasisFinset idx j0 i2
  obtain ⟨kLast, hkLast⟩ := p.surjective ⟨phi20, hphi20_mem⟩
  have hkLast_eq : kLast = ⟨3, by rw [hcardXi]; decide⟩ := by
    by_contra hne
    have hlt_k : kLast < ⟨3, by rw [hcardXi]; decide⟩ := by
      have := kLast.2
      fin_cases kLast <;> simp_all
    have hord_lt := hp_mono hlt_k
    have hdeg_phi : (MonomialOrder.degLex (σ := Fin 2)).degree phi20 = bivariateExp 2 0 :=
      horizNewtonPoly_degree MonomialOrder.degLex idx j0 i2
    have hmem_other : (p ⟨3, by rw [hcardXi]; decide⟩ : MvPolynomial (Fin 2) ℚ) ∈
        horizNewtonBasisFinset idx := (p ⟨3, by rw [hcardXi]; decide⟩).2
    rw [mem_horizNewtonBasisFinset_iff] at hmem_other
    rcases hmem_other with ⟨j', i', hj'i'⟩
    have hdeg_other : (MonomialOrder.degLex (σ := Fin 2)).degree
        (p ⟨3, by rw [hcardXi]; decide⟩ : MvPolynomial (Fin 2) ℚ) = bivariateExp i'.1 j'.1 := by
      rw [← hj'i']
      exact horizNewtonPoly_degree MonomialOrder.degLex idx j' i'
    have hk_eq : (p kLast : MvPolynomial (Fin 2) ℚ) = phi20 := congrArg Subtype.val hkLast
    dsimp only at hord_lt
    rw [hk_eq, hdeg_phi, hdeg_other] at hord_lt
    change bivariateExp 2 0 ≺[MonomialOrder.degLex] bivariateExp i'.1 j'.1 at hord_lt
    rw [bivariateExp_lt_degLex_iff] at hord_lt
    have hj'_cases : j'.1 = 0 ∨ j'.1 = 1 := by omega
    rcases hj'_cases with hj0' | hj1'
    · have hi'_lt : i'.1 < 3 := by
        have hlt := i'.2
        have hj'0 : j' = j0 := Fin.ext hj0'
        have hcard' : (horizSlice drinbOrderCounterexample (idx.y j')).card = 3 :=
          (congrArg (fun k ↦ (horizSlice drinbOrderCounterexample (idx.y k)).card) hj'0).trans
            hc0_cov
        omega
      omega
    · have hi'_lt : i'.1 < 1 := by
        have hlt := i'.2
        have hj'1 : j' = ⟨1, by rw [hcard_ord]; decide⟩ := Fin.ext hj1'
        have hcard' : (horizSlice drinbOrderCounterexample (idx.y j')).card = 1 :=
          (congrArg (fun k ↦ (horizSlice drinbOrderCounterexample (idx.y k)).card) hj'1).trans
            hc1_cov
        omega
      omega
  have hk_eq : (p kLast : MvPolynomial (Fin 2) ℚ) = phi20 := congrArg Subtype.val hkLast
  have hvan (a : Fin 3) :
      MvPolynomial.eval (ξ ⟨a.1, by rw [hcardXi]; omega⟩ : Fin 2 → ℚ) phi20 = 0 := by
    have htri' := htri ⟨a.1, by rw [hcardXi]; omega⟩ kLast
      (Fin.le_iff_val_le_val.mpr (by rw [hkLast_eq]; exact le_of_lt a.2))
    have hne' : (⟨a.1, by rw [hcardXi]; omega⟩ : Fin drinbOrderCounterexample.card) ≠ kLast := by
      intro heq
      rw [hkLast_eq] at heq
      have hv := congrArg Fin.val heq
      dsimp only at hv
      omega
    rw [hk_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hne')] at htri'
    exact htri'
  have hphi20_eval (q : Fin 2 → ℚ) (hq : q ∈ drinbOrderCounterexample) :
      MvPolynomial.eval q phi20 = 0 ↔ q = mkPt 0 0 ∨ q = mkPt 1 0 := by
    have hx_val0 : ∀ t : Fin (horizSlice drinbOrderCounterexample (idx.y j0)).card,
        idx.x j0 t = (t.1 : ℚ) := fun t ↦ rfl
    have hx0 : idx.x j0 ⟨0, by rw [hc0_cov]; decide⟩ = 0 := by rw [hx_val0]; rfl
    have hx1 : idx.x j0 ⟨1, by rw [hc0_cov]; decide⟩ = 1 := by rw [hx_val0]; rfl
    have hraw : rawHorizNewtonPoly idx j0 i2 =
        (MvPolynomial.X 0 - MvPolynomial.C (0 : ℚ)) *
          (MvPolynomial.X 0 - MvPolynomial.C (1 : ℚ)) := by
      change (∏ t : Fin 0, (MvPolynomial.X 1 - MvPolynomial.C (idx.y ⟨t.1, by omega⟩))) *
          (∏ s : Fin 2, (MvPolynomial.X 0 -
            MvPolynomial.C (idx.x j0 ⟨s.1, by rw [hc0_cov]; omega⟩))) = _
      simp only [Fin.prod_univ_zero, one_mul, Fin.prod_univ_two, Fin.val_zero, Fin.val_one]
      rw [hx0, hx1]
    have hnz : MvPolynomial.eval (idx.pt j0 i2) (rawHorizNewtonPoly idx j0 i2) ≠ 0 :=
      eval_rawHorizNewtonPoly_self idx j0 i2
    have heval_iff : MvPolynomial.eval q phi20 = 0 ↔
        MvPolynomial.eval q (rawHorizNewtonPoly idx j0 i2) = 0 := by
      dsimp only [phi20]
      rw [horizNewtonPoly_def]
      simp only [map_mul, MvPolynomial.eval_C, mul_eq_zero, inv_eq_zero, or_iff_right hnz]
    rw [heval_iff, hraw]
    simp only [map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, mul_eq_zero, sub_eq_zero]
    simp only [drinbOrderCounterexample, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  have hmem0 : (ξ ⟨0, by rw [hcardXi]; decide⟩ : Fin 2 → ℚ) = mkPt 0 0 ∨
      (ξ ⟨0, by rw [hcardXi]; decide⟩ : Fin 2 → ℚ) = mkPt 1 0 :=
    (hphi20_eval _ (ξ ⟨0, by rw [hcardXi]; decide⟩).2).mp (hvan 0)
  have hmem1 : (ξ ⟨1, by rw [hcardXi]; decide⟩ : Fin 2 → ℚ) = mkPt 0 0 ∨
      (ξ ⟨1, by rw [hcardXi]; decide⟩ : Fin 2 → ℚ) = mkPt 1 0 :=
    (hphi20_eval _ (ξ ⟨1, by rw [hcardXi]; decide⟩).2).mp (hvan 1)
  have hmem2 : (ξ ⟨2, by rw [hcardXi]; decide⟩ : Fin 2 → ℚ) = mkPt 0 0 ∨
      (ξ ⟨2, by rw [hcardXi]; decide⟩ : Fin 2 → ℚ) = mkPt 1 0 :=
    (hphi20_eval _ (ξ ⟨2, by rw [hcardXi]; decide⟩).2).mp (hvan 2)
  have hinj01 : (ξ ⟨0, by rw [hcardXi]; decide⟩ : Fin 2 → ℚ) ≠
      ξ ⟨1, by rw [hcardXi]; decide⟩ :=
    fun h ↦ by have := Fin.ext_iff.mp (ξ.injective (Subtype.ext h)); simp at this
  have hinj02 : (ξ ⟨0, by rw [hcardXi]; decide⟩ : Fin 2 → ℚ) ≠
      ξ ⟨2, by rw [hcardXi]; decide⟩ :=
    fun h ↦ by have := Fin.ext_iff.mp (ξ.injective (Subtype.ext h)); simp at this
  have hinj12 : (ξ ⟨1, by rw [hcardXi]; decide⟩ : Fin 2 → ℚ) ≠
      ξ ⟨2, by rw [hcardXi]; decide⟩ :=
    fun h ↦ by have := Fin.ext_iff.mp (ξ.injective (Subtype.ext h)); simp at this
  rcases hmem0 with h0 | h0 <;> rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
  · exact hinj01 (h0.trans h1.symm)
  · exact hinj01 (h0.trans h1.symm)
  · exact hinj02 (h0.trans h2.symm)
  · exact hinj12 (h1.trans h2.symm)
  · exact hinj12 (h1.trans h2.symm)
  · exact hinj02 (h0.trans h2.symm)
  · exact hinj01 (h0.trans h1.symm)
  · exact hinj01 (h0.trans h1.symm)

end DRINBOrderingCounterexample

end Papers.arxiv_1003_2493
