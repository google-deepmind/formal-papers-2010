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

public import Papers.arxiv_1003_2493.XTowerGroebnerBasis
import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
import Mathlib.Tactic

/-!
# Derived-Tower Ideal Quotients and Reduced Gröbner Bases of Quasi-Tower Sets

This module formalizes the ideal-quotient and reduced-Gröbner-basis reduction from the proof of
Theorem 10 (`DWZL2010.tex:595–696`) in Tian Dong, Xiaoying Wang, Shugong Zhang, and Peng Li,
*Bivariate Quasi-Tower Sets and Their Associated Lagrange Interpolation Bases*
(`arXiv:1003.2493v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1003_2493.vanishingIdeal_eq_colon_of_isDerivedXTowerBase`: ideal-quotient
  identities `I(Ξ) = I(Ξ ∪ B) : I(B) = I(Ξ ∪ B) : ⟨Y - y_B⟩` for any horizontal derived-tower
  base `B` on `Y = y_B` (combining Lemma 8 and Lemma 7(ii),(v)).
* `Papers.arxiv_1003_2493.reducedGroebnerBasis_degLex_of_isDerivedXTowerBase`,
  `Papers.arxiv_1003_2493.reducedGroebnerBasis_degLex_of_isQuasiXTowerSet`: exact reduced
  `MonomialOrder.degLex` Gröbner basis `{g_2 / (Y - y_B), ..., g_{ν+2} / (Y - y_B)}` of a
  quasi-`x`-tower set `Ξ` obtained from a derived `x`-tower set `Ξ ∪ B` via Lemmas 7, 8, and 9,
  over any field `F`.

## Source correspondence

Corresponds to `DWZL2010.tex`:
* Section 4, proof of Theorem 10 (lines 595–696):
  `vanishingIdeal_eq_colon_of_isDerivedXTowerBase`,
  `reducedGroebnerBasis_degLex_of_isDerivedXTowerBase`,
  `reducedGroebnerBasis_degLex_of_isQuasiXTowerSet`.

## Formalization notes

* See `Papers/arxiv_1003_2493/README.md` (`## Formalization Notes`) regarding Corollary 5:
  whereas infinitely many derived tower sets require `[Infinite F]`, a single derived `x`-tower set
  `Ξ ∪ B` exists over any field `F` (`exists_isDerivedXTowerBase_of_isQuasiXTowerSet`), so the
  ideal-quotient reduction `I(Ξ) = I(Ξ ∪ B) : ⟨Y - y_B⟩` holds unconditionally over arbitrary
  `[Field F]`.
-/

@[expose] public section

namespace Papers.arxiv_1003_2493

section QuasiTowerGroebnerBasis

open scoped MonomialOrder

variable {F : Type*} [Field F]

/-- Ideal-quotient identities `I(Ξ) = I(Ξ ∪ B) : I(B) = I(Ξ ∪ B) : ⟨Y - y_B⟩` for a point set `Ξ`
and horizontal derived-tower base `B` on `Y = y_B`. -/
theorem vanishingIdeal_eq_colon_of_isDerivedXTowerBase [DecidableEq (Fin 2 → F)]
    {Ξ B : Finset (Fin 2 → F)} (hB : IsDerivedXTowerBase Ξ B) {yB : F}
    (hordB : ordinates B = {yB}) :
    MvPolynomial.vanishingIdeal F (Ξ : Set (Fin 2 → F)) =
        (MvPolynomial.vanishingIdeal F
          ((Ξ ∪ B : Finset (Fin 2 → F)) : Set (Fin 2 → F))).colon
            (MvPolynomial.vanishingIdeal F (B : Set (Fin 2 → F))) ∧
      MvPolynomial.vanishingIdeal F (Ξ : Set (Fin 2 → F)) =
        (MvPolynomial.vanishingIdeal F
          ((Ξ ∪ B : Finset (Fin 2 → F)) : Set (Fin 2 → F))).colon
            (Ideal.span {MvPolynomial.X (1 : Fin 2) - MvPolynomial.C yB} :
              Ideal (MvPolynomial (Fin 2) F)) := by
  have hsdiff : (Ξ ∪ B) \ B = Ξ := Finset.union_sdiff_cancel_right hB.2.1
  have hcolB : MvPolynomial.vanishingIdeal F (Ξ : Set (Fin 2 → F)) =
      (MvPolynomial.vanishingIdeal F
        ((Ξ ∪ B : Finset (Fin 2 → F)) : Set (Fin 2 → F))).colon
          (MvPolynomial.vanishingIdeal F (B : Set (Fin 2 → F))) := by
    rw [vanishingIdeal_colon_vanishingIdeal, hsdiff]
  have hBset : (B : Set (Fin 2 → F)) = (fun x ↦ mkPt x yB) '' (abscissae B : Set F) := by
    ext p
    simp only [Finset.mem_coe, Set.mem_image, mem_abscissae]
    constructor
    · intro hpB
      have hp1 : p 1 ∈ ordinates B := mem_ordinates.mpr ⟨p, hpB, rfl⟩
      rw [hordB, Finset.mem_singleton] at hp1
      exact ⟨p 0, ⟨p, hpB, rfl⟩, by rw [← hp1, mkPt_eta]⟩
    · rintro ⟨x, ⟨q, hqB, rfl⟩, rfl⟩
      have hq1 : q 1 ∈ ordinates B := mem_ordinates.mpr ⟨q, hqB, rfl⟩
      rw [hordB, Finset.mem_singleton] at hq1
      rwa [← hq1, mkPt_eta]
  have hIB : MvPolynomial.vanishingIdeal F (B : Set (Fin 2 → F)) =
      Ideal.span {sliceVanishingPoly 0 (abscissae B),
        MvPolynomial.X (1 : Fin 2) - MvPolynomial.C yB} := by
    rw [hBset, vanishingIdeal_horizLine_eq_span]
  have hg0_mem : sliceVanishingPoly 0 (abscissae B) ∈
      MvPolynomial.vanishingIdeal F ((Ξ ∪ B : Finset (Fin 2 → F)) : Set (Fin 2 → F)) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro p hp
    change MvPolynomial.eval p (sliceVanishingPoly 0 (abscissae B)) = 0
    rw [eval_sliceVanishingPoly_eq_zero_iff]
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hp) with hpΞ | hpB
    · exact hB.2.2.2 (mem_abscissae.mpr ⟨p, hpΞ, rfl⟩)
    · exact mem_abscissae.mpr ⟨p, hpB, rfl⟩
  refine ⟨hcolB, hcolB.trans ?_⟩
  rw [hIB]
  ext f
  simp only [Submodule.mem_colon, SetLike.mem_coe]
  constructor
  · intro hf q hq
    exact hf q (Ideal.span_mono (Set.subset_insert _ _) hq)
  · intro hf q hq
    let I' := MvPolynomial.vanishingIdeal F ((Ξ ∪ B : Finset (Fin 2 → F)) : Set (Fin 2 → F))
    change f * q ∈ I'
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [mul_add]; exact I'.add_mem hu hv)
      (fun a u _ hu ↦ by
        change f * (a * u) ∈ I'
        have hmul : f * (a * u) = a * (f * u) := by ring
        rw [hmul]; exact Ideal.mul_mem_left I' a hu) hq
    intro r hr
    rcases hr with rfl | hr
    · exact Ideal.mul_mem_left I' f hg0_mem
    · rw [Set.mem_singleton_iff.mp hr]
      exact hf _ (Ideal.subset_span rfl)

/-- Derived-tower Gröbner-basis quotient reduction: for any quasi-`x`-tower set `Ξ` and horizontal
derived-tower base `B` on `Y = y_B`, if `G` is the `degLex`-decreasing reduced Gröbner basis of
`Ξ ∪ B`, then `I(Ξ ∪ B) ⊓ ⟨Y - y_B⟩ = ⟨G.tail⟩`, dividing each polynomial of `G.tail` by
`Y - y_B` yields a list `G'` spanning `I(Ξ) = I(Ξ ∪ B) : ⟨Y - y_B⟩`, and `{g' | g' ∈ G'}` is the
reduced `MonomialOrder.degLex` Gröbner basis of `I(Ξ)`. -/
theorem reducedGroebnerBasis_degLex_of_isDerivedXTowerBase [DecidableEq (Fin 2 → F)]
    {Ξ B : Finset (Fin 2 → F)} (hΞ : IsQuasiXTowerSet Ξ) (hB : IsDerivedXTowerBase Ξ B)
    {yB : F} (hordB : ordinates B = {yB}) :
    ∃ (G G' : List (MvPolynomial (Fin 2) F)),
      let Ξ' := Ξ ∪ B
      let lin : MvPolynomial (Fin 2) F := MvPolynomial.X 1 - MvPolynomial.C yB
      (MonomialOrder.degLex (σ := Fin 2)).IsReducedGroebnerBasis {g | g ∈ G}
        (MvPolynomial.vanishingIdeal F (Ξ' : Set (Fin 2 → F))) ∧
      G.tail = G'.map (lin * ·) ∧
      MvPolynomial.vanishingIdeal F (Ξ' : Set (Fin 2 → F)) ⊓ Ideal.span {lin} =
        Ideal.span {g | g ∈ G.tail} ∧
      MvPolynomial.vanishingIdeal F (Ξ : Set (Fin 2 → F)) = Ideal.span {g' | g' ∈ G'} ∧
      G'.length = (ordinates Ξ).card + 1 ∧
      (MonomialOrder.degLex (σ := Fin 2)).IsReducedGroebnerBasis {g' | g' ∈ G'}
        (MvPolynomial.vanishingIdeal F (Ξ : Set (Fin 2 → F))) := by
  classical
  set Ξ' : Finset (Fin 2 → F) := Ξ ∪ B
  set lin : MvPolynomial (Fin 2) F := MvPolynomial.X 1 - MvPolynomial.C yB
  let mo : MonomialOrder (Fin 2) := MonomialOrder.degLex
  have hΞ' : IsXTowerSet Ξ' := isXTowerSet_union_of_isQuasiXTowerSet hΞ hB
  have hyB_notin : yB ∉ ordinates Ξ := by
    intro hyB
    obtain ⟨p, hpΞ, hp1⟩ := mem_ordinates.mp hyB
    obtain ⟨q, hqB, hq0⟩ := mem_abscissae.mp (hB.2.2.2 (mem_abscissae.mpr ⟨p, hpΞ, rfl⟩))
    have hq1 : q 1 = yB := Finset.mem_singleton.mp (hordB ▸ mem_ordinates.mpr ⟨q, hqB, rfl⟩)
    have hpq : p = q := by rw [← mkPt_eta p, ← mkPt_eta q, hp1, hq1, hq0]
    exact Finset.disjoint_left.mp hB.2.1 hpΞ (hpq ▸ hqB)
  have hord_union : ordinates Ξ' = insert yB (ordinates Ξ) := by
    ext y
    simp only [Ξ', mem_ordinates, Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ⟨p, hpΞ | hpB, rfl⟩
      · exact Or.inr ⟨p, hpΞ, rfl⟩
      · exact Or.inl (Finset.mem_singleton.mp (hordB ▸ mem_ordinates.mpr ⟨p, hpB, rfl⟩))
    · rintro (rfl | ⟨p, hpΞ, rfl⟩)
      · obtain ⟨p, hpB⟩ := hB.1
        exact ⟨p, Or.inr hpB, Finset.mem_singleton.mp (hordB ▸ mem_ordinates.mpr ⟨p, hpB, rfl⟩)⟩
      · exact ⟨p, Or.inl hpΞ, rfl⟩
  have hcard_ord' : (ordinates Ξ').card = (ordinates Ξ).card + 1 := by
    rw [hord_union, Finset.card_insert_of_notMem hyB_notin]
  have h0Ξ : 0 < (ordinates Ξ).card := Finset.card_pos.mpr (ordinates_nonempty_iff.mpr hΞ.nonempty)
  have h0' : 0 < (ordinates Ξ').card := by omega
  obtain ⟨c'⟩ := instNonemptyHorizLineCover Ξ'
  have hstrict' : StrictAnti (fun j ↦ (c'.H j).card) :=
    ((isGeneralizedXTowerSet_iff_strictAnti c').mp hΞ'.isGeneralizedXTowerSet).2
  have hslice_yB : horizSlice Ξ' yB = abscissae B := by
    ext x
    simp only [Ξ', mem_horizSlice, Finset.mem_union, mem_abscissae]
    constructor
    · rintro (hΞx | hBx)
      · exact absurd (mem_ordinates.mpr ⟨mkPt x yB, hΞx, rfl⟩) hyB_notin
      · exact ⟨mkPt x yB, hBx, rfl⟩
    · rintro ⟨p, hpB, rfl⟩
      have hp1 : p 1 = yB := Finset.mem_singleton.mp (hordB ▸ mem_ordinates.mpr ⟨p, hpB, rfl⟩)
      exact Or.inr (by rwa [← hp1, mkPt_eta])
  have hy0_eq : c'.y ⟨0, h0'⟩ = yB := by
    obtain ⟨_, c₀, h0₀, p₀, hp₀, hp₀not⟩ := isQuasiXTowerSet_iff_not_subset_topHorizSlice.mp hΞ
    have hH0_lt : ∀ y ∈ ordinates Ξ, (horizSlice Ξ y).card < (abscissae B).card := fun y hy ↦ by
      have hy_mem : y ∈ Finset.univ.map c₀.y := by rwa [c₀.map_y]
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy_mem
      have hj_le : (c₀.H j).card ≤ (c₀.H ⟨0, h0₀⟩).card :=
        c₀.antitone_card (Fin.le_iff_val_le_val.mpr (Nat.zero_le j.1))
      have hss : c₀.H ⟨0, h0₀⟩ ⊂ abscissae B :=
        ⟨(horizSlice_subset_abscissae Ξ _).trans hB.2.2.2, fun hsup ↦
          hp₀not (hsup (hB.2.2.2 (mem_abscissae.mpr ⟨p₀, hp₀, rfl⟩)))⟩
      exact lt_of_le_of_lt hj_le (Finset.card_lt_card hss)
    have hyB_ord' : yB ∈ Finset.univ.map c'.y := by
      rw [c'.map_y, hord_union]; exact Finset.mem_insert_self _ _
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hyB_ord'
    have hk0 : k = ⟨0, h0'⟩ := by
      by_contra hne
      have hlt : (⟨0, h0'⟩ : Fin (ordinates Ξ').card) < k :=
        Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hz ↦ hne (Fin.ext hz))
      have hcard_lt := hstrict' hlt
      have hy0_mem : c'.y ⟨0, h0'⟩ ∈ insert yB (ordinates Ξ) :=
        hord_union ▸ c'.y_mem_ordinates ⟨0, h0'⟩
      rcases Finset.mem_insert.mp hy0_mem with heq | hyΞ
      · exact hne (c'.y.injective (hk.trans heq.symm))
      · have hslice_old : c'.H ⟨0, h0'⟩ = horizSlice Ξ (c'.y ⟨0, h0'⟩) := by
          ext x
          simp only [HorizLineCover.H_def, Ξ', mem_horizSlice, Finset.mem_union]
          refine ⟨fun h ↦ h.elim id fun hBx ↦ ?_, Or.inl⟩
          have hy1 : c'.y ⟨0, h0'⟩ = yB :=
            Finset.mem_singleton.mp (hordB ▸ mem_ordinates.mpr ⟨mkPt x _, hBx, rfl⟩)
          exact absurd (hy1 ▸ hyΞ) hyB_notin
        have h1 := hH0_lt _ hyΞ
        have h2 : c'.H k = abscissae B := by rw [HorizLineCover.H_def, hk, hslice_yB]
        dsimp only at hcard_lt
        rw [hslice_old, h2] at hcard_lt
        omega
    rw [← hk, hk0]
  obtain ⟨G, hrgbG, hpwG, hlenG, hpropsG⟩ := reducedGroebnerBasis_degLex_xTowerSet hΞ' c'
  obtain ⟨hG0, hGs, hGmid, _⟩ := hpropsG h0'
  have hlin_eq : MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (c'.y ⟨0, h0'⟩) = lin := by
    rw [hy0_eq]
  have hlin_mon : mo.Monic lin ∧ mo.degree lin = bivariateExp 0 1 := by
    have hmd := sliceVanishingPoly_monic_and_degree mo 1 {yB}
    refine ⟨by simpa [sliceVanishingPoly_def] using hmd.2, ?_⟩
    have hd : mo.degree lin = Finsupp.single 1 1 := by simpa [sliceVanishingPoly_def] using hmd.1
    rw [hd]; ext s; fin_cases s <;> simp
  have hlin_ne : lin ≠ 0 := hlin_mon.1.ne_zero
  have htail_div : ∀ g ∈ G.tail, lin ∣ g := by
    intro g hg
    have hlen_pos : 0 < G.length := by omega
    have htail_mem : ∃ idx : ℕ, ∃ hidx : idx + 1 < G.length, G[idx + 1]'hidx = g := by
      cases hG_cases : G with
      | nil => simp [hG_cases] at hlen_pos
      | cons g0 tl =>
        simp only [hG_cases, List.tail_cons] at hg
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hg
        exact ⟨idx, by simp; omega, by simp⟩
    obtain ⟨idx, hidx, rfl⟩ := htail_mem
    by_cases hlt : idx + 1 < (ordinates Ξ').card
    · obtain ⟨gj, hgj_eq, hgj_span, _, _⟩ := hGmid ⟨idx + 1, hlt⟩ (Nat.succ_pos idx)
      rw [List.getElem?_eq_getElem hidx] at hgj_eq
      injection hgj_eq with hgj_eq'
      rw [← hgj_eq', hlin_eq, Ideal.mem_span_singleton] at hgj_span
      exact hgj_span
    · have heq_end : idx + 1 = (ordinates Ξ').card := by omega
      have hgs_eq := hGs
      rw [← heq_end, List.getElem?_eq_getElem hidx] at hgs_eq
      injection hgs_eq with hgs_eq'
      rw [hgs_eq', sliceVanishingPoly_def, hord_union, Finset.prod_insert hyB_notin]
      exact ⟨_, rfl⟩
  let divLin : MvPolynomial (Fin 2) F → MvPolynomial (Fin 2) F := fun g ↦
    if h : lin ∣ g then Classical.choose h else 0
  have hdivLin_spec : ∀ {g : MvPolynomial (Fin 2) F}, lin ∣ g → lin * divLin g = g := by
    intro g hg
    dsimp only [divLin]
    rw [dite_eq_left hg]
    exact (Classical.choose_spec hg).symm
  let G' : List (MvPolynomial (Fin 2) F) := G.tail.map divLin
  have htail_map : G.tail = G'.map (lin * ·) := by
    refine List.ext_getElem (by simp [G']) fun k hk1 hk2 ↦ ?_
    simp only [G', List.getElem_map]
    exact (hdivLin_spec (htail_div _ (List.getElem_mem hk1))).symm
  let I' := MvPolynomial.vanishingIdeal F (Ξ' : Set (Fin 2 → F))
  let J := Ideal.span {g | g ∈ G.tail}
  have hJ_le : J ≤ I' ⊓ Ideal.span {lin} := by
    rw [Ideal.span_le]
    intro g hg
    have hgG : g ∈ G := List.mem_of_mem_tail hg
    exact ⟨hrgbG.isGroebnerBasis.subset hgG, Ideal.mem_span_singleton.mpr (htail_div g hg)⟩
  have hinf_eq : I' ⊓ Ideal.span {lin} = J := by
    refine le_antisymm (fun f hf ↦ ?_) hJ_le
    let r₀ := (mo.isGroebnerBasis_self J).normalForm
      (fun _ _ hp ↦ mo.isUnit_leadingCoeff.2 hp) f
    have hsubJ : f - r₀ ∈ J := (mo.isGroebnerBasis_self J).sub_normalForm_mem _ f
    have hr₀_std : r₀ ∈ MvPolynomial.restrictSupport F (mo.standardMonomials J) :=
      (mo.isGroebnerBasis_self J).normalForm_mem_restrictSupport _ f
    have hr₀_mem : r₀ ∈ I' ⊓ Ideal.span {lin} := by
      have heq : r₀ = f - (f - r₀) := by ring
      rw [heq]
      exact Submodule.sub_mem _ hf (hJ_le hsubJ)
    have hr₀_zero : r₀ = 0 := by
      by_contra hr₀_ne
      obtain ⟨h, hr₀_eq⟩ := Ideal.mem_span_singleton.mp hr₀_mem.2
      have hh_ne : h ≠ 0 := fun hh0 ↦ hr₀_ne (by rw [hr₀_eq, hh0, mul_zero])
      have hdeg_r₀ : mo.degree r₀ = bivariateExp 0 1 + mo.degree h := by
        rw [hr₀_eq, mo.degree_mul hlin_ne hh_ne, hlin_mon.2]
      have hr₀_deg1 : 1 ≤ (mo.degree r₀) 1 := by
        rw [hdeg_r₀]; simp
      obtain ⟨g, hgG, hdeg_le⟩ :=
        hrgbG.isGroebnerBasis.exists_degree_le_degree hr₀_mem.1 hr₀_ne
      have hex_tail : ∃ gt ∈ G.tail, mo.degree gt ≤ mo.degree r₀ := by
        cases hG_cases : G with
        | nil => simp [hG_cases] at hgG
        | cons g0 tl =>
          rw [hG_cases] at hgG
          rcases List.mem_cons.mp hgG with hg_eq | hgtl
          · have hg0_eq : g = sliceVanishingPoly 0 (c'.H ⟨0, h0'⟩) := by
              rw [hG_cases] at hG0
              have hg0' : g0 = sliceVanishingPoly 0 (c'.H ⟨0, h0'⟩) := by simpa using hG0
              exact hg_eq.trans hg0'
            have hg0_deg : mo.degree g = bivariateExp (c'.m ⟨0, h0'⟩ + 1) 0 := by
              rw [hg0_eq, (sliceVanishingPoly_monic_and_degree mo 0 _).1]
              have hm0 := c'.m_add_one ⟨0, h0'⟩
              ext s; fin_cases s <;> simp [hm0]
            have h1_lt : 1 < (ordinates Ξ').card := by omega
            obtain ⟨g1, hg1_eq, _, _, hg1_deg⟩ := hGmid ⟨1, h1_lt⟩ Nat.one_pos
            have hg1_tl : g1 ∈ tl := by
              have hidx1 : 1 < G.length := by omega
              rw [List.getElem?_eq_getElem hidx1] at hg1_eq
              injection hg1_eq with hg1_eq'
              have hget1 : G[1]'hidx1 ∈ tl := by
                simp only [hG_cases, List.getElem_cons_succ]
                exact List.getElem_mem _
              simpa [hg1_eq'] using hget1
            refine ⟨g1, by simpa using hg1_tl, ?_⟩
            rw [hg1_deg, ← bivariateExp_apply_zero_one (mo.degree r₀), bivariateExp_le_iff]
            have hle0 := hdeg_le.2 0
            rw [hg0_deg, bivariateExp_zero_apply] at hle0
            change c'.m ⟨0, h0'⟩ + 1 ≤ (mo.degree r₀) 0 at hle0
            have hm1_lt : c'.m ⟨1, h1_lt⟩ < c'.m ⟨0, h0'⟩ := by
              have hc_lt := hstrict' (Fin.lt_def.mpr Nat.zero_lt_one :
                (⟨0, h0'⟩ : Fin (ordinates Ξ').card) < ⟨1, h1_lt⟩)
              have hm0 := c'.m_add_one ⟨0, h0'⟩
              have hm1 := c'.m_add_one ⟨1, h1_lt⟩
              dsimp only at hc_lt
              omega
            change c'.m ⟨1, h1_lt⟩ + 1 ≤ (mo.degree r₀) 0 ∧ 1 ≤ (mo.degree r₀) 1
            exact ⟨by omega, hr₀_deg1⟩
          · exact ⟨g, by simpa using hgtl, hdeg_le.2⟩
      obtain ⟨gt, hgt_tl, hgt_le⟩ := hex_tail
      have hgt_G : gt ∈ G := List.mem_of_mem_tail hgt_tl
      have hgt_J : gt ∈ J := Ideal.subset_span hgt_tl
      have hstd_r₀ : mo.degree r₀ ∈ mo.standardMonomials J :=
        (MvPolynomial.mem_restrictSupport_iff F).1 hr₀_std (mo.degree_mem_support hr₀_ne)
      exact MonomialOrder.mem_standardMonomials_iff.mp hstd_r₀ gt hgt_J
        (hrgbG.ne_zero gt hgt_G) hgt_le
    rw [hr₀_zero, sub_zero] at hsubJ
    exact hsubJ
  have hcol := (vanishingIdeal_eq_colon_of_isDerivedXTowerBase hB hordB).2
  have himg_set : (lin * ·) '' {g' | g' ∈ G'} = {g | g ∈ G.tail} := by
    rw [htail_map]
    ext x; simp
  have hspan_IΞ : MvPolynomial.vanishingIdeal F (Ξ : Set (Fin 2 → F)) =
      Ideal.span {g' | g' ∈ G'} := by
    rw [hcol]
    exact colon_singleton_eq_span_of_inf_eq_span hlin_ne (hinf_eq.trans (by rw [himg_set]))
  have hlenG' : G'.length = (ordinates Ξ).card + 1 := by
    dsimp only [G']
    rw [List.length_map, List.length_tail, hlenG, hcard_ord']
    omega
  have hG'_props : ∀ g' ∈ G', g' ∈ MvPolynomial.vanishingIdeal F (Ξ : Set (Fin 2 → F)) ∧
      mo.Monic g' ∧ mo.degree (lin * g') = bivariateExp 0 1 + mo.degree g' ∧
      lin * g' ∈ G.tail := by
    intro g' hg'
    obtain ⟨g, hg_tl, rfl⟩ := List.mem_map.mp hg'
    have hmul_eq : lin * divLin g = g := hdivLin_spec (htail_div g hg_tl)
    have hgG : g ∈ G := List.mem_of_mem_tail hg_tl
    have hg_mon : mo.Monic g := hrgbG.monic g hgG
    have hg'_ne : divLin g ≠ 0 := fun h0 ↦ hg_mon.ne_zero (by rw [← hmul_eq, h0, mul_zero])
    have hdeg_mul : mo.degree (lin * divLin g) = bivariateExp 0 1 + mo.degree (divLin g) := by
      rw [mo.degree_mul hlin_ne hg'_ne, hlin_mon.2]
    have hlc_mul : mo.leadingCoeff (lin * divLin g) =
        mo.leadingCoeff lin * mo.leadingCoeff (divLin g) :=
      mo.leadingCoeff_mul
    rw [hmul_eq, hg_mon.leadingCoeff_eq_one, hlin_mon.1.leadingCoeff_eq_one, one_mul] at hlc_mul
    have hmon' : mo.Monic (divLin g) := hlc_mul.symm
    have hmem' : divLin g ∈ MvPolynomial.vanishingIdeal F (Ξ : Set (Fin 2 → F)) := by
      rw [hspan_IΞ]
      exact Ideal.subset_span (List.mem_map_of_mem hg_tl)
    exact ⟨hmem', hmon', hdeg_mul, hmul_eq.symm ▸ hg_tl⟩
  have hpw_tail : G.tail.Pairwise (fun g₁ g₂ ↦ mo.degree g₂ ≺[mo] mo.degree g₁) := by
    cases hG_cases : G with
    | nil => simp
    | cons g0 tl =>
      rw [hG_cases] at hpwG
      exact (List.pairwise_cons.mp hpwG).2
  have hpw_G' : G'.Pairwise fun g₁ g₂ ↦
      ¬ mo.degree g₁ ≤ mo.degree g₂ ∧ ¬ mo.degree g₂ ≤ mo.degree g₁ := by
    have hget_tail := List.pairwise_iff_getElem.mp hpw_tail
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    dsimp only [G'] at ha hb ⊢
    rw [List.length_map] at ha hb
    simp only [List.getElem_map]
    set ga := G.tail[a]'ha
    set gb := G.tail[b]'hb
    have hga_eq : lin * divLin ga = ga := hdivLin_spec (htail_div ga (List.getElem_mem _))
    have hgb_eq : lin * divLin gb = gb := hdivLin_spec (htail_div gb (List.getElem_mem _))
    have hgaG : ga ∈ G := List.mem_of_mem_tail (List.getElem_mem _)
    have hgbG : gb ∈ G := List.mem_of_mem_tail (List.getElem_mem _)
    have hne_ab : ga ≠ gb := fun heq ↦
      (hget_tail a b ha hb hab).ne (congrArg (mo.toSyn ∘ mo.degree) heq.symm)
    have hnot1 : ¬ mo.degree ga ≤ mo.degree gb := fun hle ↦
      hrgbG.not_degree_le gb hgbG _ (mo.degree_mem_support (hrgbG.ne_zero gb hgbG))
        ga hgaG hne_ab hle
    have hnot2 : ¬ mo.degree gb ≤ mo.degree ga := fun hle ↦
      hrgbG.not_degree_le ga hgaG _ (mo.degree_mem_support (hrgbG.ne_zero ga hgaG))
        gb hgbG (fun heq ↦ hne_ab heq.symm) hle
    have hda : mo.degree ga = bivariateExp 0 1 + mo.degree (divLin ga) := by
      conv_lhs => rw [← hga_eq]
      exact (hG'_props _ (List.mem_map_of_mem (List.getElem_mem _))).2.2.1
    have hdb : mo.degree gb = bivariateExp 0 1 + mo.degree (divLin gb) := by
      conv_lhs => rw [← hgb_eq]
      exact (hG'_props _ (List.mem_map_of_mem (List.getElem_mem _))).2.2.1
    refine ⟨fun hle ↦ hnot1 ?_, fun hle ↦ hnot2 ?_⟩
    · rw [hda, hdb]; exact fun s ↦ Nat.add_le_add_left (hle s) _
    · rw [hda, hdb]; exact fun s ↦ Nat.add_le_add_left (hle s) _
  have hstd_IΞ : mo.standardMonomials (MvPolynomial.vanishingIdeal F (Ξ : Set (Fin 2 → F))) =
      (expLowerSet (lowerSetX Ξ) : Set (Fin 2 →₀ ℕ)) :=
    groebnerEscalierExp_eq_expLowerSet_lowerSetX hΞ.1 (Or.inr rfl)
  have hstd_I' : mo.standardMonomials I' = (expLowerSet (lowerSetX Ξ') : Set (Fin 2 →₀ ℕ)) :=
    groebnerEscalierExp_eq_expLowerSet_lowerSetX hΞ'.isGeneralizedXTowerSet (Or.inr rfl)
  have hshift_mem : ∀ a b : ℕ,
      (a, b + 1) ∈ lowerSetX Ξ' ↔ (a, b) ∈ lowerSetX Ξ := by
    intro a b
    have hrow_union : rowCardList Ξ' = (abscissae B).card :: rowCardList Ξ := by
      obtain ⟨cΞ⟩ := instNonemptyHorizLineCover Ξ
      have hslice_old : ∀ j : Fin (ordinates Ξ).card, c'.H ⟨j.1 + 1, by omega⟩ = cΞ.H j := by
        have hy_map : ((Finset.univ : Finset (Fin (ordinates Ξ).card)).image
            (fun j ↦ c'.y ⟨j.1 + 1, by omega⟩)) = ordinates Ξ := by
          ext z
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, rfl⟩
            have hz : c'.y ⟨j.1 + 1, by omega⟩ ∈ insert yB (ordinates Ξ) :=
              hord_union ▸ c'.y_mem_ordinates ⟨j.1 + 1, by omega⟩
            rcases Finset.mem_insert.mp hz with heq | hzΞ
            · exfalso
              have hfin := c'.y.injective (heq.trans hy0_eq.symm)
              have hv := congrArg Fin.val hfin
              simp at hv
            · exact hzΞ
          · intro hzΞ
            have hz' : z ∈ Finset.univ.map c'.y := by
              rw [c'.map_y, hord_union]; exact Finset.mem_insert_of_mem hzΞ
            obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hz'
            have hk_ne0 : k.1 ≠ 0 := fun hk0 ↦ by
              have hk_eq : k = ⟨0, h0'⟩ := Fin.ext hk0
              rw [hk_eq, hy0_eq] at hzΞ
              exact hyB_notin hzΞ
            exact ⟨⟨k.1 - 1, by omega⟩, congrArg c'.y (Fin.ext (by dsimp only; omega))⟩
        intro j
        have hperm_cards :
            List.ofFn (fun k : Fin (ordinates Ξ).card ↦
              (horizSlice Ξ (c'.y ⟨k.1 + 1, by omega⟩)).card) =
            List.ofFn (fun k : Fin (ordinates Ξ).card ↦ (cΞ.H k).card) := by
          have hslice_eq : ∀ k : Fin (ordinates Ξ).card,
              horizSlice Ξ (c'.y ⟨k.1 + 1, by omega⟩) = c'.H ⟨k.1 + 1, by omega⟩ := by
            intro k
            ext x
            simp only [HorizLineCover.H_def, Ξ', mem_horizSlice, Finset.mem_union]
            refine ⟨Or.inl, fun h ↦ h.elim id fun hBx ↦ ?_⟩
            have hy1 : c'.y ⟨k.1 + 1, by omega⟩ = yB :=
              Finset.mem_singleton.mp (hordB ▸ mem_ordinates.mpr ⟨mkPt x _, hBx, rfl⟩)
            have hfin := c'.y.injective (hy1.trans hy0_eq.symm)
            have hv := congrArg Fin.val hfin
            simp at hv
          have hpw1 : (List.ofFn (fun k : Fin (ordinates Ξ).card ↦
              (horizSlice Ξ (c'.y ⟨k.1 + 1, by omega⟩)).card)).Pairwise (· ≥ ·) := by
            rw [List.pairwise_ofFn]
            intro u v huv
            rw [hslice_eq u, hslice_eq v]
            exact (hstrict' (Fin.lt_def.mpr (Nat.succ_lt_succ (Fin.lt_def.mp huv)))).le
          have hpw2 : (List.ofFn (fun k : Fin (ordinates Ξ).card ↦
              (cΞ.H k).card)).Pairwise (· ≥ ·) :=
            List.pairwise_ofFn.mpr fun u v huv ↦ cΞ.antitone_card huv.le
          have hperm : List.Perm
              (List.ofFn (fun k : Fin (ordinates Ξ).card ↦
                (horizSlice Ξ (c'.y ⟨k.1 + 1, by omega⟩)).card))
              (List.ofFn (fun k : Fin (ordinates Ξ).card ↦ (cΞ.H k).card)) := by
            rw [cΞ.ofFn_card_H, ← Multiset.coe_eq_coe, rowCardList_def, Multiset.sort_eq,
              congrArg (fun S : Finset F ↦ S.val.map fun y ↦ (horizSlice Ξ y).card) hy_map.symm]
            have hinj_sub : Function.Injective
                (fun k : Fin (ordinates Ξ).card ↦ c'.y ⟨k.1 + 1, by omega⟩) :=
              fun u v huv ↦ Fin.ext (by
                have hv := congrArg Fin.val (c'.y.injective huv); dsimp only at hv; omega)
            have himg_map : ((Finset.univ : Finset (Fin (ordinates Ξ).card)).image
                (fun k ↦ c'.y ⟨k.1 + 1, by omega⟩)).val =
                ((Finset.univ : Finset (Fin (ordinates Ξ).card)).map
                  ⟨fun k ↦ c'.y ⟨k.1 + 1, by omega⟩, hinj_sub⟩).val := by
              simp [Finset.map_eq_image]
            rw [himg_map, Finset.map_val, Multiset.map_map, Fin.univ_val_map, Multiset.coe_eq_coe]
            exact List.Perm.refl _
          exact hperm.eq_of_pairwise' hpw1 hpw2
        have hstrictΞ : StrictAnti (fun k ↦ (cΞ.H k).card) :=
          ((isGeneralizedXTowerSet_iff_strictAnti cΞ).mp hΞ.1).2
        have hslice_eq_j : c'.H ⟨j.1 + 1, by omega⟩ =
            horizSlice Ξ (c'.y ⟨j.1 + 1, by omega⟩) := by
          ext x
          simp only [HorizLineCover.H_def, Ξ', mem_horizSlice, Finset.mem_union]
          refine ⟨fun h ↦ h.elim id fun hBx ↦ ?_, Or.inl⟩
          have hy1 : c'.y ⟨j.1 + 1, by omega⟩ = yB :=
            Finset.mem_singleton.mp (hordB ▸ mem_ordinates.mpr ⟨mkPt x _, hBx, rfl⟩)
          have hfin := c'.y.injective (hy1.trans hy0_eq.symm)
          have hv := congrArg Fin.val hfin
          simp at hv
        have hcard_eq : (horizSlice Ξ (c'.y ⟨j.1 + 1, by omega⟩)).card = (cΞ.H j).card := by
          have hget := congrArg (·[j.1]?) hperm_cards
          simpa [List.getElem?_ofFn, j.2] using hget
        have hy_in_Ξ : c'.y ⟨j.1 + 1, by omega⟩ ∈ Finset.univ.map cΞ.y := by
          rw [cΞ.map_y]
          exact (Finset.ext_iff.mp hy_map _).mp (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        obtain ⟨j', _, hj'⟩ := Finset.mem_map.mp hy_in_Ξ
        have hjj' : j' = j := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := hstrictΞ hlt
            simp only [HorizLineCover.H_def, hj'] at this
            rw [HorizLineCover.H_def] at hcard_eq
            omega
          · have := hstrictΞ hgt
            simp only [HorizLineCover.H_def, hj'] at this
            rw [HorizLineCover.H_def] at hcard_eq
            omega
        rw [hslice_eq_j, ← hj', hjj', HorizLineCover.H_def]
      rw [← c'.ofFn_card_H, ← cΞ.ofFn_card_H]
      refine List.ext_getElem (by simp [hcard_ord']) fun k hk1 hk2 ↦ ?_
      cases k with
      | zero =>
        simp only [List.getElem_ofFn, List.getElem_cons_zero]
        have hk0 : 0 < (ordinates Ξ').card := by simpa using hk1
        have hH0_B : c'.H ⟨0, hk0⟩ = abscissae B := by
          have : (⟨0, hk0⟩ : Fin (ordinates Ξ').card) = ⟨0, h0'⟩ := Fin.ext rfl
          rw [this, HorizLineCover.H_def, hy0_eq, hslice_yB]
        exact congrArg Finset.card hH0_B
      | succ k =>
        simp only [List.getElem_ofFn, List.getElem_cons_succ]
        have hk_lt : k < (ordinates Ξ).card := by simpa using hk2
        exact congrArg Finset.card (hslice_old ⟨k, hk_lt⟩)
    rw [lowerSetX_def, lowerSetX_def, hrow_union, List.map_cons, mem_lowerSetLx, mem_lowerSetLx]
    simp
  have hcov' : ∀ α : Fin 2 →₀ ℕ,
      α ∉ mo.standardMonomials (MvPolynomial.vanishingIdeal F (Ξ : Set (Fin 2 → F))) →
      ∃ g' ∈ G', mo.degree g' ≤ α := by
    intro α hα
    rw [hstd_IΞ, Finset.mem_coe, mem_expLowerSet] at hα
    have hshift_not : bivariateExp (α 0) (α 1 + 1) ∉ mo.standardMonomials I' := by
      rw [hstd_I', Finset.mem_coe, mem_expLowerSet, bivariateExp_zero_apply,
        bivariateExp_one_apply, hshift_mem]
      exact hα
    obtain ⟨g, hgG, hdeg_le⟩ :=
      let hnot : ∃ g ∈ G, mo.degree g ≤ bivariateExp (α 0) (α 1 + 1) := by
        by_contra hno
        push Not at hno
        apply hshift_not
        rw [MonomialOrder.mem_standardMonomials_iff]
        intro p hp hp0 hle
        obtain ⟨g, hgG, hp_le⟩ := hrgbG.isGroebnerBasis.exists_degree_le_degree hp hp0
        exact hno g hgG (hp_le.2.trans hle)
      hnot
    have hex_tl : ∃ gt ∈ G.tail, mo.degree gt ≤ bivariateExp (α 0) (α 1 + 1) := by
      cases hG_cases : G with
      | nil => simp [hG_cases] at hgG
      | cons g0 tl =>
        rw [hG_cases] at hgG
        rcases List.mem_cons.mp hgG with hg_eq | hgtl
        · have hg0_eq : g = sliceVanishingPoly 0 (c'.H ⟨0, h0'⟩) := by
            rw [hG_cases] at hG0
            have hg0' : g0 = sliceVanishingPoly 0 (c'.H ⟨0, h0'⟩) := by simpa using hG0
            exact hg_eq.trans hg0'
          have hg0_deg : mo.degree g = bivariateExp (c'.m ⟨0, h0'⟩ + 1) 0 := by
            rw [hg0_eq, (sliceVanishingPoly_monic_and_degree mo 0 _).1]
            have hm0 := c'.m_add_one ⟨0, h0'⟩
            ext s; fin_cases s <;> simp [hm0]
          have h1_lt : 1 < (ordinates Ξ').card := by omega
          obtain ⟨g1, hg1_eq, _, _, hg1_deg⟩ := hGmid ⟨1, h1_lt⟩ Nat.one_pos
          have hg1_tl : g1 ∈ tl := by
            have hidx1 : 1 < G.length := by omega
            rw [List.getElem?_eq_getElem hidx1] at hg1_eq
            injection hg1_eq with hg1_eq'
            have hget1 : G[1]'hidx1 ∈ tl := by
              simp only [hG_cases, List.getElem_cons_succ]
              exact List.getElem_mem _
            simpa [hg1_eq'] using hget1
          refine ⟨g1, by simpa using hg1_tl, ?_⟩
          rw [hg1_deg, bivariateExp_le_iff]
          have hle0 := hdeg_le 0
          rw [hg0_deg, bivariateExp_zero_apply, bivariateExp_zero_apply] at hle0
          have hm1_lt : c'.m ⟨1, h1_lt⟩ < c'.m ⟨0, h0'⟩ := by
            have hc_lt := hstrict' (Fin.lt_def.mpr Nat.zero_lt_one :
              (⟨0, h0'⟩ : Fin (ordinates Ξ').card) < ⟨1, h1_lt⟩)
            have hm0 := c'.m_add_one ⟨0, h0'⟩
            have hm1 := c'.m_add_one ⟨1, h1_lt⟩
            dsimp only at hc_lt
            omega
          exact ⟨by omega, Nat.le_add_left 1 (α 1)⟩
        · exact ⟨g, by simpa using hgtl, hdeg_le⟩
    obtain ⟨gt, hgt_tl, hgt_le⟩ := hex_tl
    refine ⟨divLin gt, List.mem_map_of_mem hgt_tl, ?_⟩
    have hdeg_gt : mo.degree gt = bivariateExp 0 1 + mo.degree (divLin gt) := by
      conv_lhs => rw [← hdivLin_spec (htail_div gt hgt_tl)]
      exact (hG'_props _ (List.mem_map_of_mem hgt_tl)).2.2.1
    rw [hdeg_gt] at hgt_le
    intro s; fin_cases s
    · simpa using hgt_le 0
    · change (mo.degree (divLin gt)) 1 ≤ α 1
      have h1 := hgt_le 1
      simp only [Finsupp.coe_add, Pi.add_apply, bivariateExp_one_apply] at h1
      omega
  have hsupp_G' : ∀ g' ∈ G',
      g' - MvPolynomial.monomial (mo.degree g') 1 ∈
        MvPolynomial.restrictSupport F
          (mo.standardMonomials (MvPolynomial.vanishingIdeal F (Ξ : Set (Fin 2 → F)))) := by
    intro g' hg'
    obtain ⟨hg'_I, hg'_mon, hdeg_mul, hmul_tl⟩ := hG'_props g' hg'
    set g := lin * g'
    have hgG : g ∈ G := List.mem_of_mem_tail hmul_tl
    have hg_red : ∀ c ∈ (g - MvPolynomial.monomial (mo.degree g) 1).support,
        c ∈ mo.standardMonomials I' := by
      intro c hc
      rw [MonomialOrder.mem_standardMonomials_iff]
      intro p hp hp0 hle
      obtain ⟨h, hhG, hh_le⟩ := hrgbG.isGroebnerBasis.exists_degree_le_degree hp hp0
      have hc_supp : c ∈ g.support ∧ c ≠ mo.degree g := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial] at hc
        by_cases hcd : mo.degree g = c
        · subst hcd
          have hlc : g.coeff (mo.degree g) = 1 := (hrgbG.monic g hgG).leadingCoeff_eq_one
          rw [ite_eq_left rfl, hlc, sub_self] at hc
          exact absurd rfl hc
        · rw [ite_eq_right hcd, sub_zero] at hc
          exact ⟨MvPolynomial.mem_support_iff.mpr hc, fun heq ↦ hcd heq.symm⟩
      by_cases hhg : h = g
      · subst hhg
        have hlt := lt_of_le_of_ne (mo.le_degree hc_supp.1)
          (mo.toSyn.injective.ne hc_supp.2)
        exact not_lt_of_ge (mo.toSyn_monotone (hh_le.2.trans hle)) hlt
      · exact hrgbG.not_degree_le g hgG c hc_supp.1 h hhG (fun heq ↦ by cases heq; exact hhg rfl)
          (hh_le.2.trans hle)
    let r' := g' - MvPolynomial.monomial (mo.degree g') 1
    let S := expLowerSet (lowerSetX Ξ)
    let r_out : MvPolynomial (Fin 2) F :=
      ∑ α ∈ r'.support.filter (· ∉ S), MvPolynomial.monomial α (r'.coeff α)
    let r_in : MvPolynomial (Fin 2) F :=
      ∑ α ∈ r'.support.filter (· ∈ S), MvPolynomial.monomial α (r'.coeff α)
    have hr_split : r' = r_in + r_out := by
      conv_lhs => rw [r'.as_sum]
      rw [← Finset.sum_filter_add_sum_filter_not r'.support (· ∈ S)]
    have hrout_zero : r_out = 0 := by
      by_contra hrout_ne
      let β := mo.degree r_out
      have hβ_supp : β ∈ r_out.support := mo.degree_mem_support hrout_ne
      have hβ_notin_S : β ∉ S := by
        have hsub_supp : r_out.support ⊆ r'.support.filter (· ∉ S) := by
          intro γ hγ
          by_contra hnot
          rw [MvPolynomial.mem_support_iff] at hγ
          have h0 : r_out.coeff γ = 0 := by
            simp only [r_out, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
            refine Finset.sum_eq_zero fun δ hδ ↦ ?_
            rw [ite_eq_right_iff]; rintro rfl; exact absurd hδ hnot
          exact hγ h0
        exact (Finset.mem_filter.mp (hsub_supp hβ_supp)).2
      have hlin_rout_deg : mo.degree (lin * r_out) = bivariateExp (β 0) (β 1 + 1) := by
        rw [mo.degree_mul hlin_ne hrout_ne, hlin_mon.2]
        ext s; fin_cases s <;> simp [β]; omega
      have htop_mem : bivariateExp (β 0) (β 1 + 1) ∈ (lin * r_out).support := by
        rw [← hlin_rout_deg]
        exact mo.degree_mem_support (mul_ne_zero hlin_ne hrout_ne)
      have htop_notin_I' : bivariateExp (β 0) (β 1 + 1) ∉ expLowerSet (lowerSetX Ξ') := by
        rw [mem_expLowerSet, bivariateExp_zero_apply, bivariateExp_one_apply, hshift_mem]
        simpa [S] using hβ_notin_S
      have hrin_lin_supp : ∀ γ ∈ (lin * r_in).support, γ ∈ expLowerSet (lowerSetX Ξ') := by
        intro γ hγ
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hγ) with ⟨δ1, hδ1, δ2, hδ2, rfl⟩
        have hδ2_S : δ2 ∈ S := by
          by_contra hnot
          rw [MvPolynomial.mem_support_iff] at hδ2
          have h0 : r_in.coeff δ2 = 0 := by
            simp only [r_in, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
            refine Finset.sum_eq_zero fun ε hε ↦ ?_
            rw [ite_eq_right_iff]; rintro rfl; exact absurd (Finset.mem_filter.mp hε).2 hnot
          exact hδ2 h0
        have hδ2_low : (δ2 0, δ2 1) ∈ lowerSetX Ξ := mem_expLowerSet.mp hδ2_S
        have hδ2_shift : (δ2 0, δ2 1 + 1) ∈ lowerSetX Ξ' := (hshift_mem _ _).mpr hδ2_low
        have hδ1_cases : δ1 = bivariateExp 0 1 ∨ δ1 = 0 := by
          change δ1 ∈ (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C yB).support at hδ1
          rw [sub_eq_add_neg] at hδ1
          rcases Finset.mem_union.mp (MvPolynomial.support_add hδ1) with hX | hC
          · left
            rw [Finset.mem_singleton.mp (MvPolynomial.support_X.subset hX)]
            ext s; fin_cases s <;> simp
          · right
            rw [← map_neg, MvPolynomial.C_apply] at hC
            exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hC)
        rw [mem_expLowerSet]
        rcases hδ1_cases with rfl | rfl
        · simp only [Finsupp.coe_add, Pi.add_apply, bivariateExp_zero_apply,
            bivariateExp_one_apply, zero_add, Nat.add_comm 1]
          exact hδ2_shift
        · simp only [zero_add]
          exact (isLowerFinset_lowerSetX Ξ').mem_of_le hδ2_shift le_rfl (Nat.le_succ _)
      have hident : lin * r_out =
          (g - MvPolynomial.monomial (mo.degree g) 1) +
            MvPolynomial.C yB * MvPolynomial.monomial (mo.degree g') 1 - lin * r_in := by
        have hmon_mul : MvPolynomial.X 1 * MvPolynomial.monomial (mo.degree g') (1 : F) =
            MvPolynomial.monomial (mo.degree g) 1 := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hdeg_mul]
          refine congrArg (fun e ↦ MvPolynomial.monomial e (1 : F)) ?_
          ext s; fin_cases s <;> simp
        have hlin_r' : lin * r' =
            (g - MvPolynomial.monomial (mo.degree g) 1) +
              MvPolynomial.C yB * MvPolynomial.monomial (mo.degree g') 1 := by
          dsimp only [r', g, lin]
          calc
            (MvPolynomial.X 1 - MvPolynomial.C yB) *
                (g' - MvPolynomial.monomial (mo.degree g') 1) =
              (MvPolynomial.X 1 - MvPolynomial.C yB) * g' -
                MvPolynomial.X 1 * MvPolynomial.monomial (mo.degree g') 1 +
                MvPolynomial.C yB * MvPolynomial.monomial (mo.degree g') 1 := by ring
            _ = _ := by rw [hmon_mul]
        rw [hr_split, mul_add] at hlin_r'
        linear_combination hlin_r'
      rw [hident, sub_eq_add_neg] at htop_mem
      rcases Finset.mem_union.mp (MvPolynomial.support_add htop_mem) with hleft | hright
      · rcases Finset.mem_union.mp (MvPolynomial.support_add hleft) with hg_s | hCmon
        · have hstd' := hg_red _ hg_s
          rw [hstd_I'] at hstd'
          exact htop_notin_I' hstd'
        · rw [MvPolynomial.C_mul_monomial] at hCmon
          have heq_deg := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hCmon)
          have hβ1_pos : 1 ≤ (mo.degree g') 1 := by rw [← heq_deg]; simp
          have hdeg_g'_in : mo.degree g' ∈ expLowerSet (lowerSetX Ξ') := by
            have hmem_tl := hmul_tl
            have hlen_pos : 0 < G.length := by omega
            cases hG_cases : G with
            | nil => simp [hG_cases] at hlen_pos
            | cons g0 tl =>
              simp only [hG_cases, List.tail_cons] at hmem_tl
              obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem_tl
              have hidx_G : idx + 1 < G.length := by simp [hG_cases]; omega
              have hgetG : G[idx + 1]'hidx_G = g := by simpa [hG_cases] using hget
              by_cases hlt : idx + 1 < (ordinates Ξ').card
              · obtain ⟨gj, hgj_eq, _, _, hgj_deg⟩ := hGmid ⟨idx + 1, hlt⟩ (Nat.succ_pos idx)
                rw [List.getElem?_eq_getElem hidx_G, hgetG] at hgj_eq
                injection hgj_eq with hgj_eq'
                rw [← hgj_eq'] at hgj_deg
                have hdeg_g' : mo.degree g' = bivariateExp (c'.m ⟨idx + 1, hlt⟩ + 1) idx := by
                  ext s; fin_cases s
                  · have h0s := congrFun (congrArg DFunLike.coe (hdeg_mul.symm.trans hgj_deg)) 0
                    simpa using h0s
                  · have h1s := congrFun (congrArg DFunLike.coe (hdeg_mul.symm.trans hgj_deg)) 1
                    simp only [Finsupp.coe_add, Pi.add_apply, bivariateExp_one_apply] at h1s
                    simp; omega
                have hidx_pos : 1 ≤ idx := by
                  rw [hdeg_g', bivariateExp_one_apply] at hβ1_pos; exact hβ1_pos
                rw [hdeg_g', mem_expLowerSet, c'.lowerSetX_eq_lowerSetLx, mem_lowerSetLx]
                refine ⟨by simp; omega, ?_⟩
                simp only [List.getElem_ofFn, bivariateExp_zero_apply, bivariateExp_one_apply]
                have hc_lt := hstrict' (Fin.lt_def.mpr (Nat.lt_succ_self idx) :
                  (⟨idx, by omega⟩ : Fin (ordinates Ξ').card) < ⟨idx + 1, hlt⟩)
                have hm_a := c'.m_add_one ⟨idx, by omega⟩
                have hm_b := c'.m_add_one ⟨idx + 1, hlt⟩
                dsimp only at hc_lt
                omega
              · have heq_end : idx + 1 = (ordinates Ξ').card := by omega
                have hgs_eq := hGs
                rw [← heq_end, List.getElem?_eq_getElem hidx_G, hgetG] at hgs_eq
                injection hgs_eq with hgs_eq'
                have hdegs : mo.degree g = bivariateExp 0 (ordinates Ξ').card := by
                  rw [hgs_eq', (sliceVanishingPoly_monic_and_degree mo 1 _).1]
                  ext s; fin_cases s <;> simp
                have hdeg_g' : mo.degree g' = bivariateExp 0 (ordinates Ξ).card := by
                  ext s; fin_cases s
                  · have h0s := congrFun (congrArg DFunLike.coe (hdeg_mul.symm.trans hdegs)) 0
                    simpa using h0s
                  · have h1s := congrFun (congrArg DFunLike.coe (hdeg_mul.symm.trans hdegs)) 1
                    simp only [Finsupp.coe_add, Pi.add_apply, bivariateExp_one_apply] at h1s
                    simp; omega
                rw [hdeg_g', mem_expLowerSet, c'.lowerSetX_eq_lowerSetLx, mem_lowerSetLx]
                refine ⟨by simp [hcard_ord'], by simp⟩
          exact htop_notin_I' (heq_deg.symm ▸ hdeg_g'_in)
      · rw [MvPolynomial.support_neg] at hright
        exact htop_notin_I' (hrin_lin_supp _ hright)
    rw [MvPolynomial.mem_restrictSupport_iff F, hstd_IΞ]
    intro α hα
    change α ∈ r'.support at hα
    rw [hr_split, hrout_zero, add_zero] at hα
    by_contra hnotS
    rw [MvPolynomial.mem_support_iff] at hα
    have h0 : r_in.coeff α = 0 := by
      simp only [r_in, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      refine Finset.sum_eq_zero fun δ hδ ↦ ?_
      rw [ite_eq_right_iff]; rintro rfl; exact absurd (Finset.mem_filter.mp hδ).2 hnotS
    exact hα h0
  refine ⟨G, G', hrgbG, htail_map, hinf_eq, hspan_IΞ, hlenG', ?_⟩
  exact isReducedGroebnerBasis_of_antiList mo hpw_G'
    (fun g' hg' ↦ ⟨(hG'_props g' hg').1, (hG'_props g' hg').2.1, hsupp_G' g' hg'⟩) hcov'

/-- Every quasi-`x`-tower set `Ξ ⊂ F^2` over any field `F` admits a derived `x`-tower set `Ξ ∪ B`
whose `degLex` reduced Gröbner basis `G` divides by `Y - y_B` on `G.tail` to yield the exact
reduced `MonomialOrder.degLex` Gröbner basis `G'` of `I(Ξ)`. -/
theorem reducedGroebnerBasis_degLex_of_isQuasiXTowerSet [DecidableEq (Fin 2 → F)]
    {Ξ : Finset (Fin 2 → F)} (hΞ : IsQuasiXTowerSet Ξ) :
    ∃ (B : Finset (Fin 2 → F)) (yB : F) (G G' : List (MvPolynomial (Fin 2) F)),
      IsDerivedXTowerBase Ξ B ∧
      ordinates B = {yB} ∧
      (MonomialOrder.degLex (σ := Fin 2)).IsReducedGroebnerBasis {g | g ∈ G}
        (MvPolynomial.vanishingIdeal F ((Ξ ∪ B : Finset (Fin 2 → F)) : Set (Fin 2 → F))) ∧
      G.tail = G'.map ((MvPolynomial.X (1 : Fin 2) - MvPolynomial.C yB) * ·) ∧
      MvPolynomial.vanishingIdeal F (Ξ : Set (Fin 2 → F)) = Ideal.span {g' | g' ∈ G'} ∧
      G'.length = (ordinates Ξ).card + 1 ∧
      (MonomialOrder.degLex (σ := Fin 2)).IsReducedGroebnerBasis {g' | g' ∈ G'}
        (MvPolynomial.vanishingIdeal F (Ξ : Set (Fin 2 → F))) := by
  obtain ⟨B, yB, hB, hordB, _⟩ := exists_isDerivedXTowerBase_of_isQuasiXTowerSet hΞ
  obtain ⟨G, G', hrgbG, htail, _, hspan, hlen, hrgbG'⟩ :=
    reducedGroebnerBasis_degLex_of_isDerivedXTowerBase hΞ hB hordB
  exact ⟨B, yB, G, G', hB, hordB, hrgbG, htail, hspan, hlen, hrgbG'⟩

end QuasiTowerGroebnerBasis

end Papers.arxiv_1003_2493
