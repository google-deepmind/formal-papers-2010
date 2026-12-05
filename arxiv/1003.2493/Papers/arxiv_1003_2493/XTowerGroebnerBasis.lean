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
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced
import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
import Mathlib.Tactic

/-!
# Explicit Reduced `degLex` Gröbner Basis of an `x`-Tower Set

This module formalizes Lemma 7 in Tian Dong, Xiaoying Wang, Shugong Zhang, and Peng Li,
*Bivariate Quasi-Tower Sets and Their Associated Lagrange Interpolation Bases*
(`arXiv:1003.2493v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1003_2493.vanishingIdeal_horizLine_eq_span`: explicit ideal generators
  `I(S × {y_0}) = ⟨∏_{x ∈ S} (X - x), Y - y_0⟩` for a finite horizontal slice.
* `Papers.arxiv_1003_2493.reducedGroebnerBasis_degLex_xTowerSet`: Lemma 7 characterizing the
  reduced `MonomialOrder.degLex` Gröbner basis `{g_0, ..., g_{ν+1}}` of an `x`-tower set `Ξ'`,
  including `s = ν + 2`, the extremal factors `g_0` and `g_{ν+1}`, membership in `⟨Y - y_0⟩`,
  matching `lex`/`degLex` leading exponents `(m_j + 1, j)`, and
  `I(H_0(Ξ') × {y_0}) = ⟨g_0, Y - y_0⟩`.

## Source correspondence

Corresponds to `DWZL2010.tex`:
* Section 4, Lemma 7 (lines 494–554): `vanishingIdeal_horizLine_eq_span`,
  `reducedGroebnerBasis_degLex_xTowerSet`.

## Formalization notes

See `Papers/arxiv_1003_2493/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1003_2493

section XTowerGroebnerBasis

open scoped MonomialOrder

variable {F : Type*} [Field F]

/-- Explicit ideal generators `⟨∏_{x ∈ S} (X - x), Y - y_0⟩` for the vanishing ideal of a single
horizontal point slice `S × {y_0}` in `F^2`. -/
theorem vanishingIdeal_horizLine_eq_span (S : Finset F) (y0 : F) :
    MvPolynomial.vanishingIdeal F ((fun x ↦ mkPt x y0) '' (S : Set F)) =
      Ideal.span {sliceVanishingPoly 0 S, MvPolynomial.X 1 - MvPolynomial.C y0} := by
  classical
  let evalY : MvPolynomial (Fin 2) F →+* Polynomial F :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C y0]
  let liftX : Polynomial F →+* MvPolynomial (Fin 2) F :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
  have hevalY_liftX (p : Polynomial F) : evalY (liftX p) = p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n a => simp [evalY, liftX, Polynomial.C_mul_X_pow_eq_monomial]
  have hS_lift : liftX (∏ x ∈ S, (Polynomial.X - Polynomial.C x)) = sliceVanishingPoly 0 S := by
    rw [sliceVanishingPoly_def, map_prod]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    simp [liftX]
  have hevalY_eval (x : F) (f : MvPolynomial (Fin 2) F) :
      (evalY f).eval x = MvPolynomial.eval (mkPt x y0) f := by
    have hcomp : (Polynomial.evalRingHom x).comp evalY = MvPolynomial.eval (mkPt x y0) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [evalY]
      · intro r; fin_cases r <;> simp [evalY, mkPt_zero, mkPt_one]
    exact RingHom.congr_fun hcomp f
  have hdiv_lin : ∀ f : MvPolynomial (Fin 2) F, evalY f = 0 →
      (MvPolynomial.X 1 - MvPolynomial.C y0) ∣ f := by
    intro f hf0
    let toP : MvPolynomial (Fin 2) F →+* Polynomial (Polynomial F) :=
      MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
        ![Polynomial.C Polynomial.X, Polynomial.X]
    let fromP : Polynomial (Polynomial F) →+* MvPolynomial (Fin 2) F :=
      Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
        (MvPolynomial.X 1)
    have hleft : fromP.comp toP = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [toP, fromP]
      · intro r; fin_cases r <;> simp [toP, fromP]
    have heval_toP : (Polynomial.evalRingHom (Polynomial.C y0)).comp toP = evalY := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [toP, evalY]
      · intro r; fin_cases r <;> simp [toP, evalY]
    have hroot : (toP f).IsRoot (Polynomial.C y0) := by
      change (Polynomial.evalRingHom (Polynomial.C y0)) (toP f) = 0
      rw [← RingHom.comp_apply, heval_toP, hf0]
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    refine ⟨fromP q, ?_⟩
    calc
      f = (fromP.comp toP) f := (RingHom.congr_fun hleft f).symm
      _ = fromP (toP f) := rfl
      _ = fromP ((Polynomial.X - Polynomial.C (Polynomial.C y0)) * q) := by rw [hq]
      _ = (MvPolynomial.X 1 - MvPolynomial.C y0) * fromP q := by simp [fromP]
  apply le_antisymm
  · intro f hf
    rw [MvPolynomial.mem_vanishingIdeal_iff] at hf
    have hroots : ∀ x ∈ S, (evalY f).IsRoot x := fun x hx ↦ by
      change (evalY f).eval x = 0
      rw [hevalY_eval]
      exact hf (mkPt x y0) ⟨x, hx, rfl⟩
    have hdvd_uni : (∏ x ∈ S, (Polynomial.X - Polynomial.C x)) ∣ evalY f := by
      refine Finset.prod_dvd_of_coprime ?_ fun x hx ↦ Polynomial.dvd_iff_isRoot.mpr (hroots x hx)
      intro x _ y _ hxy
      exact Polynomial.pairwise_coprime_X_sub_C (fun x y h ↦ h) hxy
    obtain ⟨q, hq⟩ := hdvd_uni
    have heval0 : evalY (f - sliceVanishingPoly 0 S * liftX q) = 0 := by
      rw [map_sub, map_mul, ← hS_lift, hevalY_liftX, hevalY_liftX, hq, sub_self]
    obtain ⟨r, hr⟩ := hdiv_lin _ heval0
    have hf_eq : f = liftX q * sliceVanishingPoly 0 S +
        r * (MvPolynomial.X 1 - MvPolynomial.C y0) := by
      calc
        f = sliceVanishingPoly 0 S * liftX q + (f - sliceVanishingPoly 0 S * liftX q) := by ring
        _ = liftX q * sliceVanishingPoly 0 S + r * (MvPolynomial.X 1 - MvPolynomial.C y0) := by
          rw [hr]; ring
    rw [hf_eq]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  · rw [Ideal.span_le]
    intro p hp
    rcases hp with rfl | hp
    · rw [SetLike.mem_coe, MvPolynomial.mem_vanishingIdeal_iff]
      intro q hq
      obtain ⟨x, hx, rfl⟩ := hq
      change MvPolynomial.eval (mkPt x y0) (sliceVanishingPoly 0 S) = 0
      rw [eval_sliceVanishingPoly_eq_zero_iff]
      simpa using hx
    · rw [Set.mem_singleton_iff.mp hp, SetLike.mem_coe, MvPolynomial.mem_vanishingIdeal_iff]
      intro q hq
      obtain ⟨x, _, rfl⟩ := hq
      simp [mkPt_one]

/-- Tail slice of an `x`-tower set `Ξ'` keeping all horizontal lines from index `j` onwards. -/
private noncomputable def horizTailSet {Ξ' : Finset (Fin 2 → F)} (c : HorizLineCover Ξ')
    (j : Fin (ordinates Ξ').card) : Finset (Fin 2 → F) := by
  classical
  exact Ξ'.filter fun p ↦ ∃ t : Fin (ordinates Ξ').card, j ≤ t ∧ p 1 = c.y t

omit [Field F] in
private theorem isGeneralizedXTowerSet_horizTailSet {Ξ' : Finset (Fin 2 → F)}
    (hΞ' : IsGeneralizedXTowerSet Ξ') (c : HorizLineCover Ξ') (j : Fin (ordinates Ξ').card) :
    IsGeneralizedXTowerSet (horizTailSet c j) ∧
      ∀ a b : ℕ, (a, b) ∈ lowerSetX (horizTailSet c j) ↔
        ∃ hjb : j.1 + b < (ordinates Ξ').card, a ≤ c.m ⟨j.1 + b, hjb⟩ := by
  classical
  have hmem_iff (p : Fin 2 → F) :
      p ∈ horizTailSet c j ↔ p ∈ Ξ' ∧ ∃ t : Fin (ordinates Ξ').card, j ≤ t ∧ p 1 = c.y t := by
    simp [horizTailSet]
  have hslice (t : Fin (ordinates Ξ').card) :
      horizSlice (horizTailSet c j) (c.y t) =
        if j ≤ t then c.H t else ∅ := by
    ext x
    simp only [mem_horizSlice, hmem_iff, mkPt_one, HorizLineCover.H_def]
    split_ifs with hjt
    · exact ⟨fun h ↦ mem_horizSlice.mpr h.1, fun hx ↦ ⟨mem_horizSlice.mp hx, t, hjt, rfl⟩⟩
    · constructor
      · rintro ⟨_, t', ht', heq⟩
        exact absurd (c.y.injective heq ▸ ht') hjt
      · intro hx; exact absurd hx (Finset.notMem_empty x)
  have hord : ordinates (horizTailSet c j) =
      (Finset.univ.filter fun t : Fin (ordinates Ξ').card ↦ j ≤ t).image c.y := by
    ext y
    simp only [← horizSlice_nonempty_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hne
      have hy_ord : y ∈ ordinates Ξ' := by
        obtain ⟨x, hx⟩ := hne
        exact horizSlice_nonempty_iff.mp
          ⟨x, mem_horizSlice.mpr ((hmem_iff (mkPt x y)).mp (mem_horizSlice.mp hx)).1⟩
      rw [← c.map_y] at hy_ord
      obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hy_ord
      rw [hslice] at hne
      by_cases hjt : j ≤ t
      · exact ⟨t, hjt, rfl⟩
      · simp [hjt] at hne
    · rintro ⟨t, hjt, rfl⟩
      rw [hslice, ite_eq_left_iff.mpr (fun h ↦ absurd hjt h)]
      exact c.H_nonempty t
  have hcard_ord : (ordinates (horizTailSet c j)).card = (ordinates Ξ').card - j.1 := by
    rw [hord, Finset.card_image_of_injective _ c.y.injective]
    have hbij : (Finset.univ.filter fun t : Fin (ordinates Ξ').card ↦ j ≤ t) =
        Finset.image (fun k : Fin ((ordinates Ξ').card - j.1) ↦
          (⟨j.1 + k.1, by omega⟩ : Fin (ordinates Ξ').card)) Finset.univ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Fin.le_iff_val_le_val]
      constructor
      · intro hle
        exact ⟨⟨t.1 - j.1, by omega⟩, Fin.ext (by dsimp only; omega)⟩
      · rintro ⟨k, rfl⟩
        dsimp only; omega
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Fin.ext (by have := congrArg Fin.val hab; dsimp only at this; omega)
  let ySub : Fin (ordinates (horizTailSet c j)).card ↪ F :=
    ⟨fun k ↦ c.y ⟨j.1 + k.1, by omega⟩, fun a b hab ↦ by
      have hfin := c.y.injective hab
      have hv := congrArg Fin.val hfin
      dsimp only at hv
      exact Fin.ext (by omega)⟩
  have hySub_apply (k : Fin (ordinates (horizTailSet c j)).card) :
      ySub k = c.y ⟨j.1 + k.1, by omega⟩ := rfl
  let cSub : HorizLineCover (horizTailSet c j) :=
    { y := ySub
      map_y := by
        ext z
        simp only [Finset.mem_map, Finset.mem_univ, true_and, hord, Finset.mem_image,
          Finset.mem_filter]
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨⟨j.1 + k.1, by omega⟩, Fin.le_iff_val_le_val.mpr (by dsimp only; omega), rfl⟩
        · rintro ⟨t, hjt, rfl⟩
          have hle := Fin.le_iff_val_le_val.mp hjt
          refine ⟨⟨t.1 - j.1, by omega⟩, ?_⟩
          rw [hySub_apply]
          exact congrArg c.y (Fin.ext (by dsimp only; omega))
      antitone_card := by
        intro a b hab
        change (horizSlice (horizTailSet c j) (ySub b)).card ≤
          (horizSlice (horizTailSet c j) (ySub a)).card
        rw [hySub_apply, hySub_apply, hslice, hslice,
          ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.le_iff_val_le_val.mpr (by dsimp only; omega)) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.le_iff_val_le_val.mpr (by dsimp only; omega)) h)]
        exact c.antitone_card (Fin.le_iff_val_le_val.mpr (by
          have := Fin.le_iff_val_le_val.mp hab; dsimp only; omega)) }
  have hstrict : StrictAnti (fun k ↦ (cSub.H k).card) := by
    intro a b hab
    change (horizSlice (horizTailSet c j) (ySub b)).card <
      (horizSlice (horizTailSet c j) (ySub a)).card
    rw [hySub_apply, hySub_apply, hslice, hslice,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.le_iff_val_le_val.mpr (by dsimp only; omega)) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.le_iff_val_le_val.mpr (by dsimp only; omega)) h)]
    exact ((isGeneralizedXTowerSet_iff_strictAnti c).mp hΞ').2
      (Fin.lt_def.mpr (by have := Fin.lt_def.mp hab; dsimp only; omega))
  have hne : (horizTailSet c j).Nonempty := by
    obtain ⟨x, hx⟩ := c.H_nonempty j
    rw [HorizLineCover.H_def, mem_horizSlice] at hx
    exact ⟨mkPt x (c.y j), (hmem_iff _).mpr ⟨hx, j, le_rfl, rfl⟩⟩
  have hgen : IsGeneralizedXTowerSet (horizTailSet c j) :=
    (isGeneralizedXTowerSet_iff_strictAnti cSub).mpr ⟨hne, hstrict⟩
  refine ⟨hgen, fun a b ↦ ?_⟩
  rw [cSub.lowerSetX_eq_lowerSetLx, mem_lowerSetLx]
  constructor
  · rintro ⟨hb, ha⟩
    have hjb : j.1 + b < (ordinates Ξ').card := by
      simp only [List.length_ofFn] at hb
      omega
    refine ⟨hjb, ?_⟩
    have ha' : a ≤ cSub.m ⟨b, by simpa [List.length_ofFn] using hb⟩ := by
      simpa [List.getElem_ofFn] using ha
    have hc_eq : (cSub.H ⟨b, by simpa [List.length_ofFn] using hb⟩).card =
        (c.H ⟨j.1 + b, hjb⟩).card := by
      rw [HorizLineCover.H_def, hySub_apply, hslice,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.le_iff_val_le_val.mpr (by dsimp only; omega)) h)]
    have hm1 := cSub.m_add_one ⟨b, by simpa [List.length_ofFn] using hb⟩
    have hm2 := c.m_add_one ⟨j.1 + b, hjb⟩
    omega
  · rintro ⟨hjb, ha⟩
    have hb : b < (List.ofFn cSub.m).length := by simp only [List.length_ofFn]; omega
    refine ⟨hb, ?_⟩
    simp only [List.getElem_ofFn]
    have hc_eq : (cSub.H ⟨b, by omega⟩).card = (c.H ⟨j.1 + b, hjb⟩).card := by
      rw [HorizLineCover.H_def, hySub_apply, hslice,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.le_iff_val_le_val.mpr (by dsimp only; omega)) h)]
    have hm1 := cSub.m_add_one ⟨b, by omega⟩
    have hm2 := c.m_add_one ⟨j.1 + b, hjb⟩
    omega

/-- Monicity and degree characterization of `X^t - r` when `r` is supported strictly below `t`. -/
private theorem monic_monomial_sub_of_lt (mo : MonomialOrder (Fin 2))
    {t : Fin 2 →₀ ℕ} {r : MvPolynomial (Fin 2) F} (hr : ∀ c ∈ r.support, c ≺[mo] t) :
    mo.degree (MvPolynomial.monomial t (1 : F) - r) = t ∧
      mo.Monic (MvPolynomial.monomial t (1 : F) - r) := by
  classical
  have hnot : t ∉ r.support := fun h ↦ (hr t h).ne rfl
  have hcoeff : (MvPolynomial.monomial t (1 : F) - r).coeff t = 1 := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, ite_eq_left rfl,
      MvPolynomial.notMem_support_iff.mp hnot, sub_zero]
  have hdeg : mo.degree (MvPolynomial.monomial t (1 : F) - r) = t := by
    refine mo.toSyn.injective (le_antisymm ?_ ?_)
    · refine mo.degree_le_iff.mpr fun c hc ↦ ?_
      rw [sub_eq_add_neg] at hc
      rcases Finset.mem_union.mp (MvPolynomial.support_add hc) with ht | hnr
      · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht)]
      · rw [MvPolynomial.support_neg] at hnr
        exact le_of_lt (hr c hnr)
    · exact mo.le_degree (MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero))
  refine ⟨hdeg, ?_⟩
  rw [MonomialOrder.Monic, MonomialOrder.leadingCoeff, hdeg, hcoeff]

/-- Reduced-Gröbner-basis criterion for a list of monic polynomials in `I` with pairwise
incomparable leading exponents whose non-leading terms lie in `standardMonomials I` and whose
leading exponents cover the complement of `standardMonomials I`. -/
theorem isReducedGroebnerBasis_of_antiList (mo : MonomialOrder (Fin 2))
    {I : Ideal (MvPolynomial (Fin 2) F)} {G : List (MvPolynomial (Fin 2) F)}
    (hpw : G.Pairwise fun g₁ g₂ ↦ ¬ mo.degree g₁ ≤ mo.degree g₂ ∧ ¬ mo.degree g₂ ≤ mo.degree g₁)
    (hG : ∀ g ∈ G, g ∈ I ∧ mo.Monic g ∧
      g - MvPolynomial.monomial (mo.degree g) 1 ∈
        MvPolynomial.restrictSupport F (mo.standardMonomials I))
    (hcov : ∀ α : Fin 2 →₀ ℕ, α ∉ mo.standardMonomials I → ∃ g ∈ G, mo.degree g ≤ α) :
    mo.IsReducedGroebnerBasis {g | g ∈ G} I where
  isGroebnerBasis := (MonomialOrder.isGroebnerBasis_iff_forall_exists_degree_le_degree fun g hg _ ↦
    by rw [(hG g hg).2.1.leadingCoeff_eq_one]; exact isUnit_one).2
    ⟨fun g hg ↦ (hG g hg).1, fun p hp hp0 ↦
      let ⟨g, hg, hle⟩ := hcov (mo.degree p) fun hstd ↦
        MonomialOrder.mem_standardMonomials_iff.1 hstd p hp hp0 le_rfl
      ⟨g, hg, (hG g hg).2.1.ne_zero, hle⟩⟩
  ne_zero g hg := (hG g hg).2.1.ne_zero
  monic g hg := (hG g hg).2.1
  not_degree_le g hg c hc h hh hne hle := by
    rcases eq_or_ne c (mo.degree g) with rfl | hc_ne
    · have hget := List.pairwise_iff_getElem.1 hpw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hh
      rcases lt_or_gt_of_ne (fun heq : i = j ↦ hne (by subst heq; rfl)) with hlt | hgt
      · exact (hget i j hi hj hlt).2 hle
      · exact (hget j i hj hi hgt).1 hle
    · have hc_diff : c ∈ (g - MvPolynomial.monomial (mo.degree g) 1).support := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial]
        split_ifs with h0
        · exact absurd h0.symm hc_ne
        · simpa using MvPolynomial.mem_support_iff.1 hc
      exact MonomialOrder.mem_standardMonomials_iff.1
        ((MvPolynomial.mem_restrictSupport_iff F).1 (hG g hg).2.2 hc_diff) h (hG h hh).1
        (hG h hh).2.1.ne_zero hle

/-- For an `x`-tower set `Ξ' ⊂ F^2` with horizontal line cover `c` (`S_x(Ξ') = L_x(m_0, ..., m_ν)`),
the reduced `MonomialOrder.degLex` Gröbner basis `G` of `I(Ξ')` (sorted strictly decreasing by
`degLex`: `g_0 ≻ ⋯ ≻ g_{s-1}` in 0-based indexing) has exact length
`s = ν + 2 = (ordinates Ξ').card + 1`, extremal polynomials `g_0 = ∏_{x ∈ c.H 0} (X - x)` and
`g_{ν+1} = ∏_{j=0}^ν (Y - c.y j)`, intermediate polynomials `g_j ∈ ⟨Y - c.y 0⟩` with
`deg_{lex} g_j = deg_{degLex} g_j = (c.m j + 1, j)` for `1 ≤ j ≤ ν`, and
`I(c.H 0 × {c.y 0}) = ⟨g_0, Y - c.y 0⟩`. -/
theorem reducedGroebnerBasis_degLex_xTowerSet {Ξ' : Finset (Fin 2 → F)} (hΞ' : IsXTowerSet Ξ')
    (c : HorizLineCover Ξ') :
    ∃ (G : List (MvPolynomial (Fin 2) F)),
      (MonomialOrder.degLex (σ := Fin 2)).IsReducedGroebnerBasis {g | g ∈ G}
        (MvPolynomial.vanishingIdeal F (Ξ' : Set (Fin 2 → F))) ∧
      G.Pairwise (fun g₁ g₂ ↦
        (MonomialOrder.degLex (σ := Fin 2)).degree g₂ ≺[MonomialOrder.degLex]
          (MonomialOrder.degLex (σ := Fin 2)).degree g₁) ∧
      G.length = (ordinates Ξ').card + 1 ∧
      ∀ h0 : 0 < (ordinates Ξ').card,
        G[0]? = some (sliceVanishingPoly 0 (c.H ⟨0, h0⟩)) ∧
        G[(ordinates Ξ').card]? = some (sliceVanishingPoly 1 (ordinates Ξ')) ∧
        (∀ j : Fin (ordinates Ξ').card, 0 < j.1 → ∃ gj, G[j.1]? = some gj ∧
          gj ∈ Ideal.span {MvPolynomial.X 1 - MvPolynomial.C (c.y ⟨0, h0⟩)} ∧
          (MonomialOrder.lex (σ := Fin 2)).degree gj = bivariateExp (c.m j + 1) j.1 ∧
          (MonomialOrder.degLex (σ := Fin 2)).degree gj = bivariateExp (c.m j + 1) j.1) ∧
        MvPolynomial.vanishingIdeal F
            ((fun x ↦ mkPt x (c.y ⟨0, h0⟩)) '' (c.H ⟨0, h0⟩ : Set F)) =
          Ideal.span {sliceVanishingPoly 0 (c.H ⟨0, h0⟩),
            MvPolynomial.X 1 - MvPolynomial.C (c.y ⟨0, h0⟩)} := by
  classical
  have hord_pos : 0 < (ordinates Ξ').card :=
    Finset.card_pos.mpr (ordinates_nonempty_iff.mpr hΞ'.1)
  let I := MvPolynomial.vanishingIdeal F (Ξ' : Set (Fin 2 → F))
  let mo : MonomialOrder (Fin 2) := MonomialOrder.degLex
  have hstrict : StrictAnti c.m := by
    intro a b hab
    have hsa := ((isGeneralizedXTowerSet_iff_strictAnti c).mp hΞ'.isGeneralizedXTowerSet).2 hab
    have ha := c.m_add_one a
    have hb := c.m_add_one b
    change (c.H b).card < (c.H a).card at hsa
    omega
  have hstrict_diff : ∀ {n : ℕ} {g : Fin n → ℕ}, StrictAnti g →
      ∀ a b : Fin n, a ≤ b → g b + (b.1 - a.1) ≤ g a := by
    intro n g hg a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hab)
    have hind : ∀ (d : ℕ) (a b : Fin n), b.1 = a.1 + d → g b + d ≤ g a := by
      intro d
      induction d with
      | zero =>
        intro a b h0
        have heq : a = b := Fin.ext (by omega)
        subst heq; omega
      | succ d ih =>
        intro a b h1
        let a1 : Fin n := ⟨a.1 + 1, by omega⟩
        have hlt : a < a1 := Fin.lt_def.mpr (by simp [a1])
        have hg1 : g a1 + 1 ≤ g a := hg hlt
        have hg2 : g b + d ≤ g a1 := ih a1 b (by simp [a1]; omega)
        omega
    simpa [hd] using hind d a b hd
  have hm_ge : ∀ j : Fin (ordinates Ξ').card, (ordinates Ξ').card - 1 - j.1 ≤ c.m j := fun j ↦ by
    have hlast := hstrict_diff hstrict j ⟨(ordinates Ξ').card - 1, Nat.sub_lt hord_pos Nat.one_pos⟩
      (Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt j.2))
    dsimp only at hlast
    have hj2 := j.2
    omega
  have hstd_iff : ∀ α : Fin 2 →₀ ℕ,
      α ∈ mo.standardMonomials I ↔ ∃ h1 : α 1 < (ordinates Ξ').card, α 0 ≤ c.m ⟨α 1, h1⟩ := by
    intro α
    rw [← groebnerEscalierExp_def,
      groebnerEscalierExp_eq_expLowerSet_lowerSetX hΞ'.isGeneralizedXTowerSet (Or.inr rfl),
      Finset.mem_coe, mem_expLowerSet, c.lowerSetX_eq_lowerSetLx, mem_lowerSetLx]
    constructor
    · rintro ⟨h1, h0⟩
      simp only [List.length_ofFn] at h1
      simp only [List.getElem_ofFn] at h0
      exact ⟨h1, h0⟩
    · rintro ⟨h1, h0⟩
      refine ⟨by simpa [List.length_ofFn] using h1, ?_⟩
      simpa [List.getElem_ofFn] using h0
  let mkMid : Fin (ordinates Ξ').card → MvPolynomial (Fin 2) F := fun j ↦
    let tailΞ := horizTailSet c j
    let Itail := MvPolynomial.vanishingIdeal F (tailΞ : Set (Fin 2 → F))
    let lead := MvPolynomial.monomial (bivariateExp (c.m j + 1) 0) (1 : F)
    let r := ((MonomialOrder.lex (σ := Fin 2)).isGroebnerBasis_self Itail).normalForm
      (fun _ _ hp ↦ (MonomialOrder.lex (σ := Fin 2)).isUnit_leadingCoeff.2 hp) lead
    (∏ t : Fin j.1, (MvPolynomial.X 1 - MvPolynomial.C (c.y ⟨t.1, lt_trans t.2 j.2⟩))) *
      (lead - r)
  let mkG : Fin ((ordinates Ξ').card + 1) → MvPolynomial (Fin 2) F := fun k ↦
    if hk0 : k.1 = 0 then sliceVanishingPoly 0 (c.H ⟨0, hord_pos⟩)
    else if hk : k.1 < (ordinates Ξ').card then mkMid ⟨k.1, hk⟩
    else sliceVanishingPoly 1 (ordinates Ξ')
  have hP_prop : ∀ {n : ℕ} (f : Fin n → F),
      (MonomialOrder.lex (σ := Fin 2)).degree
          (∏ t : Fin n, (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (f t))) =
        bivariateExp 0 n ∧
      (MonomialOrder.lex (σ := Fin 2)).Monic
          (∏ t : Fin n, (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (f t))) ∧
      mo.degree (∏ t : Fin n, (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (f t))) =
        bivariateExp 0 n ∧
      mo.Monic (∏ t : Fin n, (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (f t))) ∧
      (∀ β ∈ (∏ t : Fin n, (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (f t))).support,
        β 0 = 0 ∧ β 1 ≤ n) := by
    intro n f
    induction n with
    | zero =>
      refine ⟨by simp, by simp [MonomialOrder.monic_one], by simp,
        by simp [MonomialOrder.monic_one], fun β hβ ↦ ?_⟩
      simp only [Finset.univ_eq_empty, Finset.prod_empty, MvPolynomial.support_one,
        Finset.mem_singleton] at hβ
      subst hβ; simp
    | succ n ih =>
      rw [Fin.prod_univ_succ]
      have hsing : Finsupp.single (1 : Fin 2) 1 = bivariateExp 0 1 := by
        rw [bivariateExp_def, Finsupp.single_zero, zero_add]
      have hlin_deg_lex : (MonomialOrder.lex (σ := Fin 2)).degree
          (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (f 0)) = bivariateExp 0 1 := by
        simpa [sliceVanishingPoly_def, hsing] using
          (sliceVanishingPoly_monic_and_degree MonomialOrder.lex 1 {f 0}).1
      have hlin_mon_lex : (MonomialOrder.lex (σ := Fin 2)).Monic
          (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (f 0)) := by
        simpa [sliceVanishingPoly_def] using
          (sliceVanishingPoly_monic_and_degree MonomialOrder.lex 1 {f 0}).2
      have hlin_deg_mo : mo.degree (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (f 0)) =
          bivariateExp 0 1 := by
        simpa [sliceVanishingPoly_def, hsing] using
          (sliceVanishingPoly_monic_and_degree mo 1 {f 0}).1
      have hlin_mon_mo : mo.Monic (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (f 0)) := by
        simpa [sliceVanishingPoly_def] using
          (sliceVanishingPoly_monic_and_degree mo 1 {f 0}).2
      obtain ⟨ih_dl, ih_ml, ih_dm, ih_mm, ih_supp⟩ := ih (fun t ↦ f t.succ)
      refine ⟨?_, hlin_mon_lex.mul ih_ml, ?_, hlin_mon_mo.mul ih_mm, fun β hβ ↦ ?_⟩
      · rw [(MonomialOrder.lex (σ := Fin 2)).degree_mul hlin_mon_lex.ne_zero ih_ml.ne_zero,
          hlin_deg_lex, ih_dl, bivariateExp_add, zero_add, add_comm 1 n]
      · rw [mo.degree_mul hlin_mon_mo.ne_zero ih_mm.ne_zero, hlin_deg_mo, ih_dm,
          bivariateExp_add, zero_add, add_comm 1 n]
      · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hβ) with ⟨β1, hβ1, β2, hβ2, rfl⟩
        have h1 : β1 = bivariateExp 0 1 ∨ β1 = 0 := by
          rw [sub_eq_add_neg] at hβ1
          rcases Finset.mem_union.mp (MvPolynomial.support_add hβ1) with hX | hC
          · left; exact (Finset.mem_singleton.mp (MvPolynomial.support_X.subset hX)).trans hsing
          · right; rw [← map_neg, MvPolynomial.C_apply] at hC
            exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hC)
        have h2 := ih_supp β2 hβ2
        rcases h1 with rfl | rfl <;> simp only [Finsupp.coe_add, Pi.add_apply,
          bivariateExp_zero_apply, bivariateExp_one_apply, Finsupp.coe_zero, Pi.zero_apply] <;>
          omega
  have hmkMid_props : ∀ j : Fin (ordinates Ξ').card,
      mkMid j ∈ I ∧
      (MonomialOrder.lex (σ := Fin 2)).degree (mkMid j) = bivariateExp (c.m j + 1) j.1 ∧
      mo.degree (mkMid j) = bivariateExp (c.m j + 1) j.1 ∧
      mo.Monic (mkMid j) ∧
      mkMid j - MvPolynomial.monomial (bivariateExp (c.m j + 1) j.1) 1 ∈
        MvPolynomial.restrictSupport F (mo.standardMonomials I) ∧
      (0 < j.1 → mkMid j ∈ Ideal.span {MvPolynomial.X 1 - MvPolynomial.C (c.y ⟨0, hord_pos⟩)}) := by
    intro j
    dsimp only [mkMid]
    set tailΞ := horizTailSet c j
    set Itail := MvPolynomial.vanishingIdeal F (tailΞ : Set (Fin 2 → F))
    set lead : MvPolynomial (Fin 2) F := MvPolynomial.monomial (bivariateExp (c.m j + 1) 0) (1 : F)
    set r := ((MonomialOrder.lex (σ := Fin 2)).isGroebnerBasis_self Itail).normalForm
      (fun _ _ hp ↦ (MonomialOrder.lex (σ := Fin 2)).isUnit_leadingCoeff.2 hp) lead
    set P : MvPolynomial (Fin 2) F :=
      ∏ t : Fin j.1, (MvPolynomial.X 1 - MvPolynomial.C (c.y ⟨t.1, lt_trans t.2 j.2⟩))
    have htail := isGeneralizedXTowerSet_horizTailSet hΞ'.isGeneralizedXTowerSet c j
    have hr_supp : r ∈ MvPolynomial.restrictSupport F
        ((MonomialOrder.lex (σ := Fin 2)).standardMonomials Itail) :=
      ((MonomialOrder.lex (σ := Fin 2)).isGroebnerBasis_self Itail).normalForm_mem_restrictSupport
        _ _
    have hsub_mem : lead - r ∈ Itail :=
      ((MonomialOrder.lex (σ := Fin 2)).isGroebnerBasis_self Itail).sub_normalForm_mem _ _
    have hr_bound : ∀ α ∈ r.support, ∃ hja : j.1 + α 1 < (ordinates Ξ').card,
        α 0 ≤ c.m ⟨j.1 + α 1, hja⟩ := by
      intro α hα
      have hstd : α ∈ (MonomialOrder.lex (σ := Fin 2)).standardMonomials Itail :=
        (MvPolynomial.mem_restrictSupport_iff F).1 hr_supp hα
      rw [← groebnerEscalierExp_def,
        groebnerEscalierExp_eq_expLowerSet_lowerSetX htail.1 (Or.inl rfl),
        Finset.mem_coe, mem_expLowerSet, htail.2 (α 0) (α 1)] at hstd
      exact hstd
    have hP := hP_prop (fun t : Fin j.1 ↦ c.y ⟨t.1, lt_trans t.2 j.2⟩)
    have hlead_r_lex : (MonomialOrder.lex (σ := Fin 2)).degree (lead - r) =
        bivariateExp (c.m j + 1) 0 ∧
        (MonomialOrder.lex (σ := Fin 2)).Monic (lead - r) := by
      refine monic_monomial_sub_of_lt (MonomialOrder.lex (σ := Fin 2)) fun α hα ↦ ?_
      obtain ⟨hja, ha⟩ := hr_bound α hα
      have hma : c.m ⟨j.1 + α 1, hja⟩ ≤ c.m j :=
        hstrict.antitone (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
      rw [← bivariateExp_apply_zero_one α, bivariateExp_lt_lex_iff]
      left; omega
    have hlead_r_mo : mo.degree (lead - r) = bivariateExp (c.m j + 1) 0 ∧
        mo.Monic (lead - r) := by
      refine monic_monomial_sub_of_lt mo fun α hα ↦ ?_
      obtain ⟨hja, ha⟩ := hr_bound α hα
      have hdiff := hstrict_diff hstrict j ⟨j.1 + α 1, hja⟩
        (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
      dsimp only at hdiff
      rw [← bivariateExp_apply_zero_one α, bivariateExp_lt_degLex_iff]
      left; omega
    have hmemI : P * (lead - r) ∈ I := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro p hp
      rw [map_mul]
      have hp1 : p 1 ∈ Finset.univ.map c.y := by
        rw [c.map_y]; exact mem_ordinates.mpr ⟨p, Finset.mem_coe.mp hp, rfl⟩
      obtain ⟨t, _, ht⟩ := Finset.mem_map.mp hp1
      by_cases htj : t.1 < j.1
      · have hP0 : MvPolynomial.eval p P = 0 := by
          dsimp only [P]
          rw [map_prod, Finset.prod_eq_zero_iff]
          exact ⟨⟨t.1, htj⟩, Finset.mem_univ _, by simp [ht]⟩
        change MvPolynomial.eval p P * MvPolynomial.eval p (lead - r) = 0
        rw [hP0, zero_mul]
      · have hptail : p ∈ (tailΞ : Set (Fin 2 → F)) := by
          simp only [tailΞ, horizTailSet, Finset.mem_coe, Finset.mem_filter]
          exact ⟨Finset.mem_coe.mp hp, t, Fin.le_iff_val_le_val.mpr (by omega), ht.symm⟩
        have hlr0 : MvPolynomial.eval p (lead - r) = 0 :=
          MvPolynomial.mem_vanishingIdeal_iff.mp hsub_mem p hptail
        change MvPolynomial.eval p P * MvPolynomial.eval p (lead - r) = 0
        rw [hlr0, mul_zero]
    have hdeg_lex : (MonomialOrder.lex (σ := Fin 2)).degree (P * (lead - r)) =
        bivariateExp (c.m j + 1) j.1 := by
      rw [(MonomialOrder.lex (σ := Fin 2)).degree_mul hP.2.1.ne_zero hlead_r_lex.2.ne_zero,
        hP.1, hlead_r_lex.1, bivariateExp_add, zero_add, add_zero]
    have hdeg_mo : mo.degree (P * (lead - r)) = bivariateExp (c.m j + 1) j.1 := by
      rw [mo.degree_mul hP.2.2.2.1.ne_zero hlead_r_mo.2.ne_zero,
        hP.2.2.1, hlead_r_mo.1, bivariateExp_add, zero_add, add_zero]
    have hmon_mo : mo.Monic (P * (lead - r)) := hP.2.2.2.1.mul hlead_r_mo.2
    have htail_supp : P * (lead - r) - MvPolynomial.monomial (bivariateExp (c.m j + 1) j.1) 1 ∈
        MvPolynomial.restrictSupport F (mo.standardMonomials I) := by
      rw [MvPolynomial.mem_restrictSupport_iff F]
      intro α hα
      rw [hstd_iff]
      have hsplit : P * (lead - r) - MvPolynomial.monomial (bivariateExp (c.m j + 1) j.1) 1 =
          (P * lead - MvPolynomial.monomial (bivariateExp (c.m j + 1) j.1) 1) - P * r := by ring
      rw [hsplit, sub_eq_add_neg] at hα
      rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with h1 | h2
      · have hne : α ≠ bivariateExp (c.m j + 1) j.1 := fun heq ↦ by
          rw [heq, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub,
            MvPolynomial.coeff_monomial, ite_eq_left rfl] at h1
          have hPcoeff : (P * lead).coeff (bivariateExp (c.m j + 1) j.1) = 1 := by
            have hlead_deg : mo.degree lead = bivariateExp (c.m j + 1) 0 := by
              dsimp only [lead]
              rw [mo.degree_monomial, ite_eq_right_iff.mpr (by simp)]
            have hlead_mon : mo.Monic lead := by
              dsimp only [lead, MonomialOrder.Monic, MonomialOrder.leadingCoeff]
              rw [hlead_deg, MvPolynomial.coeff_monomial, ite_eq_left rfl]
            have hmul_lc : mo.leadingCoeff (P * lead) = 1 :=
              (hP.2.2.2.1.mul hlead_mon).leadingCoeff_eq_one
            have hmul_deg : mo.degree (P * lead) = bivariateExp (c.m j + 1) j.1 := by
              rw [mo.degree_mul hP.2.2.2.1.ne_zero hlead_mon.ne_zero, hP.2.2.1, hlead_deg,
                bivariateExp_add, zero_add, add_zero]
            simpa [MonomialOrder.leadingCoeff, hmul_deg] using hmul_lc
          rw [hPcoeff, sub_self] at h1
          exact h1 rfl
        rw [sub_eq_add_neg] at h1
        have hPl : α ∈ (P * lead).support := by
          rcases Finset.mem_union.mp (MvPolynomial.support_add h1) with hPl | hM
          · exact hPl
          · rw [← map_neg] at hM
            exact absurd (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hM)) hne
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hPl) with ⟨β, hβ, γ, hγ, rfl⟩
        have hγ_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγ)
        subst hγ_eq
        obtain ⟨hb0, hb1⟩ := hP.2.2.2.2 β hβ
        have hb1_lt : β 1 < j.1 := by
          by_contra hge
          have hb1_eq : β 1 = j.1 := by omega
          apply hne
          ext s; fin_cases s
          · simp [hb0]
          · simp [hb1_eq]
        have hlt_ord : (β + bivariateExp (c.m j + 1) 0) 1 < (ordinates Ξ').card := by
          simp only [Finsupp.coe_add, Pi.add_apply, bivariateExp_one_apply, add_zero]
          exact lt_trans hb1_lt j.2
        refine ⟨hlt_ord, ?_⟩
        have hcm := hstrict (show (⟨(β + bivariateExp (c.m j + 1) 0) 1, hlt_ord⟩ :
            Fin (ordinates Ξ').card) < j from Fin.lt_def.mpr (by
          simp only [Finsupp.coe_add, Pi.add_apply, bivariateExp_one_apply, add_zero]
          exact hb1_lt))
        have h0eq : (β + bivariateExp (c.m j + 1) 0) 0 = c.m j + 1 := by
          simp [hb0]
        change (β + bivariateExp (c.m j + 1) 0) 0 ≤ _
        omega
      · rw [MvPolynomial.support_neg] at h2
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2) with ⟨β, hβ, γ, hγ, rfl⟩
        obtain ⟨hb0, hb1⟩ := hP.2.2.2.2 β hβ
        obtain ⟨hja, hga⟩ := hr_bound γ hγ
        have hlt_ord : (β + γ) 1 < (ordinates Ξ').card := by
          simp only [Finsupp.coe_add, Pi.add_apply]; omega
        refine ⟨hlt_ord, ?_⟩
        have hcm := hstrict.antitone (show (⟨(β + γ) 1, hlt_ord⟩ : Fin (ordinates Ξ').card) ≤
            ⟨j.1 + γ 1, hja⟩ from Fin.le_iff_val_le_val.mpr (by
          simp only [Finsupp.coe_add, Pi.add_apply]; omega))
        have h0eq : (β + γ) 0 = γ 0 := by simp [hb0]
        change (β + γ) 0 ≤ _
        omega
    have hmem_span : 0 < j.1 →
        P * (lead - r) ∈ Ideal.span {MvPolynomial.X 1 - MvPolynomial.C (c.y ⟨0, hord_pos⟩)} := by
      intro hj_pos
      have hsplit_prod :
          P = (MvPolynomial.X 1 - MvPolynomial.C (c.y ⟨0, hord_pos⟩)) *
            ∏ t ∈ (Finset.univ : Finset (Fin j.1)).erase ⟨0, hj_pos⟩,
              (MvPolynomial.X 1 - MvPolynomial.C (c.y ⟨t.1, lt_trans t.2 j.2⟩)) := by
        simpa [P] using (Finset.mul_prod_erase (Finset.univ : Finset (Fin j.1))
          (fun t : Fin j.1 ↦ MvPolynomial.X 1 - MvPolynomial.C (c.y ⟨t.1, lt_trans t.2 j.2⟩))
          (Finset.mem_univ ⟨0, hj_pos⟩)).symm
      rw [hsplit_prod, mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    exact ⟨hmemI, hdeg_lex, hdeg_mo, hmon_mo, htail_supp, hmem_span⟩
  let targetExps : Fin ((ordinates Ξ').card + 1) → (Fin 2 →₀ ℕ) := fun k ↦
    if hk : k.1 < (ordinates Ξ').card then bivariateExp (c.m ⟨k.1, hk⟩ + 1) k.1
    else bivariateExp 0 (ordinates Ξ').card
  have hmkG_props : ∀ k : Fin ((ordinates Ξ').card + 1),
      mkG k ∈ I ∧ mo.Monic (mkG k) ∧ mo.degree (mkG k) = targetExps k ∧
      mkG k - MvPolynomial.monomial (targetExps k) 1 ∈
        MvPolynomial.restrictSupport F (mo.standardMonomials I) := by
    intro k
    dsimp only [mkG, targetExps]
    by_cases hk0 : k.1 = 0
    · rw [dite_eq_left hk0, dite_eq_left (by omega)]
      have h0eq : (⟨0, hord_pos⟩ : Fin (ordinates Ξ').card) = ⟨k.1, by omega⟩ := Fin.ext hk0.symm
      have htarget_eq :
          bivariateExp (c.m ⟨k.1, by omega⟩ + 1) k.1 = bivariateExp (c.m ⟨0, hord_pos⟩ + 1) 0 := by
        rw [← h0eq, hk0]
      rw [htarget_eq]
      have hg0_I : sliceVanishingPoly 0 (c.H ⟨0, hord_pos⟩) ∈ I := by
        rw [MvPolynomial.mem_vanishingIdeal_iff]
        intro p hp
        change MvPolynomial.eval p (sliceVanishingPoly 0 (c.H ⟨0, hord_pos⟩)) = 0
        rw [eval_sliceVanishingPoly_eq_zero_iff]
        have hp1 : p 1 ∈ Finset.univ.map c.y := by
          rw [c.map_y]; exact mem_ordinates.mpr ⟨p, Finset.mem_coe.mp hp, rfl⟩
        obtain ⟨t, _, ht⟩ := Finset.mem_map.mp hp1
        have hpH : p 0 ∈ c.H t := by
          rw [HorizLineCover.H_def, mem_horizSlice, ht, mkPt_eta]; exact Finset.mem_coe.mp hp
        exact hΞ'.2.2 c hord_pos t hpH
      have hmd := sliceVanishingPoly_monic_and_degree mo 0 (c.H ⟨0, hord_pos⟩)
      have hm0 := c.m_add_one ⟨0, hord_pos⟩
      have hdeg0 : mo.degree (sliceVanishingPoly 0 (c.H ⟨0, hord_pos⟩)) =
          bivariateExp (c.m ⟨0, hord_pos⟩ + 1) 0 := by
        rw [hmd.1]
        ext s; fin_cases s
        · simp [hm0]
        · simp
      refine ⟨hg0_I, hmd.2, hdeg0, ?_⟩
      rw [MvPolynomial.mem_restrictSupport_iff F]
      intro α hα
      rw [hstd_iff]
      have hne : α ≠ bivariateExp (c.m ⟨0, hord_pos⟩ + 1) 0 := fun heq ↦ by
        subst heq
        rw [Finset.mem_coe, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub,
          MvPolynomial.coeff_monomial, ite_eq_left rfl] at hα
        have hlc := hmd.2.leadingCoeff_eq_one
        rw [MonomialOrder.leadingCoeff, hdeg0] at hlc
        rw [hlc, sub_self] at hα
        exact hα rfl
      rw [sub_eq_add_neg] at hα
      have hsupp_g0 : α ∈ (sliceVanishingPoly 0 (c.H ⟨0, hord_pos⟩)).support := by
        rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with h1 | h2
        · exact h1
        · rw [← map_neg] at h2
          exact absurd (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h2)) hne
      have hb := support_sliceVanishingPoly_subset 0 (c.H ⟨0, hord_pos⟩) hsupp_g0
      have ha1 : α 1 = 0 := hb.2 1 (by decide)
      refine ⟨by rw [ha1]; exact hord_pos, ?_⟩
      have hne0 : α 0 ≠ c.m ⟨0, hord_pos⟩ + 1 := fun heq ↦ by
        apply hne
        ext s; fin_cases s <;> simp [heq, ha1]
      have ha0 : α 0 ≤ (c.H ⟨0, hord_pos⟩).card := hb.1
      have hm_eq : c.m ⟨α 1, by rw [ha1]; exact hord_pos⟩ = c.m ⟨0, hord_pos⟩ :=
        congrArg c.m (Fin.ext ha1)
      rw [hm_eq]
      omega
    · rw [dite_eq_right hk0]
      by_cases hk : k.1 < (ordinates Ξ').card
      · rw [dite_eq_left hk, dite_eq_left hk]
        have hm := hmkMid_props ⟨k.1, hk⟩
        exact ⟨hm.1, hm.2.2.2.1, hm.2.2.1, hm.2.2.2.2.1⟩
      · rw [dite_eq_right hk, dite_eq_right hk]
        have hgs_I : sliceVanishingPoly 1 (ordinates Ξ') ∈ I := by
          rw [MvPolynomial.mem_vanishingIdeal_iff]
          intro p hp
          change MvPolynomial.eval p (sliceVanishingPoly 1 (ordinates Ξ')) = 0
          rw [eval_sliceVanishingPoly_eq_zero_iff]
          exact mem_ordinates.mpr ⟨p, Finset.mem_coe.mp hp, rfl⟩
        have hmd := sliceVanishingPoly_monic_and_degree mo 1 (ordinates Ξ')
        have hdegs : mo.degree (sliceVanishingPoly 1 (ordinates Ξ')) =
            bivariateExp 0 (ordinates Ξ').card := by
          rw [hmd.1]
          ext s; fin_cases s <;> simp
        refine ⟨hgs_I, hmd.2, hdegs, ?_⟩
        rw [MvPolynomial.mem_restrictSupport_iff F]
        intro α hα
        rw [hstd_iff]
        have hne : α ≠ bivariateExp 0 (ordinates Ξ').card := fun heq ↦ by
          subst heq
          rw [Finset.mem_coe, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub,
            MvPolynomial.coeff_monomial, ite_eq_left rfl] at hα
          have hlc := hmd.2.leadingCoeff_eq_one
          rw [MonomialOrder.leadingCoeff, hdegs] at hlc
          rw [hlc, sub_self] at hα
          exact hα rfl
        rw [sub_eq_add_neg] at hα
        have hsupp_gs : α ∈ (sliceVanishingPoly 1 (ordinates Ξ')).support := by
          rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with h1 | h2
          · exact h1
          · rw [← map_neg] at h2
            exact absurd (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h2)) hne
        have hb := support_sliceVanishingPoly_subset 1 (ordinates Ξ') hsupp_gs
        have ha0 : α 0 = 0 := hb.2 0 (by decide)
        have ha1 : α 1 < (ordinates Ξ').card := by
          have hle := hb.1
          by_contra hge
          have heq1 : α 1 = (ordinates Ξ').card := by omega
          apply hne
          ext s; fin_cases s <;> simp [ha0, heq1]
        exact ⟨ha1, by rw [ha0]; exact Nat.zero_le _⟩
  have htarget_strict : ∀ {a b : Fin ((ordinates Ξ').card + 1)}, a < b →
      targetExps b ≺[mo] targetExps a := by
    intro a b hab
    have hlt_val : a.1 < b.1 := Fin.lt_def.mp hab
    by_cases ha : a.1 < (ordinates Ξ').card <;> by_cases hb : b.1 < (ordinates Ξ').card
    · dsimp only [targetExps]
      rw [dite_eq_left ha, dite_eq_left hb, bivariateExp_lt_degLex_iff]
      have hma_mb := hstrict_diff hstrict ⟨a.1, ha⟩ ⟨b.1, hb⟩
        (Fin.le_iff_val_le_val.mpr hlt_val.le)
      dsimp only at hma_mb
      by_cases heq : c.m ⟨b.1, hb⟩ + 1 + b.1 = c.m ⟨a.1, ha⟩ + 1 + a.1
      · right; refine ⟨heq, by omega⟩
      · left; omega
    · dsimp only [targetExps]
      rw [dite_eq_left ha, dite_eq_right hb, bivariateExp_lt_degLex_iff]
      have hge := hm_ge ⟨a.1, ha⟩
      dsimp only at hge
      by_cases heq : 0 + (ordinates Ξ').card = c.m ⟨a.1, ha⟩ + 1 + a.1
      · right; refine ⟨heq, by omega⟩
      · left; omega
    · omega
    · omega
  let G : List (MvPolynomial (Fin 2) F) := List.ofFn mkG
  have hpw_strict : G.Pairwise fun g₁ g₂ ↦
      mo.degree g₂ ≺[mo] mo.degree g₁ ∧ ¬ mo.degree g₁ ≤ mo.degree g₂ ∧
        ¬ mo.degree g₂ ≤ mo.degree g₁ := by
    rw [List.pairwise_ofFn]
    intro a b hab
    have hlt := htarget_strict hab
    rw [← (hmkG_props a).2.2.1, ← (hmkG_props b).2.2.1] at hlt
    refine ⟨hlt, fun hle ↦ not_lt_of_ge (mo.toSyn_monotone hle) hlt, fun hle ↦ ?_⟩
    rw [(hmkG_props a).2.2.1, (hmkG_props b).2.2.1] at hle
    have hlt_val : a.1 < b.1 := Fin.lt_def.mp hab
    by_cases ha : a.1 < (ordinates Ξ').card <;> by_cases hb : b.1 < (ordinates Ξ').card
    · dsimp only [targetExps] at hle
      rw [dite_eq_left ha, dite_eq_left hb, bivariateExp_le_iff] at hle
      have hma := hstrict (Fin.lt_def.mpr (by dsimp only; exact hlt_val) :
        (⟨a.1, ha⟩ : Fin (ordinates Ξ').card) < ⟨b.1, hb⟩)
      omega
    · dsimp only [targetExps] at hle
      rw [dite_eq_left ha, dite_eq_right hb, bivariateExp_le_iff] at hle
      omega
    · omega
    · omega
  have hcov : ∀ α : Fin 2 →₀ ℕ, α ∉ mo.standardMonomials I → ∃ g ∈ G, mo.degree g ≤ α := by
    intro α hα
    rw [hstd_iff] at hα
    by_cases h1 : α 1 < (ordinates Ξ').card
    · have h0 : c.m ⟨α 1, h1⟩ + 1 ≤ α 0 := by
        by_contra hlt
        exact hα ⟨h1, by omega⟩
      let k : Fin ((ordinates Ξ').card + 1) := ⟨α 1, by omega⟩
      refine ⟨mkG k, List.mem_ofFn.mpr ⟨k, rfl⟩, ?_⟩
      rw [(hmkG_props k).2.2.1]
      dsimp only [targetExps]
      rw [dite_eq_left h1, ← bivariateExp_apply_zero_one α, bivariateExp_le_iff]
      exact ⟨h0, le_rfl⟩
    · let k : Fin ((ordinates Ξ').card + 1) := ⟨(ordinates Ξ').card, Nat.lt_succ_self _⟩
      refine ⟨mkG k, List.mem_ofFn.mpr ⟨k, rfl⟩, ?_⟩
      rw [(hmkG_props k).2.2.1]
      dsimp only [targetExps]
      rw [dite_eq_right (Nat.lt_irrefl _), ← bivariateExp_apply_zero_one α, bivariateExp_le_iff]
      exact ⟨Nat.zero_le _, by omega⟩
  have hrgb : mo.IsReducedGroebnerBasis {g | g ∈ G} I := by
    refine isReducedGroebnerBasis_of_antiList mo
      (hpw_strict.imp fun h ↦ ⟨h.2.1, h.2.2⟩) (fun g hg ↦ ?_) hcov
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hg
    obtain ⟨hgI, hgM, hgdeg, hsupp⟩ := hmkG_props k
    exact ⟨hgI, hgM, hgdeg ▸ hsupp⟩
  refine ⟨G, hrgb, hpw_strict.imp (fun h ↦ h.1), by simp [G], fun h0 ↦ ?_⟩
  have hget_G (k : Fin ((ordinates Ξ').card + 1)) :
      G[k.1]'(by simp only [G, List.length_ofFn]; exact k.2) = mkG k := by
    dsimp only [G]
    exact List.getElem_ofFn _
  refine ⟨?_, ?_, ?_, vanishingIdeal_horizLine_eq_span (c.H ⟨0, h0⟩) (c.y ⟨0, h0⟩)⟩
  · rw [List.getElem?_eq_getElem (by simp only [G, List.length_ofFn]; exact Nat.succ_pos _),
      hget_G ⟨0, Nat.succ_pos _⟩]
    dsimp only [mkG]
    rw [dite_eq_left rfl]
  · rw [List.getElem?_eq_getElem (by simp only [G, List.length_ofFn]; exact Nat.lt_succ_self _),
      hget_G ⟨(ordinates Ξ').card, Nat.lt_succ_self _⟩]
    dsimp only [mkG]
    rw [dite_eq_right (Nat.ne_of_gt h0), dite_eq_right (lt_irrefl _)]
  · intro j hj_pos
    refine ⟨mkMid j, ?_, (hmkMid_props j).2.2.2.2.2 hj_pos,
      (hmkMid_props j).2.1, (hmkMid_props j).2.2.1⟩
    rw [List.getElem?_eq_getElem (by simp only [G, List.length_ofFn]; exact Nat.lt_succ_of_lt j.2),
      hget_G ⟨j.1, Nat.lt_succ_of_lt j.2⟩]
    dsimp only [mkG]
    rw [dite_eq_right (Nat.ne_of_gt hj_pos), dite_eq_left j.2]

end XTowerGroebnerBasis

end Papers.arxiv_1003_2493
