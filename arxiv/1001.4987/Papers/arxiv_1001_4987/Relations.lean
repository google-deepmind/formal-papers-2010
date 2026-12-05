module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin E. Dyer, Leslie Ann Goldberg, Markus
   Jalsenius, David Richerby, "The Complexity of Approximating Bounded-Degree Boolean #CSP
   (Extended Abstract)", arXiv:1001.4987, https://arxiv.org/abs/1001.4987. Original paper
   copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_4987.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Classes of Boolean relations (Section 3 of arXiv:1001.4987)

This module proves all structural results on Boolean relation classes from Section 3:

* Lattice characterization of `IM-conj` (`isIMConj_iff_and_or_closed`).
* **Lemma 2** (`lemma_IMconj_implies`): every non-affine `R ∈ IM-conj` ppp-defines `R_→`
  (and admits an exact multiplicity-1 zero-auxiliary-variable realization used in `#BIS ≤_AP #CSP`).
* **Lemma 3** (`lemma_conj_norm_OR`, `lemma_conj_norm_NAND`): every nonempty `OR-conj` /
  `NAND-conj` relation is defined by a unique normalized formula, together with the compiling
  witness `empty_rel_not_unique_normalized` showing why nonemptiness is required for uniqueness.
* **Lemma 4** (`lemma_ORconj_OR`, `lemma_NANDconj_NAND`): an `OR-conj` / `NAND-conj` relation of
  width `w` ppp-defines `R_{OR,j}` / `R_{NAND,j}` for all `2 ≤ j ≤ w` (with zero auxiliary
  variables).
* **Proposition 5** (`prop_OR_monotone`, `prop_NAND_antitone`): `OR-conj` = pseudo-monotone and
  `NAND-conj` = pseudo-antitone.

## Main results

* `Papers.arxiv_1001_4987.isIMConj_iff_and_or_closed`
* `Papers.arxiv_1001_4987.lemma_IMconj_implies` (Lemma 2)
* `Papers.arxiv_1001_4987.lemma_conj_norm_OR`, `lemma_conj_norm_NAND` (Lemma 3)
* `Papers.arxiv_1001_4987.empty_rel_not_unique_normalized` (Formalization Note witness)
* `Papers.arxiv_1001_4987.lemma_ORconj_OR`, `lemma_NANDconj_NAND` (Lemma 4)
* `Papers.arxiv_1001_4987.prop_OR_monotone`, `prop_NAND_antitone` (Proposition 5)
-/

public section

namespace Papers.arxiv_1001_4987

open Cslib.Logic.PL

/-! ### Helper lemmas on `Affine` and `IM-conj` -/

theorem isAffine_empty {r : ℕ} : IsAffine (∅ : BoolRel r) := by
  refine ⟨[⟨[], true⟩], fun a => ?_⟩
  simp [AffineSystem.Holds, AffineEquation.Holds, Bool.zero_eq_false]

theorem isAffine_univ {r : ℕ} : IsAffine (Finset.univ : BoolRel r) := by
  refine ⟨[], fun a => ?_⟩
  simp [AffineSystem.Holds]

theorem isAffine_rZero : IsAffine rZero := by
  refine ⟨[⟨[0], false⟩], fun a => ?_⟩
  simp only [mem_rZero, AffineSystem.Holds, List.mem_singleton, forall_eq,
    AffineEquation.Holds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem isAffine_rOne : IsAffine rOne := by
  refine ⟨[⟨[0], true⟩], fun a => ?_⟩
  simp only [mem_rOne, AffineSystem.Holds, List.mem_singleton, forall_eq,
    AffineEquation.Holds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem isIMConj_empty {r : ℕ} : IsIMConj (∅ : BoolRel r) := Or.inl rfl

theorem isIMConj_rZero : IsIMConj rZero := by
  refine Or.inr ⟨{0}, ∅, ∅, fun a => ?_⟩
  simp only [mem_rZero, Finset.mem_singleton, forall_eq, Finset.notMem_empty,
    false_implies, implies_true, and_true]

theorem isIMConj_rOne : IsIMConj rOne := by
  refine Or.inr ⟨∅, {0}, ∅, fun a => ?_⟩
  simp only [mem_rOne, Finset.mem_singleton, Finset.notMem_empty, false_implies, implies_true,
    true_and, forall_eq, and_true]

/-- Coordinatewise `∧` of two Boolean tuples. -/
private def tupleAnd {r : ℕ} (a b : Fin r → Bool) : Fin r → Bool := fun i => a i && b i

/-- Coordinatewise `∨` of two Boolean tuples. -/
private def tupleOr {r : ℕ} (a b : Fin r → Bool) : Fin r → Bool := fun i => a i || b i

private theorem fold_and_mem {r : ℕ} {R : BoolRel r}
    (hand : ∀ a ∈ R, ∀ b ∈ R, tupleAnd a b ∈ R)
    {S : Finset (Fin r → Bool)} (hSR : S ⊆ R) (hne : S.Nonempty) :
    (fun i => decide (∀ b ∈ S, b i = true)) ∈ R := by
  classical
  induction S using Finset.induction with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert x s hx ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · have hxR : x ∈ R := hSR (Finset.mem_singleton_self x)
      convert hxR using 1
      funext i; simp
    · have hxR : x ∈ R := hSR (Finset.mem_insert_self x s)
      have hsR : s ⊆ R := fun y hy => hSR (Finset.mem_insert_of_mem hy)
      have hmem := hand x hxR _ (ih hsR hsne)
      convert hmem using 1
      funext i
      simp only [tupleAnd, Finset.mem_insert, forall_eq_or_imp]
      cases x i <;> simp

private theorem fold_or_mem {r : ℕ} {R : BoolRel r}
    (hor : ∀ a ∈ R, ∀ b ∈ R, tupleOr a b ∈ R)
    {S : Finset (Fin r → Bool)} (hSR : S ⊆ R) (hne : S.Nonempty) :
    (fun i => decide (∃ b ∈ S, b i = true)) ∈ R := by
  classical
  induction S using Finset.induction with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert x s hx ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · have hxR : x ∈ R := hSR (Finset.mem_singleton_self x)
      convert hxR using 1
      funext i; simp
    · have hxR : x ∈ R := hSR (Finset.mem_insert_self x s)
      have hsR : s ⊆ R := fun y hy => hSR (Finset.mem_insert_of_mem hy)
      have hmem := hor x hxR _ (ih hsR hsne)
      convert hmem using 1
      funext i
      simp only [tupleOr, Finset.mem_insert, exists_eq_or_imp]
      cases x i <;> simp

/-- **Lattice characterization of `IM-conj`**: a nonempty Boolean relation belongs to `IM-conj`
if and only if it is closed under coordinatewise `∧` and `∨`. -/
theorem isIMConj_iff_and_or_closed {r : ℕ} {R : BoolRel r} (hne : R.Nonempty) :
    IsIMConj R ↔
      (∀ a ∈ R, ∀ b ∈ R, (fun i => a i && b i) ∈ R) ∧
      (∀ a ∈ R, ∀ b ∈ R, (fun i => a i || b i) ∈ R) := by
  classical
  constructor
  · rintro (rfl | ⟨P₀, P₁, E, hR⟩)
    · exact absurd hne Finset.not_nonempty_empty
    refine ⟨fun a ha b hb => (hR _).mpr ?_, fun a ha b hb => (hR _).mpr ?_⟩
    · obtain ⟨ha0, ha1, haE⟩ := (hR a).mp ha
      obtain ⟨hb0, hb1, hbE⟩ := (hR b).mp hb
      exact ⟨fun i hi => by simp [ha0 i hi, hb0 i hi],
        fun i hi => by simp [ha1 i hi, hb1 i hi],
        fun e he h => by
          simp only [Bool.and_eq_true] at h ⊢
          exact ⟨haE e he h.1, hbE e he h.2⟩⟩
    · obtain ⟨ha0, ha1, haE⟩ := (hR a).mp ha
      obtain ⟨hb0, hb1, hbE⟩ := (hR b).mp hb
      exact ⟨fun i hi => by simp [ha0 i hi, hb0 i hi],
        fun i hi => by simp [ha1 i hi, hb1 i hi],
        fun e he h => by
          simp only [Bool.or_eq_true] at h ⊢
          exact h.imp (haE e he) (hbE e he)⟩
  · rintro ⟨hand, hor⟩
    let P₀ : Finset (Fin r) := Finset.univ.filter fun i => ∀ a ∈ R, a i = false
    let P₁ : Finset (Fin r) := Finset.univ.filter fun i => ∀ a ∈ R, a i = true
    let E : Finset (Fin r × Fin r) :=
      Finset.univ.filter fun e => ∀ a ∈ R, a e.1 = true → a e.2 = true
    refine Or.inr ⟨P₀, P₁, E, fun a => ⟨fun ha => ?_, fun ⟨ha0, ha1, haE⟩ => ?_⟩⟩
    · refine ⟨fun i hi => (Finset.mem_filter.mp hi).2 a ha,
        fun i hi => (Finset.mem_filter.mp hi).2 a ha,
        fun e he => (Finset.mem_filter.mp he).2 a ha⟩
    · let m₀ : Fin r → Bool := fun j => decide (∀ b ∈ R, b j = true)
      have hm₀ : m₀ ∈ R := fold_and_mem hand Finset.Subset.rfl hne
      let m (i : Fin r) : Fin r → Bool :=
        fun j => decide (∀ b ∈ R.filter (fun b => b i = true), b j = true)
      let T : Finset (Fin r) := Finset.univ.filter fun i => a i = true
      have hm_mem : ∀ i ∈ T, m i ∈ R := by
        intro i hi
        have hai : a i = true := (Finset.mem_filter.mp hi).2
        have hnot0 : i ∉ P₀ := fun h0 => by
          have := ha0 i h0; simp [hai] at this
        have hne_i : (R.filter fun b => b i = true).Nonempty := by
          simp only [P₀, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot0
          obtain ⟨b, hb, hbi⟩ := hnot0
          exact ⟨b, Finset.mem_filter.mpr ⟨hb, Bool.eq_true_of_not_eq_false hbi⟩⟩
        exact fold_and_mem hand (Finset.filter_subset _ R) hne_i
      let S : Finset (Fin r → Bool) := insert m₀ (T.image m)
      have hSR : S ⊆ R := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hm₀
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx'
          exact hm_mem i hi
      have hor_mem := fold_or_mem hor hSR (Finset.insert_nonempty m₀ _)
      convert hor_mem using 1
      funext j
      cases haj : a j
      · symm
        rw [decide_eq_false_iff_not]
        rintro ⟨x, hx, hxj⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · have hj1 : j ∈ P₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, of_decide_eq_true hxj⟩
          have := ha1 j hj1; simp [haj] at this
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx'
          have hai : a i = true := (Finset.mem_filter.mp hi).2
          have hij : (i, j) ∈ E := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb hbi => ?_⟩
            exact of_decide_eq_true hxj b (Finset.mem_filter.mpr ⟨hb, hbi⟩)
          have := haE (i, j) hij hai; simp [haj] at this
      · symm
        rw [decide_eq_true_iff]
        refine ⟨m j, Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, haj⟩, rfl⟩), ?_⟩
        simp only [m, decide_eq_true_eq]
        intro b hb
        exact (Finset.mem_filter.mp hb).2

/-! ### Lemma 2 (`lemma:IMconj-implies`): Non-affine `IM-conj` implies `R_→ ≤_ppp R` -/

/-- Exact partition witnessing a zero-auxiliary-variable realization of `R_→` inside any
non-affine `R ∈ IM-conj`: partitioning columns into four sets `(EqI, EqJ, Pin0, Pin1)` such that
an assignment matching `x` on `EqI`, `y` on `EqJ`, `0` on `Pin0`, and `1` on `Pin1` lies in `R`
if and only if `x → y`, and conversely every `a ∈ R` satisfying `Pin0 ↦ 0, Pin1 ↦ 1` is constant
on `EqI` and constant on `EqJ` with `a|_{EqI} → a|_{EqJ}`. -/
theorem exists_imConj_imp_partition {r : ℕ} {R : BoolRel r}
    (hIM : IsIMConj R) (hNA : ¬ IsAffine R) :
    ∃ (i₀ j₀ : Fin r) (EqI EqJ Pin0 Pin1 : Finset (Fin r)),
      i₀ ∈ EqI ∧ j₀ ∈ EqJ ∧ Disjoint EqI EqJ ∧
      (∀ k, k ∈ EqI ∨ k ∈ EqJ ∨ k ∈ Pin0 ∨ k ∈ Pin1) ∧
      Disjoint (EqI ∪ EqJ) (Pin0 ∪ Pin1) ∧ Disjoint Pin0 Pin1 ∧
      (∀ a ∈ R, (∀ k ∈ Pin0, a k = false) → (∀ k ∈ Pin1, a k = true) →
        (∀ k ∈ EqI, a k = a i₀) ∧ (∀ k ∈ EqJ, a k = a j₀) ∧ (a i₀ = true → a j₀ = true)) ∧
      (∀ x y : Bool, (x = true → y = true) →
        (fun k =>
          if k ∈ EqI then x else if k ∈ EqJ then y
          else if k ∈ Pin1 then true else false) ∈ R) := by
  classical
  have hne : R.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hNA (hemp ▸ isAffine_empty)
  rcases hIM with rfl | ⟨P₀', P₁', E', hR'⟩
  · exact absurd isAffine_empty hNA
  let P₀ : Finset (Fin r) := Finset.univ.filter fun i => ∀ a ∈ R, a i = false
  let P₁ : Finset (Fin r) := Finset.univ.filter fun i => ∀ a ∈ R, a i = true
  let E : Finset (Fin r × Fin r) :=
    Finset.univ.filter fun e => ∀ a ∈ R, a e.1 = true → a e.2 = true
  have hR : ∀ a : Fin r → Bool, a ∈ R ↔
      (∀ i ∈ P₀, a i = false) ∧ (∀ i ∈ P₁, a i = true) ∧
      (∀ e ∈ E, a e.1 = true → a e.2 = true) := by
    intro a
    constructor
    · intro ha
      exact ⟨fun i hi => (Finset.mem_filter.mp hi).2 a ha,
        fun i hi => (Finset.mem_filter.mp hi).2 a ha,
        fun e he => (Finset.mem_filter.mp he).2 a ha⟩
    · rintro ⟨ha0, ha1, haE⟩
      refine (hR' a).mpr ⟨fun i hi => ha0 i ?_, fun i hi => ha1 i ?_, fun e he => haE e ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun b hb => ((hR' b).mp hb).1 i hi⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun b hb => ((hR' b).mp hb).2.1 i hi⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, fun b hb => ((hR' b).mp hb).2.2 e he⟩
  have hE_refl : ∀ i : Fin r, (i, i) ∈ E := fun i =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ h => h⟩
  have hE_trans : ∀ {u v w : Fin r}, (u, v) ∈ E → (v, w) ∈ E → (u, w) ∈ E := by
    intro u v w huv hvw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha hu =>
      (Finset.mem_filter.mp hvw).2 a ha ((Finset.mem_filter.mp huv).2 a ha hu)⟩
  -- Non-affineness produces a strict implication `i₀ < j₀` among non-constant columns.
  have hex_strict : ∃ i j : Fin r, i ∉ P₀ ∧ i ∉ P₁ ∧ j ∉ P₀ ∧ j ∉ P₁ ∧
      (i, j) ∈ E ∧ (j, i) ∉ E := by
    by_contra hall
    push Not at hall
    apply hNA
    let eqs0 : AffineSystem (Fin r) := P₀.toList.map fun i => ⟨[i], false⟩
    let eqs1 : AffineSystem (Fin r) := P₁.toList.map fun i => ⟨[i], true⟩
    let E_nc : Finset (Fin r × Fin r) :=
      E.filter fun e => e.1 ∉ P₀ ∧ e.1 ∉ P₁ ∧ e.2 ∉ P₀ ∧ e.2 ∉ P₁
    let eqsE : AffineSystem (Fin r) := E_nc.toList.map fun e => ⟨[e.1, e.2], false⟩
    refine ⟨eqs0 ++ eqs1 ++ eqsE, fun a => ?_⟩
    rw [hR a]
    simp only [AffineSystem.Holds, List.mem_append, eqs0, eqs1, eqsE, List.mem_map,
      Finset.mem_toList, E_nc, Finset.mem_filter]
    constructor
    · rintro ⟨ha0, ha1, haE⟩ eq heq
      rcases heq with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨e, ⟨he, h1, h2, h3, h4⟩, rfl⟩
      · simp [AffineEquation.Holds, ha0 i hi]
      · simp [AffineEquation.Holds, ha1 i hi]
      · have hrev : (e.2, e.1) ∈ E := hall e.1 e.2 h1 h2 h3 h4 he
        have h12 := haE e he
        have h21 := haE (e.2, e.1) hrev
        simp only [AffineEquation.Holds, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        cases h_e1 : a e.1 <;> cases h_e2 : a e.2 <;>
          simp_all [Bool.zero_eq_false, BooleanRing.add_self]
    · intro hholds
      have ha0 : ∀ i ∈ P₀, a i = false := fun i hi => by
        have := hholds ⟨[i], false⟩ (Or.inl (Or.inl ⟨i, hi, rfl⟩))
        simpa [AffineEquation.Holds] using this
      have ha1 : ∀ i ∈ P₁, a i = true := fun i hi => by
        have := hholds ⟨[i], true⟩ (Or.inl (Or.inr ⟨i, hi, rfl⟩))
        simpa [AffineEquation.Holds] using this
      refine ⟨ha0, ha1, fun e he h1 => ?_⟩
      by_cases he10 : e.1 ∈ P₀
      · have := ha0 e.1 he10; simp [h1] at this
      by_cases he21 : e.2 ∈ P₁
      · exact ha1 e.2 he21
      by_cases he11 : e.1 ∈ P₁
      · exfalso
        apply he21
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb =>
          (Finset.mem_filter.mp he).2 b hb ((Finset.mem_filter.mp he11).2 b hb)⟩
      by_cases he20 : e.2 ∈ P₀
      · exfalso
        apply he10
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb => ?_⟩
        by_contra hb1
        have hbt : b e.1 = true := Bool.eq_true_of_not_eq_false hb1
        have := (Finset.mem_filter.mp he).2 b hb hbt
        have := (Finset.mem_filter.mp he20).2 b hb
        simp_all
      · have hEq := hholds ⟨[e.1, e.2], false⟩
          (Or.inr ⟨e, ⟨he, he10, he11, he20, he21⟩, rfl⟩)
        simp only [AffineEquation.Holds, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, h1] at hEq
        cases h2 : a e.2 <;> simp_all [Bool.zero_eq_false]
  -- Pick a covering strict pair `(i₀, j₀)` minimizing the number of strictly intermediate columns.
  let StrictPairs : Finset (Fin r × Fin r) :=
    Finset.univ.filter fun p =>
      p.1 ∉ P₀ ∧ p.1 ∉ P₁ ∧ p.2 ∉ P₀ ∧ p.2 ∉ P₁ ∧ (p.1, p.2) ∈ E ∧ (p.2, p.1) ∉ E
  have hSP_ne : StrictPairs.Nonempty := by
    obtain ⟨i, j, h⟩ := hex_strict
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  let between (p : Fin r × Fin r) : Finset (Fin r) :=
    Finset.univ.filter fun k =>
      (p.1, k) ∈ E ∧ (k, p.2) ∈ E ∧ (k, p.1) ∉ E ∧ (p.2, k) ∉ E
  obtain ⟨⟨i₀, j₀⟩, hp₀, hmin⟩ :=
    Finset.exists_min_image StrictPairs (fun p => (between p).card) hSP_ne
  obtain ⟨hi0, hi1, hj0, hj1, hij, hji⟩ := (Finset.mem_filter.mp hp₀).2
  have hbet_empty : between (i₀, j₀) = ∅ := by
    by_contra hne_b
    obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hne_b
    obtain ⟨hik, hkj, hki, hjk⟩ := (Finset.mem_filter.mp hk).2
    have hk0 : k ∉ P₀ := fun h => by
      apply hi0
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb => ?_⟩
      by_contra hbi
      have hbt := Bool.eq_true_of_not_eq_false hbi
      have := (Finset.mem_filter.mp hik).2 b hb hbt
      have := (Finset.mem_filter.mp h).2 b hb
      simp_all
    have hk1 : k ∉ P₁ := fun h => by
      apply hj1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb =>
        (Finset.mem_filter.mp hkj).2 b hb ((Finset.mem_filter.mp h).2 b hb)⟩
    have hmem : (i₀, k) ∈ StrictPairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0, hi1, hk0, hk1, hik, hki⟩
    have hssub : between (i₀, k) ⊂ between (i₀, j₀) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨k, hk, fun hk' => (Finset.mem_filter.mp hk').2.2.2.2 (hE_refl k)⟩
      · intro u hu
        obtain ⟨hiu, huk, hui, hku⟩ := (Finset.mem_filter.mp hu).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiu, hE_trans huk hkj, hui, fun hju => ?_⟩
        exact hjk (hE_trans hju huk)
    have hlt := Finset.card_lt_card hssub
    have hge := hmin (i₀, k) hmem
    omega
  -- Define the four partition classes.
  let EqI : Finset (Fin r) := Finset.univ.filter fun k => (i₀, k) ∈ E ∧ (k, i₀) ∈ E
  let EqJ : Finset (Fin r) := Finset.univ.filter fun k => (j₀, k) ∈ E ∧ (k, j₀) ∈ E
  let Pin1 : Finset (Fin r) :=
    Finset.univ.filter fun k => k ∉ EqI ∧ k ∉ EqJ ∧ (i₀, k) ∈ E
  let Pin0 : Finset (Fin r) :=
    Finset.univ.filter fun k => k ∉ EqI ∧ k ∉ EqJ ∧ (i₀, k) ∉ E
  have hi_in : i₀ ∈ EqI := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE_refl i₀, hE_refl i₀⟩
  have hj_in : j₀ ∈ EqJ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE_refl j₀, hE_refl j₀⟩
  have hdisj_IJ : Disjoint EqI EqJ := by
    rw [Finset.disjoint_left]
    intro k hkI hkJ
    exact hji (hE_trans (Finset.mem_filter.mp hkJ).2.1 (Finset.mem_filter.mp hkI).2.2)
  refine ⟨i₀, j₀, EqI, EqJ, Pin0, Pin1, hi_in, hj_in, hdisj_IJ, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    by_cases h1 : k ∈ EqI
    · exact Or.inl h1
    by_cases h2 : k ∈ EqJ
    · exact Or.inr (Or.inl h2)
    by_cases h3 : (i₀, k) ∈ E
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩)))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩)))
  · rw [Finset.disjoint_left]
    intro k hk1 hk2
    rcases Finset.mem_union.mp hk2 with h0 | h1
    · rcases Finset.mem_union.mp hk1 with hI | hJ
      · exact (Finset.mem_filter.mp h0).2.1 hI
      · exact (Finset.mem_filter.mp h0).2.2.1 hJ
    · rcases Finset.mem_union.mp hk1 with hI | hJ
      · exact (Finset.mem_filter.mp h1).2.1 hI
      · exact (Finset.mem_filter.mp h1).2.2.1 hJ
  · rw [Finset.disjoint_left]
    intro k h0 h1
    exact (Finset.mem_filter.mp h0).2.2.2 (Finset.mem_filter.mp h1).2.2.2
  · intro a ha _ _
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun h => (Finset.mem_filter.mp hij).2 a ha h⟩
    · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hk).2
      have h1' := (Finset.mem_filter.mp h1).2 a ha
      have h2' := (Finset.mem_filter.mp h2).2 a ha
      cases h_ak : a k <;> cases h_ai : a i₀ <;> simp_all
    · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hk).2
      have h1' := (Finset.mem_filter.mp h1).2 a ha
      have h2' := (Finset.mem_filter.mp h2).2 a ha
      cases h_ak : a k <;> cases h_aj : a j₀ <;> simp_all
  · intro x y hxy
    let a : Fin r → Bool :=
      fun k => if k ∈ EqI then x else if k ∈ EqJ then y else if k ∈ Pin1 then true else false
    rw [hR a]
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun ⟨u, v⟩ huv hau => ?_⟩
    · -- `k ∈ P₀` → `k ∉ EqI`, `k ∉ EqJ`, `k ∉ Pin1`.
      have hni : k ∉ EqI := fun h => by
        apply hi0
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb => ?_⟩
        by_contra hbi
        have hbt := Bool.eq_true_of_not_eq_false hbi
        have hbk1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h).2.1).2 b hb hbt
        have hbk0 := (Finset.mem_filter.mp hk).2 b hb
        exact Bool.false_ne_true (hbk0.symm.trans hbk1)
      have hnj : k ∉ EqJ := fun h => by
        apply hj0
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb => ?_⟩
        by_contra hbj
        have hbt := Bool.eq_true_of_not_eq_false hbj
        have hbk1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h).2.1).2 b hb hbt
        have hbk0 := (Finset.mem_filter.mp hk).2 b hb
        exact Bool.false_ne_true (hbk0.symm.trans hbk1)
      have hnp1 : k ∉ Pin1 := fun h => by
        apply hi0
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb => ?_⟩
        by_contra hbi
        have hbt := Bool.eq_true_of_not_eq_false hbi
        have hbk1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h).2.2.2).2 b hb hbt
        have hbk0 := (Finset.mem_filter.mp hk).2 b hb
        exact Bool.false_ne_true (hbk0.symm.trans hbk1)
      simp only [a, hni, hnj, hnp1, ↓reduceIte]
    · -- `k ∈ P₁` → `k ∉ EqI`, `k ∉ EqJ`, `(i₀, k) ∈ E`, hence `k ∈ Pin1`.
      have hni : k ∉ EqI := fun h => by
        apply hi1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp h).2.2).2 b hb
            ((Finset.mem_filter.mp hk).2 b hb)⟩
      have hnj : k ∉ EqJ := fun h => by
        apply hj1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp h).2.2).2 b hb
            ((Finset.mem_filter.mp hk).2 b hb)⟩
      have hik : (i₀, k) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb _ =>
        (Finset.mem_filter.mp hk).2 b hb⟩
      have hp1 : k ∈ Pin1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni, hnj, hik⟩
      simp only [a, hni, hnj, hp1, ↓reduceIte]
    · -- `(u, v) ∈ E` and `a u = true` → `a v = true`.
      by_cases huI : u ∈ EqI
      · have hx : x = true := by simpa [a, huI] using hau
        have hy : y = true := hxy hx
        have hiv : (i₀, v) ∈ E := hE_trans (Finset.mem_filter.mp huI).2.1 huv
        dsimp only [a]
        by_cases hvI : v ∈ EqI
        · simp [hvI, hx]
        by_cases hvJ : v ∈ EqJ
        · simp [hvI, hvJ, hy]
        · have hv1 : v ∈ Pin1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvI, hvJ, hiv⟩
          simp [hvI, hvJ, hv1]
      · by_cases huJ : u ∈ EqJ
        · have hy : y = true := by simpa [a, huI, huJ] using hau
          have hjv : (j₀, v) ∈ E := hE_trans (Finset.mem_filter.mp huJ).2.1 huv
          have hiv : (i₀, v) ∈ E := hE_trans hij hjv
          have hvI : v ∉ EqI := fun h => hji (hE_trans hjv (Finset.mem_filter.mp h).2.2)
          dsimp only [a]
          by_cases hvJ : v ∈ EqJ
          · simp [hvI, hvJ, hy]
          · have hv1 : v ∈ Pin1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvI, hvJ, hiv⟩
            simp [hvI, hvJ, hv1]
        · have hu1 : u ∈ Pin1 := by
            dsimp only [a] at hau
            simp only [huI, huJ, ↓reduceIte] at hau
            split_ifs at hau with h
            · exact h
          have hiu : (i₀, u) ∈ E := (Finset.mem_filter.mp hu1).2.2.2
          have hiv : (i₀, v) ∈ E := hE_trans hiu huv
          have hvI : v ∉ EqI := fun h =>
            huI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiu,
              hE_trans huv (Finset.mem_filter.mp h).2.2⟩)
          have hvJ : v ∉ EqJ := fun h => by
            have huj : (u, j₀) ∈ E := hE_trans huv (Finset.mem_filter.mp h).2.2
            have hui : (u, i₀) ∉ E := fun h' =>
              huI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiu, h'⟩)
            have hju : (j₀, u) ∉ E := fun h' =>
              huJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h', huj⟩)
            have hmem : u ∈ between (i₀, j₀) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiu, huj, hui, hju⟩
            rw [hbet_empty] at hmem
            exact Finset.notMem_empty u hmem
          have hv1 : v ∈ Pin1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvI, hvJ, hiv⟩
          simp [a, hvI, hvJ, hv1]

/-- **Lemma 2** (`lemma:IMconj-implies`, `dyer.tex:577-580`): if `R ∈ IM-conj` is not affine,
then `R_→ ≤_ppp R`. -/
theorem lemma_IMconj_implies {r : ℕ} {R : BoolRel r} (hIM : IsIMConj R) (hNA : ¬ IsAffine R) :
    PPPReducible rImp R := by
  classical
  obtain ⟨i₀, j₀, EqI, EqJ, Pin0, Pin1, hi_in, hj_in, hdisj_IJ, _, hdisj_P, _,
    hforward, hbackward⟩ := exists_imConj_imp_partition hIM hNA
  have hne_ij : i₀ ≠ j₀ := fun h => Finset.disjoint_left.mp hdisj_IJ hi_in (h ▸ hj_in)
  let f : Fin 2 ↪ Fin r :=
    ⟨fun k => if k = 0 then i₀ else j₀, fun a b h => by
      fin_cases a <;> fin_cases b <;> simp_all⟩
  let P : Finset (Fin r × Bool) :=
    (Pin0.image (·, false)) ∪ (Pin1.image (·, true))
  refine ppPReducible_of_normalForm ⟨f, P, fun a => ?_⟩
  simp only [mem_rImp]
  constructor
  · intro himp
    let b : Fin r → Bool :=
      fun k => if k ∈ EqI then a 0 else if k ∈ EqJ then a 1 else if k ∈ Pin1 then true else false
    refine ⟨b, hbackward (a 0) (a 1) himp, fun i => ?_, fun jc hjc => ?_⟩
    · fin_cases i
      · have hf0 : f 0 = i₀ := rfl
        simp [hf0, b, hi_in]
      · have hf1 : f 1 = j₀ := rfl
        have hj_notI : j₀ ∉ EqI := Finset.disjoint_right.mp hdisj_IJ hj_in
        simp [hf1, b, hj_notI, hj_in]
    · rcases Finset.mem_union.mp hjc with h0 | h1
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h0
        have hkIJ : k ∉ EqI ∪ EqJ :=
          Finset.disjoint_right.mp hdisj_P (Finset.mem_union_left _ hk)
        have hkI : k ∉ EqI := fun h => hkIJ (Finset.mem_union_left _ h)
        have hkJ : k ∉ EqJ := fun h => hkIJ (Finset.mem_union_right _ h)
        have hk1 : k ∉ Pin1 := by
          intro h1
          have : k ∈ Pin0 ∩ Pin1 := Finset.mem_inter.mpr ⟨hk, h1⟩
          -- `Disjoint Pin0 Pin1` was already ensured by `exists_imConj_imp_partition`
          exact Finset.disjoint_left.mp ‹Disjoint Pin0 Pin1› hk h1
        simp [b, hkI, hkJ, hk1]
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h1
        have hkIJ : k ∉ EqI ∪ EqJ :=
          Finset.disjoint_right.mp hdisj_P (Finset.mem_union_right _ hk)
        have hkI : k ∉ EqI := fun h => hkIJ (Finset.mem_union_left _ h)
        have hkJ : k ∉ EqJ := fun h => hkIJ (Finset.mem_union_right _ h)
        simp [b, hkI, hkJ, hk]
  · rintro ⟨b, hb, hbf, hbP⟩
    have hP0 : ∀ k ∈ Pin0, b k = false := fun k hk =>
      hbP (k, false) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩))
    have hP1 : ∀ k ∈ Pin1, b k = true := fun k hk =>
      hbP (k, true) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩))
    have h3 := (hforward b hb hP0 hP1).2.2
    have h0 : b i₀ = a 0 := hbf 0
    have h1 : b j₀ = a 1 := hbf 1
    rw [← h0, ← h1]
    exact h3

/-! ### Lemma 3 (`lemma:conj-norm`): Unique normalized `OR-conj` / `NAND-conj` formula -/

/-- **Formalization Note witness** for Lemma 3 (`dyer.tex:592-596`): on the empty relation
`∅ : BoolRel 2`, the two distinct formulas `(x₀ = 0 ∧ x₀ = 1)` and `(x₁ = 0 ∧ x₁ = 1)` both
satisfy all four normalization conditions of `dyer.tex:586-590` and both define `∅` (for both
`OR-conj` and `NAND-conj`). Hence uniqueness in Lemma 3 requires `R.Nonempty`. -/
theorem empty_rel_not_unique_normalized :
    ∃ φ₁ φ₂ : ORConjFormula 2,
      φ₁ ≠ φ₂ ∧ φ₁.IsNormalized ∧ φ₂.IsNormalized ∧
      (∀ a, a ∈ (∅ : BoolRel 2) ↔ φ₁.evalOR a) ∧
      (∀ a, a ∈ (∅ : BoolRel 2) ↔ φ₂.evalOR a) ∧
      (∀ a, a ∈ (∅ : BoolRel 2) ↔ φ₁.evalNAND a) ∧
      (∀ a, a ∈ (∅ : BoolRel 2) ↔ φ₂.evalNAND a) := by
  let φ₁ : ORConjFormula 2 := ⟨{0}, {0}, ∅⟩
  let φ₂ : ORConjFormula 2 := ⟨{1}, {1}, ∅⟩
  refine ⟨φ₁, φ₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 : (0 : Fin 2) ∈ φ₁.pins0 := Finset.mem_singleton_self 0
    rw [h] at h0
    simp [φ₂] at h0
  · simp [ORConjFormula.isNormalized_iff, φ₁]
  · simp [ORConjFormula.isNormalized_iff, φ₂]
  · intro a; simp [ORConjFormula.evalOR_iff, φ₁]
  · intro a; simp [ORConjFormula.evalOR_iff, φ₂]
  · intro a; simp [ORConjFormula.evalNAND_iff, φ₁]
  · intro a; simp [ORConjFormula.evalNAND_iff, φ₂]

/-- **Lemma 3 (OR-conj)** (`lemma:conj-norm`, `dyer.tex:592-596`): every nonempty `OR-conj`
relation is defined by a unique normalized formula. -/
theorem lemma_conj_norm_OR {r : ℕ} {R : BoolRel r} (hne : R.Nonempty) (hOR : IsORConj R) :
    ∃! φ : ORConjFormula r, φ.IsNormalized ∧ ∀ a, a ∈ R ↔ φ.evalOR a := by
  classical
  obtain ⟨ψ, hψ⟩ := hOR
  let P₀ : Finset (Fin r) := Finset.univ.filter fun i => ∀ a ∈ R, a i = false
  let P₁ : Finset (Fin r) := Finset.univ.filter fun i => ∀ a ∈ R, a i = true
  let free : Finset (Fin r) := Finset.univ.filter fun i => i ∉ P₀ ∧ i ∉ P₁
  let ValidClause (S : Finset (Fin r)) : Prop :=
    S ⊆ free ∧ ∀ a ∈ R, ∃ i ∈ S, a i = true
  let C : Finset (Finset (Fin r)) :=
    Finset.univ.filter fun S => ValidClause S ∧ ∀ T, ValidClause T → T ⊆ S → T = S
  let φ₀ : ORConjFormula r := ⟨P₀, P₁, C⟩
  have hdisj01 : Disjoint P₀ P₁ := by
    rw [Finset.disjoint_left]
    intro i h0 h1
    obtain ⟨a, ha⟩ := hne
    have := (Finset.mem_filter.mp h0).2 a ha
    have := (Finset.mem_filter.mp h1).2 a ha
    simp_all
  have hnorm0 : φ₀.IsNormalized := by
    refine ⟨fun S hS i hi => ?_, fun S hS => ?_, fun S hS T hT hST => ?_⟩
    · have hfree := (Finset.mem_filter.mp hS).2.1.1 hi
      exact (Finset.mem_filter.mp hfree).2
    · obtain ⟨⟨hSf, hShit⟩, _⟩ := (Finset.mem_filter.mp hS).2
      by_contra hlt
      push Not at hlt
      have h01 : S.card = 0 ∨ S.card = 1 := by omega
      rcases h01 with h0 | h1
      · rw [Finset.card_eq_zero] at h0
        subst h0
        obtain ⟨a, ha⟩ := hne
        obtain ⟨i, hi, _⟩ := hShit a ha
        exact Finset.notMem_empty i hi
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        have hi1 : i ∈ P₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha => by
          obtain ⟨j, hj, hja⟩ := hShit a ha
          rwa [Finset.mem_singleton.mp hj] at hja⟩
        exact (Finset.mem_filter.mp (hSf (Finset.mem_singleton_self i))).2.2 hi1
    · exact (Finset.mem_filter.mp hT).2.2 S (Finset.mem_filter.mp hS).2.1 hST
  have hdef0 : ∀ a, a ∈ R ↔ φ₀.evalOR a := by
    intro a
    constructor
    · intro ha
      exact ⟨fun i hi => (Finset.mem_filter.mp hi).2 a ha,
        fun i hi => (Finset.mem_filter.mp hi).2 a ha,
        fun S hS => (Finset.mem_filter.mp hS).2.1.2 a ha⟩
    · rintro ⟨ha0, ha1, haC⟩
      rw [hψ a]
      refine ⟨fun i hi => ha0 i ?_, fun i hi => ha1 i ?_, fun S hS => ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb => ((hψ b).mp hb).1 i hi⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb => ((hψ b).mp hb).2.1 i hi⟩
      · by_cases h1 : ∃ i ∈ S, i ∈ P₁
        · obtain ⟨i, hiS, hi1⟩ := h1
          exact ⟨i, hiS, ha1 i hi1⟩
        · push Not at h1
          let S' := S.filter fun i => i ∉ P₀
          have hS'valid : ValidClause S' := by
            refine ⟨fun i hi => ?_, fun b hb => ?_⟩
            · obtain ⟨hiS, hi0⟩ := Finset.mem_filter.mp hi
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0, h1 i hiS⟩
            · obtain ⟨i, hiS, hbi⟩ := ((hψ b).mp hb).2.2 S hS
              have hi0 : i ∉ P₀ := fun h0 => by
                have := (Finset.mem_filter.mp h0).2 b hb; simp [hbi] at this
              exact ⟨i, Finset.mem_filter.mpr ⟨hiS, hi0⟩, hbi⟩
          -- Take a minimal valid subset `T ⊆ S'`.
          let Sub := S'.powerset.filter ValidClause
          have hSub_ne : Sub.Nonempty :=
            ⟨S', Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, hS'valid⟩⟩
          obtain ⟨T, hTmem, hTmin⟩ := Finset.exists_min_image Sub Finset.card hSub_ne
          obtain ⟨hTsub, hTval⟩ := Finset.mem_filter.mp hTmem
          have hTS' : T ⊆ S' := Finset.mem_powerset.mp hTsub
          have hTC : T ∈ C := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTval, fun U hUval hUT => ?_⟩
            have hUSub : U ∈ Sub :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hUT.trans hTS'), hUval⟩
            have hcard := hTmin U hUSub
            exact Finset.eq_of_subset_of_card_le hUT hcard
          obtain ⟨i, hiT, hai⟩ := haC T hTC
          exact ⟨i, (Finset.mem_filter.mp (hTS' hiT)).1, hai⟩
  refine ⟨φ₀, ⟨hnorm0, hdef0⟩, ?_⟩
  -- Uniqueness: any normalized `φ` defining `R` must equal `φ₀`.
  rintro φ ⟨⟨hdisj, hge2, hanti⟩, hdef⟩
  have hp0 : φ.pins0 = P₀ := by
    ext i
    simp only [P₀, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi a ha; exact ((hdef a).mp ha).1 i hi
    · intro hall
      by_contra hni
      obtain ⟨a, ha⟩ := hne
      let b : Fin r → Bool := Function.update a i true
      have hb : b ∈ R := by
        rw [hdef b]
        obtain ⟨ha0, ha1, haC⟩ := (hdef a).mp ha
        refine ⟨fun j hj => ?_, fun j hj => ?_, fun S hS => ?_⟩
        · have hne_ji : j ≠ i := fun heq => hni (heq ▸ hj)
          simp [b, hne_ji, ha0 j hj]
        · by_cases hji : j = i
          · subst hji; simp [b]
          · simp [b, hji, ha1 j hj]
        · obtain ⟨j, hjS, hja⟩ := haC S hS
          refine ⟨j, hjS, ?_⟩
          by_cases hji : j = i
          · subst hji; simp [b]
          · simp [b, hji, hja]
      have := hall b hb
      simp [b] at this
  have hp1 : φ.pins1 = P₁ := by
    ext i
    simp only [P₁, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi a ha; exact ((hdef a).mp ha).2.1 i hi
    · intro hall
      by_contra hni
      have hi_not0 : i ∉ φ.pins0 := by
        rw [hp0]
        intro h0
        obtain ⟨a, ha⟩ := hne
        have := (Finset.mem_filter.mp h0).2 a ha
        have := hall a ha
        simp_all
      let b : Fin r → Bool := fun j => decide (j ≠ i ∧ j ∉ φ.pins0)
      have hb : b ∈ R := by
        rw [hdef b]
        refine ⟨fun j hj => by simp [b, hj], fun j hj => ?_, fun S hS => ?_⟩
        · have hji : j ≠ i := fun heq => hni (heq ▸ hj)
          have hj0 : j ∉ φ.pins0 := by
            rw [hp0]
            exact Finset.disjoint_right.mp hdisj01 (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, fun a ha => ((hdef a).mp ha).2.1 j hj⟩)
          simp [b, hji, hj0]
        · have hcard : 2 ≤ S.card := hge2 S hS
          have hex : ∃ j ∈ S, j ≠ i := by
            by_contra hallS
            push Not at hallS
            have hsub : S ⊆ {i} := fun j hj => Finset.mem_singleton.mpr (hallS j hj)
            have := Finset.card_le_card hsub
            simp at this; omega
          obtain ⟨j, hjS, hji⟩ := hex
          have hj0 : j ∉ φ.pins0 := (hdisj S hS j hjS).1
          exact ⟨j, hjS, by simp [b, hji, hj0]⟩
      have := hall b hb
      simp [b] at this
  have hcl : φ.clauses = C := by
    ext S
    constructor
    · intro hS
      have hvalid : ValidClause S := by
        refine ⟨fun i hi => ?_, fun a ha => ((hdef a).mp ha).2.2 S hS⟩
        have ⟨h0, h1⟩ := hdisj S hS i hi
        rw [hp0] at h0; rw [hp1] at h1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid, fun T hTval hTS => ?_⟩
      by_contra hne_TS
      let b : Fin r → Bool := fun j => decide (j ∉ P₀ ∧ j ∉ T)
      have hb : b ∈ R := by
        rw [hdef b]
        refine ⟨fun j hj => by rw [hp0] at hj; simp [b, hj], fun j hj => ?_, fun U hU => ?_⟩
        · rw [hp1] at hj
          have hj0 : j ∉ P₀ := Finset.disjoint_right.mp hdisj01 hj
          have hjT : j ∉ T := fun h => (Finset.mem_filter.mp (hTval.1 h)).2.2 hj
          simp [b, hj0, hjT]
        · have hnotSub : ¬ U ⊆ T := fun hUT => by
            have hUS : U = S := hanti U hU S hS (hUT.trans hTS)
            subst hUS
            exact hne_TS (Finset.Subset.antisymm hTS hUT)
          obtain ⟨j, hjU, hjT⟩ := Finset.not_subset.mp hnotSub
          have hj0 : j ∉ P₀ := hp0 ▸ (hdisj U hU j hjU).1
          exact ⟨j, hjU, by simp [b, hj0, hjT]⟩
      obtain ⟨j, hjT, hbj⟩ := hTval.2 b hb
      simp [b, hjT] at hbj
    · intro hS
      obtain ⟨hSval, hSmin⟩ := (Finset.mem_filter.mp hS).2
      let b : Fin r → Bool := fun j => decide (j ∉ P₀ ∧ j ∉ S)
      have hb_not : b ∉ R := fun hb => by
        obtain ⟨j, hjS, hbj⟩ := hSval.2 b hb
        simp [b, hjS] at hbj
      rw [hdef b] at hb_not
      have hb0 : ∀ j ∈ φ.pins0, b j = false := fun j hj => by rw [hp0] at hj; simp [b, hj]
      have hb1 : ∀ j ∈ φ.pins1, b j = true := fun j hj => by
        rw [hp1] at hj
        have hj0 : j ∉ P₀ := Finset.disjoint_right.mp hdisj01 hj
        have hjS : j ∉ S := fun h => (Finset.mem_filter.mp (hSval.1 h)).2.2 hj
        simp [b, hj0, hjS]
      have hexU : ∃ U ∈ φ.clauses, ∀ j ∈ U, b j = false := by
        by_contra hall
        push Not at hall
        apply hb_not
        refine ⟨hb0, hb1, fun U hU => ?_⟩
        obtain ⟨j, hjU, hbj⟩ := hall U hU
        exact ⟨j, hjU, Bool.eq_true_of_not_eq_false hbj⟩
      obtain ⟨U, hU, hbU⟩ := hexU
      have hUS : U ⊆ S := by
        intro j hjU
        have hbj := hbU j hjU
        have hj0 : j ∉ P₀ := hp0 ▸ (hdisj U hU j hjU).1
        simp only [b, decide_eq_false_iff_not, not_and, not_not] at hbj
        exact hbj hj0
      have hUval : ValidClause U := by
        refine ⟨fun i hi => ?_, fun a ha => ((hdef a).mp ha).2.2 U hU⟩
        have ⟨h0, h1⟩ := hdisj U hU i hi
        rw [hp0] at h0; rw [hp1] at h1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1⟩
      have hEq : U = S := hSmin U hUval hUS
      exact hEq ▸ hU
  exact ORConjFormula.ext hp0 hp1 hcl

/-- **Lemma 3 (NAND-conj)** (`lemma:conj-norm`, `dyer.tex:592-596`): every nonempty `NAND-conj`
relation is defined by a unique normalized formula. -/
theorem lemma_conj_norm_NAND {r : ℕ} {R : BoolRel r} (hne : R.Nonempty) (hNAND : IsNANDConj R) :
    ∃! φ : ORConjFormula r, φ.IsNormalized ∧ ∀ a, a ∈ R ↔ φ.evalNAND a := by
  have hne' : (bwComp R).Nonempty := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨fun i => !a i, mem_bwComp.mpr (by simpa using ha)⟩
  obtain ⟨φ₀, ⟨hnorm0, hdef0⟩, huniq⟩ := lemma_conj_norm_OR hne' (isORConj_bwComp_iff.mpr hNAND)
  refine ⟨φ₀.dual, ⟨ORConjFormula.isNormalized_dual.mpr hnorm0, fun a => ?_⟩, ?_⟩
  · rw [ORConjFormula.evalNAND_dual, ← hdef0, mem_bwComp]
    have heq : (fun i => !(!a i)) = a := funext fun i => Bool.not_not (a i)
    rw [heq]
  · rintro φ ⟨hnorm, hdef⟩
    have hdual_eq : φ.dual = φ₀ := by
      refine huniq φ.dual ⟨ORConjFormula.isNormalized_dual.mpr hnorm, fun a => ?_⟩
      rw [mem_bwComp, hdef]
      have hdd : φ.dual.dual = φ := by cases φ; rfl
      conv_lhs => rw [← hdd]
      rw [ORConjFormula.evalNAND_dual]
      simp only [Bool.not_not]
    have hdd : φ.dual.dual = φ := by cases φ; rfl
    rw [← hdd, hdual_eq]

/-- Canonical width of an `OR-conj` or `NAND-conj` relation (`0` for `∅`, otherwise the unique
normalized formula's width). -/
noncomputable def relWidth {r : ℕ} (R : BoolRel r) : ℕ := by
  classical
  exact if h : R.Nonempty ∧ IsORConj R then
    (lemma_conj_norm_OR h.1 h.2).exists.choose.width
  else if h' : R.Nonempty ∧ IsNANDConj R then
    (lemma_conj_norm_NAND h'.1 h'.2).exists.choose.width
  else 0

/-- Canonical maximum variable occurrence of an `OR-conj` or `NAND-conj` relation. -/
noncomputable def relMaxVarOcc {r : ℕ} (R : BoolRel r) : ℕ := by
  classical
  exact if h : R.Nonempty ∧ IsORConj R then
    (lemma_conj_norm_OR h.1 h.2).exists.choose.maxVarOcc
  else if h' : R.Nonempty ∧ IsNANDConj R then
    (lemma_conj_norm_NAND h'.1 h'.2).exists.choose.maxVarOcc
  else 0

theorem relWidth_eq_of_normalized_OR {r : ℕ} {R : BoolRel r} {φ : ORConjFormula r}
    (hne : R.Nonempty) (hnorm : φ.IsNormalized) (hdef : ∀ a, a ∈ R ↔ φ.evalOR a) :
    relWidth R = φ.width := by
  classical
  have hOR : IsORConj R := ⟨φ, hdef⟩
  have hcond : R.Nonempty ∧ IsORConj R := ⟨hne, hOR⟩
  unfold relWidth
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  have hspec := (lemma_conj_norm_OR hne hOR).exists.choose_spec
  have heq := (lemma_conj_norm_OR hne hOR).unique hspec ⟨hnorm, hdef⟩
  rw [heq]

theorem relWidth_eq_of_normalized_NAND {r : ℕ} {R : BoolRel r} {φ : ORConjFormula r}
    (hne : R.Nonempty) (hnorm : φ.IsNormalized) (hdef : ∀ a, a ∈ R ↔ φ.evalNAND a) :
    relWidth R = φ.width := by
  classical
  have hNAND : IsNANDConj R := ⟨φ, hdef⟩
  by_cases hOR : IsORConj R
  · -- If `R` is both `OR-conj` and `NAND-conj`, then its normalized `OR-conj` formula AND its
    -- normalized `NAND-conj` formula BOTH have width 0 (no clauses)!
    have hspecO := (lemma_conj_norm_OR hne hOR).exists.choose_spec
    set φO := (lemma_conj_norm_OR hne hOR).exists.choose
    have hno_cl_N : φ.clauses = ∅ := by
      by_contra hne_c
      obtain ⟨S, hS⟩ := Finset.nonempty_iff_ne_empty.mpr hne_c
      have hge2 := hnorm.2.1 S hS
      obtain ⟨i₁, hi₁, i₂, hi₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      -- Tuple `a` setting `pins1 ∪ (S \ {i₁}) ↦ true`, rest `false` is in `R`;
      -- tuple `b` setting `pins1 ∪ S ↦ true`, rest `false` is NOT in `R` (contradicting OR-conj)!
      have hdisj01 : Disjoint φ.pins0 φ.pins1 := by
        rw [Finset.disjoint_left]
        intro i h0 h1
        obtain ⟨a, ha⟩ := hne
        have := ((hdef a).mp ha).1 i h0
        have := ((hdef a).mp ha).2.1 i h1
        simp_all
      let a : Fin r → Bool := fun j => decide (j ∈ φ.pins1 ∨ (j ∈ S ∧ j ≠ i₁))
      let b : Fin r → Bool := fun j => decide (j ∈ φ.pins1 ∨ j ∈ S)
      have haR : a ∈ R := by
        rw [hdef a]
        refine ⟨fun j hj => ?_, fun j hj => by simp [a, hj], fun T hT => ?_⟩
        · have hj1 : j ∉ φ.pins1 := Finset.disjoint_left.mp hdisj01 hj
          have hjS : j ∉ S := fun h => (hnorm.1 S hS j h).1 hj
          simp [a, hj1, hjS]
        · by_cases hTS : T = S
          · rw [hTS]
            have hi1_1 : i₁ ∉ φ.pins1 := (hnorm.1 S hS i₁ hi₁).2
            exact ⟨i₁, hi₁, by simp [a, hi1_1]⟩
          · have hnot : ¬ T ⊆ S := fun h => hTS (hnorm.2.2 T hT S hS h)
            obtain ⟨j, hjT, hjS⟩ := Finset.not_subset.mp hnot
            have hj1 : j ∉ φ.pins1 := (hnorm.1 T hT j hjT).2
            exact ⟨j, hjT, by simp [a, hj1, hjS]⟩
      have hb_not : b ∉ R := fun hb => by
        obtain ⟨j, hjS, hbj⟩ := ((hdef b).mp hb).2.2 S hS
        simp [b, hjS] at hbj
      -- Yet `b` satisfies `φO` since `a ∈ R` satisfies `φO` and `a ≤ b` and `b` agrees with `a`
      -- on `φO.pins0` (`i₁ ∉ φO.pins0` because we can make `a'` with `a' i₁ = true`!).
      let a' : Fin r → Bool := fun j => decide (j ∈ φ.pins1 ∨ (j ∈ S ∧ j ≠ i₂))
      have ha'R : a' ∈ R := by
        rw [hdef a']
        refine ⟨fun j hj => ?_, fun j hj => by simp [a', hj], fun T hT => ?_⟩
        · have hj1 : j ∉ φ.pins1 := Finset.disjoint_left.mp hdisj01 hj
          have hjS : j ∉ S := fun h => (hnorm.1 S hS j h).1 hj
          simp [a', hj1, hjS]
        · by_cases hTS : T = S
          · rw [hTS]
            have hi2_1 : i₂ ∉ φ.pins1 := (hnorm.1 S hS i₂ hi₂).2
            exact ⟨i₂, hi₂, by simp [a', hi2_1]⟩
          · have hnot : ¬ T ⊆ S := fun h => hTS (hnorm.2.2 T hT S hS h)
            obtain ⟨j, hjT, hjS⟩ := Finset.not_subset.mp hnot
            have hj1 : j ∉ φ.pins1 := (hnorm.1 T hT j hjT).2
            exact ⟨j, hjT, by simp [a', hj1, hjS]⟩
      have hbR : b ∈ R := by
        rw [hspecO.2 b]
        obtain ⟨ha0, ha1, haC⟩ := (hspecO.2 a).mp haR
        obtain ⟨ha'0, _, _⟩ := (hspecO.2 a').mp ha'R
        refine ⟨fun j hj => ?_, fun j hj => ?_, fun T hT => ?_⟩
        · have hj1 : a j = false := ha0 j hj
          have hj2 : a' j = false := ha'0 j hj
          simp only [a, a', decide_eq_false_iff_not, not_or, not_and] at hj1 hj2
          simp only [b, decide_eq_false_iff_not, not_or]
          refine ⟨hj1.1, fun hjS => ?_⟩
          by_cases hji1 : j = i₁
          · exact hj2.2 hjS (hji1 ▸ hne12)
          · exact hj1.2 hjS hji1
        · have := ha1 j hj
          simp only [a, decide_eq_true_eq] at this
          simp only [b, decide_eq_true_eq]
          exact this.imp id And.left
        · obtain ⟨j, hjT, hja⟩ := haC T hT
          simp only [a, decide_eq_true_eq] at hja
          exact ⟨j, hjT, by simp only [b, decide_eq_true_eq]; exact hja.imp id And.left⟩
      exact hb_not hbR
    have hno_cl_O : φO.clauses = ∅ := by
      have hφ_def : ∀ a, a ∈ R ↔ (∀ i ∈ φ.pins0, a i = false) ∧ (∀ i ∈ φ.pins1, a i = true) := by
        intro a; rw [hdef a]; simp [ORConjFormula.evalNAND_iff, hno_cl_N]
      let φ_plain : ORConjFormula r := ⟨φ.pins0, φ.pins1, ∅⟩
      have hplain_norm : φ_plain.IsNormalized := by simp [ORConjFormula.isNormalized_iff, φ_plain]
      have hplain_def : ∀ a, a ∈ R ↔ φ_plain.evalOR a := by
        intro a; rw [hφ_def a]; simp [ORConjFormula.evalOR_iff, φ_plain]
      have heq := (lemma_conj_norm_OR hne hOR).unique hspecO ⟨hplain_norm, hplain_def⟩
      rw [heq]
    have hcond : R.Nonempty ∧ IsORConj R := ⟨hne, hOR⟩
    unfold relWidth
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    change φO.width = φ.width
    simp only [ORConjFormula.width_eq_sup, hno_cl_O, hno_cl_N]
  · have hcond1 : ¬ (R.Nonempty ∧ IsORConj R) := fun h => hOR h.2
    have hcond2 : R.Nonempty ∧ IsNANDConj R := ⟨hne, hNAND⟩
    unfold relWidth
    rw [dite_eq_right_of_eq_false (eq_false hcond1), dite_eq_left_of_eq_true (eq_true hcond2)]
    have hspec := (lemma_conj_norm_NAND hne hNAND).exists.choose_spec
    have heq := (lemma_conj_norm_NAND hne hNAND).unique hspec ⟨hnorm, hdef⟩
    rw [heq]

theorem relWidth_empty {r : ℕ} : relWidth (∅ : BoolRel r) = 0 := by
  classical
  simp [relWidth]

theorem relMaxVarOcc_empty {r : ℕ} : relMaxVarOcc (∅ : BoolRel r) = 0 := by
  classical
  simp [relMaxVarOcc]

theorem relMaxVarOcc_eq_of_normalized_OR {r : ℕ} {R : BoolRel r} {φ : ORConjFormula r}
    (hne : R.Nonempty) (hnorm : φ.IsNormalized) (hdef : ∀ a, a ∈ R ↔ φ.evalOR a) :
    relMaxVarOcc R = φ.maxVarOcc := by
  classical
  have hOR : IsORConj R := ⟨φ, hdef⟩
  have hcond : R.Nonempty ∧ IsORConj R := ⟨hne, hOR⟩
  unfold relMaxVarOcc
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  have hspec := (lemma_conj_norm_OR hne hOR).exists.choose_spec
  have heq := (lemma_conj_norm_OR hne hOR).unique hspec ⟨hnorm, hdef⟩
  rw [heq]

theorem relMaxVarOcc_eq_of_normalized_NAND {r : ℕ} {R : BoolRel r} {φ : ORConjFormula r}
    (hne : R.Nonempty) (hnorm : φ.IsNormalized) (hdef : ∀ a, a ∈ R ↔ φ.evalNAND a) :
    relMaxVarOcc R = φ.maxVarOcc := by
  classical
  have hNAND : IsNANDConj R := ⟨φ, hdef⟩
  by_cases hOR : IsORConj R
  · have hspecO := (lemma_conj_norm_OR hne hOR).exists.choose_spec
    set φO := (lemma_conj_norm_OR hne hOR).exists.choose
    have hw_eq : φO.width = φ.width := by
      rw [← relWidth_eq_of_normalized_OR hne hspecO.1 hspecO.2,
        relWidth_eq_of_normalized_NAND hne hnorm hdef]
    have hno_cl_O : φO.clauses = ∅ := by
      have hw0 : relWidth R = 0 := by
        rw [relWidth_eq_of_normalized_NAND hne hnorm hdef]
        by_contra hwne
        have hcl_ne : φ.clauses.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          simp [ORConjFormula.width_eq_sup, hemp] at hwne
        obtain ⟨S, hS⟩ := hcl_ne
        have h2 := hnorm.2.1 S hS
        have hdisj : Disjoint φ.pins0 φ.pins1 := by
          rw [Finset.disjoint_left]; intro i h0 h1
          obtain ⟨a, ha⟩ := hne
          have := ((hdef a).mp ha).1 i h0; have := ((hdef a).mp ha).2.1 i h1; simp_all
        obtain ⟨i₁, hi₁, i₂, hi₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        let a : Fin r → Bool := fun j => decide (j ∈ φ.pins1 ∨ (j ∈ S ∧ j ≠ i₁))
        let a' : Fin r → Bool := fun j => decide (j ∈ φ.pins1 ∨ (j ∈ S ∧ j ≠ i₂))
        let b : Fin r → Bool := fun j => decide (j ∈ φ.pins1 ∨ j ∈ S)
        have haR : a ∈ R := by
          rw [hdef a]
          refine ⟨fun j hj => by
            have hj1 := Finset.disjoint_left.mp hdisj hj
            have hjS : j ∉ S := fun h => (hnorm.1 S hS j h).1 hj
            simp [a, hj1, hjS], fun j hj => by simp [a, hj], fun T hT => ?_⟩
          by_cases hTS : T = S
          · rw [hTS]; exact ⟨i₁, hi₁, by simp [a, (hnorm.1 S hS i₁ hi₁).2]⟩
          · obtain ⟨j, hjT, hjS⟩ := Finset.not_subset.mp (fun h => hTS (hnorm.2.2 T hT S hS h))
            exact ⟨j, hjT, by simp [a, (hnorm.1 T hT j hjT).2, hjS]⟩
        have ha'R : a' ∈ R := by
          rw [hdef a']
          refine ⟨fun j hj => by
            have hj1 := Finset.disjoint_left.mp hdisj hj
            have hjS : j ∉ S := fun h => (hnorm.1 S hS j h).1 hj
            simp [a', hj1, hjS], fun j hj => by simp [a', hj], fun T hT => ?_⟩
          by_cases hTS : T = S
          · rw [hTS]; exact ⟨i₂, hi₂, by simp [a', (hnorm.1 S hS i₂ hi₂).2]⟩
          · obtain ⟨j, hjT, hjS⟩ := Finset.not_subset.mp (fun h => hTS (hnorm.2.2 T hT S hS h))
            exact ⟨j, hjT, by simp [a', (hnorm.1 T hT j hjT).2, hjS]⟩
        have hbR : b ∈ R := by
          rw [hspecO.2 b]
          obtain ⟨ha0, ha1, haC⟩ := (hspecO.2 a).mp haR
          obtain ⟨ha'0, _, _⟩ := (hspecO.2 a').mp ha'R
          refine ⟨fun j hj => ?_, fun j hj => ?_, fun T hT => ?_⟩
          · have hj1 := ha0 j hj; have hj2 := ha'0 j hj
            simp only [a, a', decide_eq_false_iff_not, not_or, not_and] at hj1 hj2
            simp only [b, decide_eq_false_iff_not, not_or]
            refine ⟨hj1.1, fun hjS => ?_⟩
            by_cases hji : j = i₁
            · exact hj2.2 hjS (hji ▸ hne12)
            · exact hj1.2 hjS hji
          · have := ha1 j hj; simp only [a, decide_eq_true_eq] at this
            simp only [b, decide_eq_true_eq]; exact this.imp id And.left
          · obtain ⟨j, hjT, hja⟩ := haC T hT; simp only [a, decide_eq_true_eq] at hja
            exact ⟨j, hjT, by simp only [b, decide_eq_true_eq]; exact hja.imp id And.left⟩
        obtain ⟨j, hjS, hbj⟩ := ((hdef b).mp hbR).2.2 S hS
        simp [b, hjS] at hbj
      rw [relWidth_eq_of_normalized_OR hne hspecO.1 hspecO.2] at hw0
      ext S; simp only [Finset.notMem_empty, iff_false]; intro hS
      have h2 := hspecO.1.2.1 S hS
      have hle : S.card ≤ φO.width := Finset.le_sup (f := Finset.card) hS
      omega
    have hno_cl_N : φ.clauses = ∅ := by
      have hw0 : φ.width = 0 := by rw [← hw_eq]; simp [ORConjFormula.width_eq_sup, hno_cl_O]
      ext S; simp only [Finset.notMem_empty, iff_false]; intro hS
      have h2 := hnorm.2.1 S hS
      have hle : S.card ≤ φ.width := Finset.le_sup (f := Finset.card) hS
      omega
    have hpins_eq : φO.pins0 = φ.pins0 ∧ φO.pins1 = φ.pins1 := by
      let φ_plain : ORConjFormula r := ⟨φ.pins0, φ.pins1, ∅⟩
      have hplain_norm : φ_plain.IsNormalized := by simp [ORConjFormula.isNormalized_iff, φ_plain]
      have hplain_def : ∀ a, a ∈ R ↔ φ_plain.evalOR a := fun a => by
        rw [hdef a]; simp [ORConjFormula.evalOR_iff, ORConjFormula.evalNAND_iff, hno_cl_N, φ_plain]
      have heq := (lemma_conj_norm_OR hne hOR).unique hspecO ⟨hplain_norm, hplain_def⟩
      exact ⟨by simpa [φ_plain] using congrArg ORConjFormula.pins0 heq,
        by simpa [φ_plain] using congrArg ORConjFormula.pins1 heq⟩
    have hcond : R.Nonempty ∧ IsORConj R := ⟨hne, hOR⟩
    unfold relMaxVarOcc
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    change φO.maxVarOcc = φ.maxVarOcc
    simp only [ORConjFormula.maxVarOcc_eq_sup, hno_cl_O, hno_cl_N, hpins_eq.1, hpins_eq.2]
  · have hcond1 : ¬ (R.Nonempty ∧ IsORConj R) := fun h => hOR h.2
    have hcond2 : R.Nonempty ∧ IsNANDConj R := ⟨hne, hNAND⟩
    unfold relMaxVarOcc
    rw [dite_eq_right_of_eq_false (eq_false hcond1), dite_eq_left_of_eq_true (eq_true hcond2)]
    have hspec := (lemma_conj_norm_NAND hne hNAND).exists.choose_spec
    have heq := (lemma_conj_norm_NAND hne hNAND).unique hspec ⟨hnorm, hdef⟩
    rw [heq]

theorem relWidth_eq_zero_or_two_le' {r : ℕ} {R : BoolRel r} (hne : R.Nonempty)
    (h : IsORConj R ∨ IsNANDConj R) : relWidth R = 0 ∨ 2 ≤ relWidth R := by
  rcases h with hO | hN
  · obtain ⟨φ, ⟨hnorm, hdef⟩, _⟩ := lemma_conj_norm_OR hne hO
    rw [relWidth_eq_of_normalized_OR hne hnorm hdef]
    rcases φ.clauses.eq_empty_or_nonempty with hemp | hcl
    · left; simp [ORConjFormula.width_eq_sup, hemp]
    · right; obtain ⟨S, hS⟩ := hcl
      exact (hnorm.2.1 S hS).trans (Finset.le_sup (f := Finset.card) hS)
  · obtain ⟨φ, ⟨hnorm, hdef⟩, _⟩ := lemma_conj_norm_NAND hne hN
    rw [relWidth_eq_of_normalized_NAND hne hnorm hdef]
    rcases φ.clauses.eq_empty_or_nonempty with hemp | hcl
    · left; simp [ORConjFormula.width_eq_sup, hemp]
    · right; obtain ⟨S, hS⟩ := hcl
      exact (hnorm.2.1 S hS).trans (Finset.le_sup (f := Finset.card) hS)

theorem relWidth_bwComp {r : ℕ} {R : BoolRel r} (h : IsORConj R ∨ IsNANDConj R) :
    relWidth (bwComp R) = relWidth R := by
  classical
  rcases R.eq_empty_or_nonempty with rfl | hne
  · simp [bwComp, relWidth]
  have hne' : (bwComp R).Nonempty := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨fun i => !a i, mem_bwComp.mpr (by simpa using ha)⟩
  rcases h with hOR | hNAND
  · obtain ⟨φ, ⟨hnorm, hdef⟩, _⟩ := lemma_conj_norm_OR hne hOR
    rw [relWidth_eq_of_normalized_OR hne hnorm hdef]
    have hw : φ.dual.width = φ.width := rfl
    rw [← hw]
    refine relWidth_eq_of_normalized_NAND hne'
      (ORConjFormula.isNormalized_dual.mpr hnorm) fun a => ?_
    rw [mem_bwComp, hdef, ORConjFormula.evalNAND_dual]
  · obtain ⟨φ, ⟨hnorm, hdef⟩, _⟩ := lemma_conj_norm_NAND hne hNAND
    rw [relWidth_eq_of_normalized_NAND hne hnorm hdef]
    have hw : φ.dual.width = φ.width := rfl
    rw [← hw]
    refine relWidth_eq_of_normalized_OR hne' (ORConjFormula.isNormalized_dual.mpr hnorm) fun a => ?_
    rw [mem_bwComp, hdef]
    have hdd : φ.dual.dual = φ := by cases φ; rfl
    conv_lhs => rw [← hdd]
    rw [ORConjFormula.evalNAND_dual]
    simp only [Bool.not_not]

/-! ### Lemma 4 (`lemma:ORconj-OR`): ppp-defining `R_{OR,j}` / `R_{NAND,j}` -/

/-- Zero-auxiliary-variable realization of `R_{OR,j}` inside an `OR-conj` relation of width `w`
for every `2 ≤ j ≤ w` (used both for Lemma 4 and for Proposition 14). -/
theorem exists_orConj_orK_pinning {r : ℕ} {R : BoolRel r} (hne : R.Nonempty) (hOR : IsORConj R)
    {j : ℕ} (hj2 : 2 ≤ j) (hjw : j ≤ relWidth R) :
    ∃ (f : Fin j ↪ Fin r) (Pin0 Pin1 : Finset (Fin r)),
      Disjoint (Finset.univ.image f) (Pin0 ∪ Pin1) ∧ Disjoint Pin0 Pin1 ∧
      (∀ k, k ∈ Finset.univ.image f ∨ k ∈ Pin0 ∨ k ∈ Pin1) ∧
      ∀ a : Fin j → Bool,
        a ∈ rOrK j ↔
          (fun k =>
            if h : ∃ i, f i = k then a (Classical.choose h)
            else if k ∈ Pin1 then true else false) ∈ R := by
  classical
  obtain ⟨φ, ⟨hnorm, hdef⟩, _⟩ := lemma_conj_norm_OR hne hOR
  rw [relWidth_eq_of_normalized_OR hne hnorm hdef] at hjw
  have hcl_ne : φ.clauses.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [ORConjFormula.width_eq_sup, hemp] at hjw
    omega
  obtain ⟨S, hS, hSmax⟩ := Finset.exists_mem_eq_sup φ.clauses hcl_ne Finset.card
  have hScard : j ≤ S.card := by rwa [← hSmax]
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hScard
  let e : Fin j ≃ T := (Fintype.equivFinOfCardEq (by simpa using hTcard)).symm
  let f : Fin j ↪ Fin r := ⟨fun i => (e i).1, fun i₁ i₂ h => e.injective (Subtype.ext h)⟩
  have himg : Finset.univ.image f = T := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro hk; exact ⟨e.symm ⟨k, hk⟩, congrArg Subtype.val (e.apply_symm_apply ⟨k, hk⟩)⟩
  let Pin0 : Finset (Fin r) := φ.pins0 ∪ (S \ T)
  let Pin1 : Finset (Fin r) := (φ.pins0 ∪ S)ᶜ
  have hdisj01 : Disjoint φ.pins0 φ.pins1 := by
    rw [Finset.disjoint_left]
    intro i h0 h1
    obtain ⟨a, ha⟩ := hne
    have := ((hdef a).mp ha).1 i h0
    have := ((hdef a).mp ha).2.1 i h1
    simp_all
  refine ⟨f, Pin0, Pin1, ?_, ?_, ?_, fun a => ?_⟩
  · rw [himg, Finset.disjoint_left]
    intro k hkT hkP
    rcases Finset.mem_union.mp hkP with h0 | h1
    · rcases Finset.mem_union.mp h0 with hp0 | hST
      · exact (hnorm.1 S hS k (hTS hkT)).1 hp0
      · exact (Finset.mem_sdiff.mp hST).2 hkT
    · exact (Finset.mem_compl.mp h1) (Finset.mem_union_right _ (hTS hkT))
  · rw [Finset.disjoint_left]
    intro k h0 h1
    rcases Finset.mem_union.mp h0 with hp0 | hST
    · exact (Finset.mem_compl.mp h1) (Finset.mem_union_left _ hp0)
    · exact (Finset.mem_compl.mp h1) (Finset.mem_union_right _ (Finset.mem_sdiff.mp hST).1)
  · intro k
    rw [himg]
    by_cases hkT : k ∈ T
    · exact Or.inl hkT
    by_cases hk0 : k ∈ φ.pins0
    · exact Or.inr (Or.inl (Finset.mem_union_left _ hk0))
    by_cases hkS : k ∈ S
    · exact Or.inr (Or.inl (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hkS, hkT⟩)))
    · exact Or.inr (Or.inr (Finset.mem_compl.mpr (by simp [hk0, hkS])))
  · set b : Fin r → Bool := fun k =>
      if h : ∃ i, f i = k then a (Classical.choose h)
      else if k ∈ Pin1 then true else false
    have hb_f : ∀ i : Fin j, b (f i) = a i := fun i => by
      have hex : ∃ i', f i' = f i := ⟨i, rfl⟩
      simp only [b, hex, ↓reduceDIte]
      exact congrArg a (f.injective (Classical.choose_spec hex))
    have hb_notT : ∀ k ∉ T, b k = if k ∈ Pin1 then true else false := fun k hk => by
      have hnex : ¬ ∃ i, f i = k := by
        rintro ⟨i, rfl⟩
        exact hk (himg ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      simp [b, hnex]
    rw [hdef b]
    simp only [mem_rOrK, ORConjFormula.evalOR_iff]
    constructor
    · intro ha_ne
      have hex_t : ∃ i : Fin j, a i = true := by
        by_contra hall
        push Not at hall
        apply ha_ne
        funext i; exact Bool.eq_false_iff.mpr (hall i)
      refine ⟨fun k hk => ?_, fun k hk => ?_, fun C hC => ?_⟩
      · have hkT : k ∉ T := fun h => (hnorm.1 S hS k (hTS h)).1 hk
        have hk1 : k ∉ Pin1 := fun h => (Finset.mem_compl.mp h) (Finset.mem_union_left _ hk)
        rw [hb_notT k hkT]; simp [hk1]
      · have hkT : k ∉ T := fun h => (hnorm.1 S hS k (hTS h)).2 hk
        have hk0 : k ∉ φ.pins0 := Finset.disjoint_right.mp hdisj01 hk
        have hkS : k ∉ S := fun h => (hnorm.1 S hS k h).2 hk
        have hk1 : k ∈ Pin1 := Finset.mem_compl.mpr (by simp [hk0, hkS])
        rw [hb_notT k hkT]; simp [hk1]
      · by_cases hCS : C = S
        · subst hCS
          obtain ⟨i, hai⟩ := hex_t
          exact ⟨f i, hTS (himg ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩),
            (hb_f i).trans hai⟩
        · have hnotSub : ¬ C ⊆ S := fun h => hCS (hnorm.2.2 C hC S hS h)
          obtain ⟨k, hkC, hkS⟩ := Finset.not_subset.mp hnotSub
          have hk0 : k ∉ φ.pins0 := (hnorm.1 C hC k hkC).1
          have hkT : k ∉ T := fun h => hkS (hTS h)
          have hk1 : k ∈ Pin1 := Finset.mem_compl.mpr (by simp [hk0, hkS])
          exact ⟨k, hkC, by rw [hb_notT k hkT]; simp [hk1]⟩
    · rintro ⟨_, _, hcl⟩ ha0
      obtain ⟨k, hkS, hbk⟩ := hcl S hS
      by_cases hkT : k ∈ T
      · rw [← himg] at hkT
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hkT
        rw [hb_f i, ha0] at hbk
        simp at hbk
      · have hk1 : k ∉ Pin1 := fun h => (Finset.mem_compl.mp h) (Finset.mem_union_right _ hkS)
        rw [hb_notT k hkT] at hbk
        simp [hk1] at hbk

/-- **Lemma 4 (OR-conj)** (`lemma:ORconj-OR`, `dyer.tex:605-610`): if `R ∈ OR-conj` has width `w`,
then `R_{OR,j} ≤_ppp R` for all `2 ≤ j ≤ w`. -/
theorem lemma_ORconj_OR {r : ℕ} {R : BoolRel r} (hOR : IsORConj R) {j : ℕ}
    (hj2 : 2 ≤ j) (hjw : j ≤ relWidth R) : PPPReducible (rOrK j) R := by
  classical
  have hne : R.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp [relWidth] at hjw
    omega
  obtain ⟨f, Pin0, Pin1, hdisj_img, hdisj_P, hcov, hspec⟩ :=
    exists_orConj_orK_pinning hne hOR hj2 hjw
  let P : Finset (Fin r × Bool) := (Pin0.image (·, false)) ∪ (Pin1.image (·, true))
  refine ppPReducible_of_normalForm ⟨f, P, fun a => ?_⟩
  rw [hspec a]
  constructor
  · intro hb
    refine ⟨_, hb, fun i => ?_, fun jc hjc => ?_⟩
    · have hex : ∃ i', f i' = f i := ⟨i, rfl⟩
      simp only [hex, ↓reduceDIte]
      exact congrArg a (f.injective (Classical.choose_spec hex))
    · rcases Finset.mem_union.mp hjc with h0 | h1
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h0
        have hnex : ¬ ∃ i, f i = k := by
          rintro ⟨i, rfl⟩
          exact Finset.disjoint_left.mp hdisj_img (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
            (Finset.mem_union_left _ hk)
        have hk1 : k ∉ Pin1 := Finset.disjoint_left.mp hdisj_P hk
        simp [hnex, hk1]
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h1
        have hnex : ¬ ∃ i, f i = k := by
          rintro ⟨i, rfl⟩
          exact Finset.disjoint_left.mp hdisj_img (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
            (Finset.mem_union_right _ hk)
        simp [hnex, hk]
  · rintro ⟨b, hb, hbf, hbP⟩
    convert hb using 1
    funext k
    rcases hcov k with hkimg | hk0 | hk1
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hkimg
      have hex : ∃ i', f i' = f i := ⟨i, rfl⟩
      simp only [hex, ↓reduceDIte]
      rw [f.injective (Classical.choose_spec hex), ← hbf i]
    · have hnex : ¬ ∃ i, f i = k := by
        rintro ⟨i, rfl⟩
        exact Finset.disjoint_left.mp hdisj_img (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
          (Finset.mem_union_left _ hk0)
      have hk1' : k ∉ Pin1 := Finset.disjoint_left.mp hdisj_P hk0
      simp only [hnex, ↓reduceDIte, hk1', ↓reduceIte]
      exact (hbP (k, false) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, hk0, rfl⟩))).symm
    · have hnex : ¬ ∃ i, f i = k := by
        rintro ⟨i, rfl⟩
        exact Finset.disjoint_left.mp hdisj_img (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
          (Finset.mem_union_right _ hk1)
      simp only [hnex, ↓reduceDIte, hk1, ↓reduceIte]
      exact (hbP (k, true) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, hk1, rfl⟩))).symm

/-- **Lemma 4 (NAND-conj)** (`lemma:ORconj-OR`, `dyer.tex:605-610`): if `R ∈ NAND-conj` has width
`w`, then `R_{NAND,j} ≤_ppp R` for all `2 ≤ j ≤ w`. -/
theorem lemma_NANDconj_NAND {r : ℕ} {R : BoolRel r} (hNAND : IsNANDConj R) {j : ℕ}
    (hj2 : 2 ≤ j) (hjw : j ≤ relWidth R) : PPPReducible (rNandK j) R := by
  have hOR : IsORConj (bwComp R) := isORConj_bwComp_iff.mpr hNAND
  have hw : relWidth (bwComp R) = relWidth R := relWidth_bwComp (Or.inr hNAND)
  have h := (lemma_ORconj_OR hOR hj2 (hw.symm ▸ hjw)).bwComp
  rwa [bwComp_rOrK, bwComp_bwComp] at h

/-! ### Proposition 5 (`prop:OR-monotone`): `OR-conj` ↔ pseudo-monotone -/

/-- **Proposition 5 (OR-conj)** (`prop:OR-monotone`, `dyer.tex:624-629`): a Boolean relation is in
`OR-conj` if and only if it is pseudo-monotone. -/
theorem prop_OR_monotone {r : ℕ} (R : BoolRel r) : IsORConj R ↔ IsPseudoMonotone R := by
  classical
  constructor
  · rintro ⟨φ, hφ⟩ a ha b hconst hle
    obtain ⟨ha0, ha1, haC⟩ := (hφ a).mp ha
    rw [hφ b]
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun S hS => ?_⟩
    · have hci : IsConstCol R i := ⟨false, fun x hx => ((hφ x).mp hx).1 i hi⟩
      rw [hconst i hci, ha0 i hi]
    · have hai := ha1 i hi
      have hle_i := hle i
      cases hbi : b i
      · rw [hai, hbi] at hle_i; exact absurd hle_i (by decide)
      · rfl
    · obtain ⟨i, hiS, hai⟩ := haC S hS
      have hle_i := hle i
      refine ⟨i, hiS, ?_⟩
      cases hbi : b i
      · rw [hai, hbi] at hle_i; exact absurd hle_i (by decide)
      · rfl
  · intro hpm
    rcases R.eq_empty_or_nonempty with rfl | hne
    · refine ⟨⟨∅, ∅, {∅}⟩, fun a => ?_⟩
      simp [ORConjFormula.evalOR_iff]
    · let P₀ : Finset (Fin r) := Finset.univ.filter fun i => ∀ a ∈ R, a i = false
      let P₁ : Finset (Fin r) := Finset.univ.filter fun i => ∀ a ∈ R, a i = true
      let Bad : Finset (Fin r → Bool) :=
        Finset.univ.filter fun x =>
          x ∉ R ∧ (∀ i ∈ P₀, x i = false) ∧ (∀ i ∈ P₁, x i = true)
      let clauseOf (x : Fin r → Bool) : Finset (Fin r) :=
        Finset.univ.filter fun i => i ∉ P₀ ∧ i ∉ P₁ ∧ x i = false
      refine ⟨⟨P₀, P₁, Bad.image clauseOf⟩, fun a => ?_⟩
      constructor
      · intro ha
        refine ⟨fun i hi => (Finset.mem_filter.mp hi).2 a ha,
          fun i hi => (Finset.mem_filter.mp hi).2 a ha, fun S hS => ?_⟩
        obtain ⟨x, hxBad, rfl⟩ := Finset.mem_image.mp hS
        obtain ⟨hxR, hx0, hx1⟩ := (Finset.mem_filter.mp hxBad).2
        by_contra hall
        push Not at hall
        have hle : ∀ i : Fin r, a i ≤ x i := by
          intro i
          by_cases hi0 : i ∈ P₀
          · rw [(Finset.mem_filter.mp hi0).2 a ha, hx0 i hi0]
          by_cases hi1 : i ∈ P₁
          · rw [(Finset.mem_filter.mp hi1).2 a ha, hx1 i hi1]
          · cases hxi : x i
            · have hiC : i ∈ clauseOf x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0, hi1, hxi⟩
              have hai := Bool.eq_false_iff.mpr (hall i hiC)
              simp [hai]
            · simp
        have hconst : ∀ i, IsConstCol R i → x i = a i := by
          rintro i ⟨c, hc⟩
          cases c
          · have hi0 : i ∈ P₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
            rw [hx0 i hi0, hc a ha]
          · have hi1 : i ∈ P₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
            rw [hx1 i hi1, hc a ha]
        exact hxR (hpm a ha x hconst hle)
      · rintro ⟨ha0, ha1, haC⟩
        by_contra haR
        have haBad : a ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haR, ha0, ha1⟩
        obtain ⟨i, hiC, hai⟩ := haC (clauseOf a) (Finset.mem_image.mpr ⟨a, haBad, rfl⟩)
        have hfa := (Finset.mem_filter.mp hiC).2.2.2
        simp [hai] at hfa

/-- **Proposition 5 (NAND-conj)** (`prop:OR-monotone`, `dyer.tex:624-629`): a Boolean relation is
in `NAND-conj` if and only if it is pseudo-antitone. -/
theorem prop_NAND_antitone {r : ℕ} (R : BoolRel r) : IsNANDConj R ↔ IsPseudoAntitone R := by
  rw [← isORConj_bwComp_iff, ← isPseudoMonotone_bwComp_iff]
  exact prop_OR_monotone (bwComp R)

end Papers.arxiv_1001_4987
