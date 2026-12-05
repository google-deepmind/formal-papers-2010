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
public import Papers.arxiv_1001_4987.Relations
public import Papers.arxiv_1001_4987.SimEq
public import Papers.arxiv_1001_4987.SimEqOrNand
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Relation classification: Lemma 10 and Theorem 11

This module completes Section 5 of the paper (`dyer.tex:768-897`):
* **Lemma 10** (`lemma:OR-OR`): if `R₀, R₁ ∈ OR-conj`, then `R₀ + R₁` is in `OR-conj`, in
  `NAND-conj`, or has a ppp equality core (`HasPPPEqCore`, hence `3`-simulates equality).
* **Theorem 11** (`thrm:trichotomy`): every Boolean relation `R` is in `OR-conj`, in `NAND-conj`,
  or `3`-simulates equality (with explicit `BinaryEqGadget` via `HasPPPEqCore`).

## Main results

* `Papers.arxiv_1001_4987.lemma_OR_OR_core`, `Papers.arxiv_1001_4987.lemma_OR_OR`: **Lemma 10**.
* `Papers.arxiv_1001_4987.thrm_trichotomy_core`, `Papers.arxiv_1001_4987.thrm_trichotomy`:
  **Theorem 11**.
-/

public section

namespace Papers.arxiv_1001_4987

/-! ### Helper lemmas for projections, slices, width-0 relations, and binary classification -/

/-- Project `R` onto two distinct coordinates `(i, j)`. -/
private def proj2 {r : ℕ} (i j : Fin r) (R : BoolRel r) : BoolRel 2 := by
  classical
  exact Finset.univ.filter fun a => ∃ b ∈ R, b i = a 0 ∧ b j = a 1

private theorem mem_proj2 {r : ℕ} {i j : Fin r} {R : BoolRel r} {a : Fin 2 → Bool} :
    a ∈ proj2 i j R ↔ ∃ b ∈ R, b i = a 0 ∧ b j = a 1 := by
  classical
  simp [proj2]

private theorem mem_relSum_of_false {r : ℕ} {R₀ R₁ : BoolRel r} {a : Fin (r + 1) → Bool}
    (h0 : a 0 = false) : a ∈ relSum R₀ R₁ ↔ a ∘ Fin.succ ∈ R₀ := by
  simp [mem_relSum, h0]

private theorem mem_relSum_of_true {r : ℕ} {R₀ R₁ : BoolRel r} {a : Fin (r + 1) → Bool}
    (h0 : a 0 = true) : a ∈ relSum R₀ R₁ ↔ a ∘ Fin.succ ∈ R₁ := by
  simp [mem_relSum, h0]

private theorem proj2_ppp {r : ℕ} {i j : Fin r} (hne : i ≠ j) (R : BoolRel r) :
    PPPReducible (proj2 i j R) R := by
  let f : Fin 2 ↪ Fin r :=
    ⟨fun t => if t = 0 then i else j, fun a b h => by fin_cases a <;> fin_cases b <;> simp_all⟩
  refine ppPReducible_of_normalForm ⟨f, ∅, fun a => ?_⟩
  rw [mem_proj2]
  refine exists_congr fun b => and_congr_right fun _ => ?_
  simp only [Finset.notMem_empty, false_implies, implies_true, and_true]
  constructor
  · rintro ⟨h0, h1⟩ t; fin_cases t <;> simpa [f]
  · intro hall
    exact ⟨hall 0, hall 1⟩

private theorem rImp_ppp_rPmi : PPPReducible rImp rPmi := by
  have heq : permuteCol (Equiv.swap (0 : Fin 2) 1) rPmi = rImp := by
    ext a; simp only [mem_permuteCol, mem_rPmi, mem_rImp]
    cases h0 : a 0 <;> cases h1 : a 1 <;> simp [h0, h1]
  rw [← heq]
  exact .permute _ (.refl rPmi)

/-- Classification of any 2-ary relation with no constant columns. -/
private theorem classify_nonconst_binary (S : BoolRel 2)
    (h0 : ¬ IsConstCol S 0) (h1 : ¬ IsConstCol S 1) :
    IsComplete S ∨ S = rEq ∨ S = rNeq ∨ S = rImp ∨ S = rPmi ∨ S = rOr ∨ S = rNand := by
  classical
  let t00 : Fin 2 → Bool := fun _ => false
  let t01 : Fin 2 → Bool := fun i => decide (i = 1)
  let t10 : Fin 2 → Bool := fun i => decide (i = 0)
  let t11 : Fin 2 → Bool := fun _ => true
  have hmem_iff : ∀ (P : Bool → Bool → Prop)
      [DecidablePred (fun a : Fin 2 → Bool => P (a 0) (a 1))],
      ((t00 ∈ S ↔ P false false) ∧ (t01 ∈ S ↔ P false true) ∧
       (t10 ∈ S ↔ P true false) ∧ (t11 ∈ S ↔ P true true)) →
      S = Finset.univ.filter (fun a : Fin 2 → Bool => P (a 0) (a 1)) := by
    intro P _ ⟨h00, h01, h10, h11⟩
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases ha0 : a 0 <;> cases ha1 : a 1
    · have : a = t00 := by funext i; fin_cases i <;> simp [t00, ha0, ha1]
      rwa [this]
    · have : a = t01 := by funext i; fin_cases i <;> simp [t01, ha0, ha1]
      rwa [this]
    · have : a = t10 := by funext i; fin_cases i <;> simp [t10, ha0, ha1]
      rwa [this]
    · have : a = t11 := by funext i; fin_cases i <;> simp [t11, ha0, ha1]
      rwa [this]
  have hnc : ∀ (b00 b01 b10 b11 : Bool),
      (t00 ∈ S ↔ b00 = true) → (t01 ∈ S ↔ b01 = true) →
      (t10 ∈ S ↔ b10 = true) → (t11 ∈ S ↔ b11 = true) →
      (b00 = true ∨ b01 = true) ∧ (b10 = true ∨ b11 = true) ∧
      (b00 = true ∨ b10 = true) ∧ (b01 = true ∨ b11 = true) := by
    intro b00 b01 b10 b11 e00 e01 e10 e11
    have ex_val : ∀ (col : Fin 2) (c : Bool), ∃ a ∈ S, a col = c := fun col c => by
      by_contra hall; push Not at hall
      exact (if h : col = 0 then h ▸ h0 else (show col = 1 by fin_cases col <;> simp_all) ▸ h1)
        ⟨!c, fun a ha => by cases hc : a col <;> cases c <;> simp_all⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨a, ha, ha0⟩ := ex_val 0 false
      cases ha1 : a 1
      · left; exact e00.mp (by convert ha; funext i; fin_cases i <;> simp [t00, ha0, ha1])
      · right; exact e01.mp (by convert ha; funext i; fin_cases i <;> simp [t01, ha0, ha1])
    · obtain ⟨a, ha, ha0⟩ := ex_val 0 true
      cases ha1 : a 1
      · left; exact e10.mp (by convert ha; funext i; fin_cases i <;> simp [t10, ha0, ha1])
      · right; exact e11.mp (by convert ha; funext i; fin_cases i <;> simp [t11, ha0, ha1])
    · obtain ⟨a, ha, ha1⟩ := ex_val 1 false
      cases ha0 : a 0
      · left; exact e00.mp (by convert ha; funext i; fin_cases i <;> simp [t00, ha0, ha1])
      · right; exact e10.mp (by convert ha; funext i; fin_cases i <;> simp [t10, ha0, ha1])
    · obtain ⟨a, ha, ha1⟩ := ex_val 1 true
      cases ha0 : a 0
      · left; exact e01.mp (by convert ha; funext i; fin_cases i <;> simp [t01, ha0, ha1])
      · right; exact e11.mp (by convert ha; funext i; fin_cases i <;> simp [t11, ha0, ha1])
  have h4 := hnc (decide (t00 ∈ S)) (decide (t01 ∈ S)) (decide (t10 ∈ S)) (decide (t11 ∈ S))
    (by simp) (by simp) (by simp) (by simp)
  cases h00 : decide (t00 ∈ S) <;> cases h01 : decide (t01 ∈ S) <;>
    cases h10 : decide (t10 ∈ S) <;> cases h11 : decide (t11 ∈ S)
  all_goals simp [h00, h01, h10, h11] at h4
  · -- `01, 10` = `rNeq`
    right; right; left
    exact hmem_iff (fun x y => x ≠ y)
      ⟨by simp [decide_eq_false_iff_not.mp h00], by simp [of_decide_eq_true h01],
       by simp [of_decide_eq_true h10], by simp [decide_eq_false_iff_not.mp h11]⟩
  · -- `01, 10, 11` = `rOr`
    right; right; right; right; right; left
    exact hmem_iff (fun x y => x = true ∨ y = true)
      ⟨by simp [decide_eq_false_iff_not.mp h00], by simp [of_decide_eq_true h01],
       by simp [of_decide_eq_true h10], by simp [of_decide_eq_true h11]⟩
  · -- `00, 11` = `rEq`
    right; left
    exact hmem_iff (fun x y => x = y)
      ⟨by simp [of_decide_eq_true h00], by simp [decide_eq_false_iff_not.mp h01],
       by simp [decide_eq_false_iff_not.mp h10], by simp [of_decide_eq_true h11]⟩
  · -- `00, 10, 11` = `rPmi`
    right; right; right; right; left
    exact hmem_iff (fun x y => y = true → x = true)
      ⟨by simp [of_decide_eq_true h00], by simp [decide_eq_false_iff_not.mp h01],
       by simp [of_decide_eq_true h10], by simp [of_decide_eq_true h11]⟩
  · -- `00, 01, 11` = `rImp`
    right; right; right; left
    exact hmem_iff (fun x y => x = true → y = true)
      ⟨by simp [of_decide_eq_true h00], by simp [of_decide_eq_true h01],
       by simp [decide_eq_false_iff_not.mp h10], by simp [of_decide_eq_true h11]⟩
  · -- `00, 01, 10` = `rNand`
    right; right; right; right; right; right
    exact hmem_iff (fun x y => x = false ∨ y = false)
      ⟨by simp [of_decide_eq_true h00], by simp [of_decide_eq_true h01],
       by simp [of_decide_eq_true h10], by simp [decide_eq_false_iff_not.mp h11]⟩
  · -- `00, 01, 10, 11` = `IsComplete`
    left
    have hcomp := hmem_iff (fun _ _ => True)
      ⟨by simp [of_decide_eq_true h00], by simp [of_decide_eq_true h01],
       by simp [of_decide_eq_true h10], by simp [of_decide_eq_true h11]⟩
    simpa [isComplete_iff] using hcomp

private theorem relSlice_ppp {r : ℕ} (c : Bool) (R : BoolRel (r + 1)) :
    PPPReducible (relSlice c R) R := by
  have heq : relSlice c R = projCol 0 (pinCol 0 c R) := by
    ext a
    simp only [mem_relSlice, mem_projCol, mem_pinCol]
    constructor
    · intro h
      refine ⟨Fin.cons c a, ⟨h, by simp⟩, ?_⟩
      funext j; simp
    · rintro ⟨b, ⟨hbR, hb0⟩, rfl⟩
      convert hbR
      funext k
      refine Fin.cases (by simp [hb0]) (fun j => by simp) k
  rw [heq]
  exact .proj 0 (.pin 0 c (.refl R))

private theorem relSlice_relSum_false {r : ℕ} (R₀ R₁ : BoolRel r) :
    relSlice false (relSum R₀ R₁) = R₀ := by
  ext a
  simp only [mem_relSlice, mem_relSum, Fin.cons_zero, Bool.false_eq_true, false_and, true_and,
    or_false]
  have : (Fin.cons false a ∘ Fin.succ) = a := by funext i; simp
  rw [this]

private theorem relSlice_relSum_true {r : ℕ} (R₀ R₁ : BoolRel r) :
    relSlice true (relSum R₀ R₁) = R₁ := by
  ext a
  simp only [mem_relSlice, mem_relSum, Fin.cons_zero, Bool.true_eq_false, false_and, true_and,
    false_or]
  have : (Fin.cons true a ∘ Fin.succ) = a := by funext i; simp
  rw [this]

/-- Width of a nonempty `OR-conj` or `NAND-conj` relation is `0` or at least `2`. -/
private theorem relWidth_eq_zero_or_two_le {r : ℕ} {R : BoolRel r} (hne : R.Nonempty)
    (h : IsORConj R ∨ IsNANDConj R) : relWidth R = 0 ∨ 2 ≤ relWidth R := by
  classical
  rcases h with hOR | hNAND
  · obtain ⟨φ, ⟨hnorm, hdef⟩, _⟩ := lemma_conj_norm_OR hne hOR
    rw [relWidth_eq_of_normalized_OR hne hnorm hdef]
    rcases φ.clauses.eq_empty_or_nonempty with hemp | hcl
    · left; simp [ORConjFormula.width_eq_sup, hemp]
    · right
      obtain ⟨S, hS⟩ := hcl
      exact (hnorm.2.1 S hS).trans (Finset.le_sup (f := Finset.card) hS)
  · obtain ⟨φ, ⟨hnorm, hdef⟩, _⟩ := lemma_conj_norm_NAND hne hNAND
    rw [relWidth_eq_of_normalized_NAND hne hnorm hdef]
    rcases φ.clauses.eq_empty_or_nonempty with hemp | hcl
    · left; simp [ORConjFormula.width_eq_sup, hemp]
    · right
      obtain ⟨S, hS⟩ := hcl
      exact (hnorm.2.1 S hS).trans (Finset.le_sup (f := Finset.card) hS)

/-- A nonempty width-`0` `OR-conj` relation is defined solely by pins (hence is also `NAND-conj`,
and is complete if it has no constant columns). -/
private theorem width_zero_OR_pins_only {r : ℕ} {R : BoolRel r} (hne : R.Nonempty)
    (hOR : IsORConj R) (hw0 : relWidth R = 0) :
    ∃ P₀ P₁ : Finset (Fin r),
      ∀ a : Fin r → Bool, a ∈ R ↔ (∀ i ∈ P₀, a i = false) ∧ (∀ i ∈ P₁, a i = true) := by
  classical
  obtain ⟨φ, ⟨hnorm, hdef⟩, _⟩ := lemma_conj_norm_OR hne hOR
  rw [relWidth_eq_of_normalized_OR hne hnorm hdef] at hw0
  have hcl : φ.clauses = ∅ := by
    by_contra hne_c
    obtain ⟨S, hS⟩ := Finset.nonempty_iff_ne_empty.mpr hne_c
    have hge2 := (hnorm.2.1 S hS).trans (Finset.le_sup (f := Finset.card) hS)
    change 2 ≤ φ.width at hge2
    omega
  refine ⟨φ.pins0, φ.pins1, fun a => ?_⟩
  rw [hdef a]; simp [ORConjFormula.evalOR_iff, hcl]

private theorem width_zero_OR_isNAND {r : ℕ} {R : BoolRel r} (hne : R.Nonempty)
    (hOR : IsORConj R) (hw0 : relWidth R = 0) : IsNANDConj R := by
  obtain ⟨P₀, P₁, hdef⟩ := width_zero_OR_pins_only hne hOR hw0
  exact ⟨⟨P₀, P₁, ∅⟩, fun a => by rw [hdef a]; simp [ORConjFormula.evalNAND_iff]⟩

private theorem width_zero_NAND_isOR {r : ℕ} {R : BoolRel r} (hne : R.Nonempty)
    (hNAND : IsNANDConj R) (hw0 : relWidth R = 0) : IsORConj R := by
  have hne' : (bwComp R).Nonempty := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨fun i => !a i, mem_bwComp.mpr (by simpa using ha)⟩
  have hOR' : IsORConj (bwComp R) := isORConj_bwComp_iff.mpr hNAND
  have hw0' : relWidth (bwComp R) = 0 := by rw [relWidth_bwComp (Or.inr hNAND), hw0]
  exact isNANDConj_bwComp_iff.mp (width_zero_OR_isNAND hne' hOR' hw0')

private theorem width_zero_OR_complete_of_nonconst {r : ℕ} {R : BoolRel r} (hne : R.Nonempty)
    (hOR : IsORConj R) (hw0 : relWidth R = 0) (hnc : ∀ i, ¬ IsConstCol R i) : IsComplete R := by
  obtain ⟨P₀, P₁, hdef⟩ := width_zero_OR_pins_only hne hOR hw0
  ext a
  simp only [Finset.mem_univ, iff_true, hdef]
  refine ⟨fun i hi => absurd ⟨false, fun b hb => ((hdef b).mp hb).1 i hi⟩ (hnc i),
          fun i hi => absurd ⟨true, fun b hb => ((hdef b).mp hb).2 i hi⟩ (hnc i)⟩

/-- Projecting a constant column of an `OR-conj` relation yields an `OR-conj` relation. -/
private theorem isORConj_projCol_of_const {r : ℕ} {R : BoolRel (r + 1)} (k : Fin (r + 1))
    (c : Bool) (hconst : ∀ a ∈ R, a k = c) (hOR : IsORConj R) : IsORConj (projCol k R) := by
  rw [prop_OR_monotone] at hOR ⊢
  intro a ha b hb_const hle
  obtain ⟨a', ha'R, rfl⟩ := mem_projCol.mp ha
  have ha'k : a' k = c := hconst a' ha'R
  let b' : Fin (r + 1) → Bool := Fin.insertNth k c b
  have hb'R : b' ∈ R := by
    refine hOR a' ha'R b' (fun i hi => ?_) (fun i => ?_)
    · by_cases hik : i = k
      · subst hik; simp [b', ha'k]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        obtain ⟨c₀, hc₀⟩ := hi
        have hcj : IsConstCol (projCol k R) j := ⟨c₀, fun x hx => by
          obtain ⟨y, hyR, rfl⟩ := mem_projCol.mp hx
          exact hc₀ y hyR⟩
        simpa [b'] using hb_const j hcj
    · by_cases hik : i = k
      · subst hik; simp [b', ha'k]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        simpa [b'] using hle j
  exact mem_projCol.mpr ⟨b', hb'R, by funext j; simp [b']⟩

/-- Re-instating a constant column preserves `OR-conj`. -/
private theorem isORConj_of_projCol_const {r : ℕ} {R : BoolRel (r + 1)} (k : Fin (r + 1))
    (c : Bool) (hconst : ∀ a ∈ R, a k = c) (hOR : IsORConj (projCol k R)) : IsORConj R := by
  rw [prop_OR_monotone] at hOR ⊢
  intro a ha b hb_const hle
  have hbk : b k = c := by
    have hk : IsConstCol R k := ⟨c, hconst⟩
    rw [hb_const k hk, hconst a ha]
  have ha' : (a ∘ k.succAbove) ∈ projCol k R := mem_projCol.mpr ⟨a, ha, rfl⟩
  have hb' : (b ∘ k.succAbove) ∈ projCol k R := by
    refine hOR (a ∘ k.succAbove) ha' (b ∘ k.succAbove) (fun j hj => ?_)
      (fun j => hle (k.succAbove j))
    obtain ⟨c₀, hc₀⟩ := hj
    have hck : IsConstCol R (k.succAbove j) := ⟨c₀, fun x hx =>
      hc₀ (x ∘ k.succAbove) (mem_projCol.mpr ⟨x, hx, rfl⟩)⟩
    exact hb_const (k.succAbove j) hck
  obtain ⟨b'', hb''R, hbeq⟩ := mem_projCol.mp hb'
  have hb''k : b'' k = c := hconst b'' hb''R
  convert hb''R
  funext i
  by_cases hik : i = k
  · rw [hik, hbk, hb''k]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
    exact (congrFun hbeq j).symm

/-- Re-instating a constant column preserves `NAND-conj`. -/
private theorem isNANDConj_of_projCol_const {r : ℕ} {R : BoolRel (r + 1)} (k : Fin (r + 1))
    (c : Bool) (hconst : ∀ a ∈ R, a k = c) (hNAND : IsNANDConj (projCol k R)) : IsNANDConj R := by
  rw [← isORConj_bwComp_iff] at hNAND ⊢
  have hconst' : ∀ a ∈ bwComp R, a k = !c := fun a ha => by
    have := hconst (fun i => !a i) (mem_bwComp.mp ha)
    cases h : a k <;> cases c <;> simp_all
  have hcomm : bwComp (projCol k R) = projCol k (bwComp R) := by
    ext a; simp only [mem_bwComp, mem_projCol]
    constructor
    · rintro ⟨b, hbR, hbeq⟩
      refine ⟨fun i => !b i, by simpa using hbR, ?_⟩
      funext j; have := congrFun hbeq j; simp only [Function.comp_apply] at this ⊢; rw [this]; simp
    · rintro ⟨b, hbR, rfl⟩
      exact ⟨fun i => !b i, hbR, by funext j; simp⟩
  exact isORConj_of_projCol_const k (!c) hconst' (hcomm ▸ hNAND)

/-! ### Lemma 10 (`lemma:OR-OR`) -/

/-- Strengthened **Lemma 10** returning `HasPPPEqCore` in the third branch. -/
theorem lemma_OR_OR_core : ∀ {r : ℕ} {R₀ R₁ : BoolRel r},
    IsORConj R₀ → IsORConj R₁ →
    IsORConj (relSum R₀ R₁) ∨ IsNANDConj (relSum R₀ R₁) ∨ HasPPPEqCore (relSum R₀ R₁) := by
  intro r
  induction r with
  | zero =>
    intro R₀ R₁ _ _
    left
    -- Every 1-ary Boolean relation is `OR-conj` (either `∅`, `{0}`, `{1}`, or `{0, 1}`).
    rw [prop_OR_monotone]
    intro a ha b hb_const hle
    by_cases h0 : b 0 = a 0
    · convert ha; funext i; fin_cases i; exact h0
    · -- `a 0 ≠ b 0` and `a 0 ≤ b 0`, so `a 0 = false` and `b 0 = true`, and col 0 is not constant!
      have ha0 : a 0 = false := by
        have hle0 := hle 0
        cases ha0' : a 0 <;> cases hb0' : b 0
        · rfl
        · rfl
        · rw [ha0', hb0'] at hle0; exact absurd hle0 (by decide)
        · exact absurd (hb0'.trans ha0'.symm) h0
      have hb0 : b 0 = true := by
        have hle0 := hle 0
        cases ha0' : a 0 <;> cases hb0' : b 0
        · exact absurd (hb0'.trans ha0'.symm) h0
        · rfl
        · rw [ha0', hb0'] at hle0; exact absurd hle0 (by decide)
        · rfl
      have hnc : ¬ IsConstCol (relSum R₀ R₁) 0 := fun hc => h0 (hb_const 0 hc)
      have hex1 : ∃ x ∈ relSum R₀ R₁, x 0 = true := by
        by_contra hall; push Not at hall
        exact hnc ⟨false, fun x hx => Bool.eq_false_iff.mpr (hall x hx)⟩
      obtain ⟨x, hx, hx0⟩ := hex1
      convert hx; funext i; fin_cases i; change b 0 = x 0; rw [hb0, hx0]
  | succ r ih =>
    intro R₀ R₁ hOR₀ hOR₁
    set R := relSum R₀ R₁
    -- Step 0: handle empty `R₀` or `R₁` (constant column `0`).
    rcases R₀.eq_empty_or_nonempty with rfl | hne₀
    · left
      have hconst0 : ∀ a ∈ R, a 0 = true := fun a ha => by
        cases ha0 : a 0
        · simp [R, mem_relSum, ha0] at ha
        · rfl
      have hproj0 : projCol 0 R = R₁ := by
        ext a; simp only [mem_projCol, R, mem_relSum]
        constructor
        · rintro ⟨b, hb, rfl⟩
          cases hb0 : b 0
          · simp [hb0] at hb
          · simpa [hb0] using hb
        · intro ha
          exact ⟨Fin.cons true a, by simpa using ha, by funext i; simp⟩
      exact isORConj_of_projCol_const 0 true hconst0 (hproj0 ▸ hOR₁)
    rcases R₁.eq_empty_or_nonempty with rfl | hne₁
    · left
      have hconst0 : ∀ a ∈ R, a 0 = false := fun a ha => by
        cases ha0 : a 0
        · rfl
        · simp [R, mem_relSum, ha0] at ha
      have hproj0 : projCol 0 R = R₀ := by
        ext a; simp only [mem_projCol, R, mem_relSum]
        constructor
        · rintro ⟨b, hb, rfl⟩
          cases hb0 : b 0
          · simpa [hb0] using hb
          · simp [hb0] at hb
        · intro ha
          exact ⟨Fin.cons false a, by simpa using ha, by funext i; simp⟩
      exact isORConj_of_projCol_const 0 false hconst0 (hproj0 ▸ hOR₀)
    -- Step 1: if some column `k.succ` of `R` is constant, project it away and apply IH.
    by_cases hconst_succ : ∃ k : Fin (r + 1), IsConstCol R k.succ
    · obtain ⟨k, c, hck⟩ := hconst_succ
      have hc₀ : ∀ a ∈ R₀, a k = c := fun a ha => by
        have hmem : Fin.cons false a ∈ R := by simp [R, mem_relSum, ha]
        simpa using hck (Fin.cons false a) hmem
      have hc₁ : ∀ a ∈ R₁, a k = c := fun a ha => by
        have hmem : Fin.cons true a ∈ R := by simp [R, mem_relSum, ha]
        simpa using hck (Fin.cons true a) hmem
      have hproj_eq : projCol k.succ R = relSum (projCol k R₀) (projCol k R₁) := by
        ext a
        simp only [mem_projCol, R]
        constructor
        · rintro ⟨b, hb, rfl⟩
          have h0 : (b ∘ k.succ.succAbove) 0 = b 0 := by simp
          have hs : ((b ∘ k.succ.succAbove) ∘ Fin.succ) = (b ∘ Fin.succ) ∘ k.succAbove := by
            funext j; simp [Function.comp_apply, Fin.succ_succAbove_succ]
          cases hb0 : b 0
          · rw [mem_relSum_of_false (h0.trans hb0), hs, mem_projCol]
            exact ⟨b ∘ Fin.succ, (mem_relSum_of_false hb0).mp hb, rfl⟩
          · rw [mem_relSum_of_true (h0.trans hb0), hs, mem_projCol]
            exact ⟨b ∘ Fin.succ, (mem_relSum_of_true hb0).mp hb, rfl⟩
        · cases ha0 : a 0
          · rw [mem_relSum_of_false ha0, mem_projCol]
            rintro ⟨b₀, hb₀, hbeq⟩
            refine ⟨Fin.cons false b₀, (mem_relSum_of_false (Fin.cons_zero _ _)).mpr
              (by simpa [Function.comp_def] using hb₀), ?_⟩
            funext j
            refine Fin.cases (by simp [ha0]) (fun l => ?_) j
            have := congrFun hbeq l
            simpa [Function.comp_apply, Fin.succ_succAbove_succ] using this
          · rw [mem_relSum_of_true ha0, mem_projCol]
            rintro ⟨b₁, hb₁, hbeq⟩
            refine ⟨Fin.cons true b₁, (mem_relSum_of_true (Fin.cons_zero _ _)).mpr
              (by simpa [Function.comp_def] using hb₁), ?_⟩
            funext j
            refine Fin.cases (by simp [ha0]) (fun l => ?_) j
            have := congrFun hbeq l
            simpa [Function.comp_apply, Fin.succ_succAbove_succ] using this
      rcases ih (isORConj_projCol_of_const k c hc₀ hOR₀)
          (isORConj_projCol_of_const k c hc₁ hOR₁) with hO | hN | hE
      · exact Or.inl (isORConj_of_projCol_const k.succ c hck (hproj_eq ▸ hO))
      · exact Or.inr (Or.inl (isNANDConj_of_projCol_const k.succ c hck (hproj_eq ▸ hN)))
      · exact Or.inr (Or.inr (hE.trans (hproj_eq ▸ PPPReducible.proj k.succ (.refl R))))
    -- Now `R` has NO constant columns at all!
    push Not at hconst_succ
    have hR_nonconst : ∀ i : Fin (r + 2), ¬ IsConstCol R i := by
      intro i
      refine Fin.cases ?_ hconst_succ i
      rintro ⟨c, hc⟩
      obtain ⟨a₀, ha₀⟩ := hne₀
      obtain ⟨a₁, ha₁⟩ := hne₁
      have h0 := hc (Fin.cons false a₀) (by simp [R, mem_relSum, ha₀])
      have h1 := hc (Fin.cons true a₁) (by simp [R, mem_relSum, ha₁])
      cases c <;> simp_all
    -- Case 1: `R₀ ⊆ R₁`.
    by_cases hsub : R₀ ⊆ R₁
    · obtain ⟨φ₀, ⟨hnorm₀, hdef₀⟩, _⟩ := lemma_conj_norm_OR hne₀ hOR₀
      obtain ⟨φ₁, ⟨hnorm₁, hdef₁⟩, _⟩ := lemma_conj_norm_OR hne₁ hOR₁
      have hR₁_nc : ∀ k : Fin (r + 1), ¬ IsConstCol R₁ k := fun k ⟨c, hck⟩ => by
        apply hR_nonconst k.succ
        refine ⟨c, fun a ha => ?_⟩
        cases ha0 : a 0
        · exact hck (a ∘ Fin.succ) (hsub ((mem_relSum_of_false ha0).mp ha))
        · exact hck (a ∘ Fin.succ) ((mem_relSum_of_true ha0).mp ha)
      have hφ₁_p0 : φ₁.pins0 = ∅ := by
        by_contra hne
        obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        exact hR₁_nc k ⟨false, fun a ha => ((hdef₁ a).mp ha).1 k hk⟩
      have hφ₁_p1 : φ₁.pins1 = ∅ := by
        by_contra hne
        obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        exact hR₁_nc k ⟨true, fun a ha => ((hdef₁ a).mp ha).2.1 k hk⟩
      by_cases hp0 : φ₀.pins0.Nonempty
      · -- Case 1.2 (zero-pin in `R₀`): `proj2 0 k.succ R = rPmi` → `rImp ≤_ppp R`.
        obtain ⟨k, hk⟩ := hp0
        right; right
        have hS_eq : proj2 0 k.succ R = rPmi := by
          ext a
          simp only [mem_proj2, mem_rPmi]
          cases ha0 : a 0 <;> cases ha1 : a 1
          · simp only [Bool.false_eq_true, false_implies, iff_true]
            obtain ⟨b₀, hb₀⟩ := hne₀
            exact ⟨Fin.cons false b₀, by simp [R, mem_relSum, hb₀], by simp,
              by simpa using ((hdef₀ b₀).mp hb₀).1 k hk⟩
          · simp only [forall_true_left, Bool.false_eq_true, iff_false, not_exists, not_and]
            intro b hbR hb0 hb1
            have hbR' : b ∘ Fin.succ ∈ R₀ := (mem_relSum_of_false hb0).mp hbR
            have := ((hdef₀ _).mp hbR').1 k hk
            exact Bool.false_ne_true (this.symm.trans hb1)
          · simp only [Bool.false_eq_true, implies_true, iff_true]
            have hex : ∃ b₁ ∈ R₁, b₁ k = false := by
              by_contra hall; push Not at hall
              exact hR₁_nc k ⟨true, fun b hb => Bool.eq_true_of_not_eq_false (hall b hb)⟩
            obtain ⟨b₁, hb₁, hbk⟩ := hex
            exact ⟨Fin.cons true b₁, by simp [R, mem_relSum, hb₁], by simp, by simp [hbk]⟩
          · simp only [implies_true, iff_true]
            have hex : ∃ b₁ ∈ R₁, b₁ k = true := by
              by_contra hall; push Not at hall
              exact hR₁_nc k ⟨false, fun b hb => Bool.eq_false_iff.mpr (hall b hb)⟩
            obtain ⟨b₁, hb₁, hbk⟩ := hex
            exact ⟨Fin.cons true b₁, by simp [R, mem_relSum, hb₁], by simp, by simp [hbk]⟩
        have hppp : PPPReducible rPmi R := hS_eq ▸ proj2_ppp (Fin.succ_ne_zero k).symm R
        exact Or.inr (Or.inr (Or.inl (rImp_ppp_rPmi.trans hppp)))
      · -- Case 1.1 & Case 1.2 (no zero-pins in `R₀`): `R ∈ OR-conj` explicitly!
        rw [Finset.not_nonempty_iff_eq_empty] at hp0
        left
        let cl : Finset (Finset (Fin (r + 2))) :=
          (φ₁.clauses.image (Finset.image Fin.succ)) ∪
          (φ₀.clauses.image fun S => insert 0 (S.image Fin.succ)) ∪
          (φ₀.pins1.image fun i => {0, i.succ})
        refine ⟨⟨∅, ∅, cl⟩, fun a => ?_⟩
        simp only [ORConjFormula.evalOR_iff, Finset.notMem_empty, false_implies, implies_true,
          true_and, cl, Finset.mem_union, Finset.mem_image, R]
        cases ha0 : a 0
        · rw [mem_relSum_of_false ha0, hdef₀]
          simp only [ORConjFormula.evalOR_iff, hp0, Finset.notMem_empty, false_implies,
            implies_true, true_and]
          constructor
          · rintro ⟨ha1, haC⟩ C hC
            rcases hC with (⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩) | ⟨i, hi, rfl⟩
            · have haR₁ : (a ∘ Fin.succ) ∈ R₁ := hsub ((hdef₀ _).mpr ⟨by simp [hp0], ha1, haC⟩)
              obtain ⟨j, hjS, haj⟩ := ((hdef₁ _).mp haR₁).2.2 S hS
              exact ⟨j.succ, Finset.mem_image.mpr ⟨j, hjS, rfl⟩, haj⟩
            · obtain ⟨j, hjS, haj⟩ := haC S hS
              exact ⟨j.succ, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hjS, rfl⟩), haj⟩
            · exact ⟨i.succ, by simp, ha1 i hi⟩
          · intro hall
            refine ⟨fun i hi => ?_, fun S hS => ?_⟩
            · obtain ⟨j, hj, haj⟩ := hall {0, i.succ} (Or.inr ⟨i, hi, rfl⟩)
              rcases Finset.mem_insert.mp hj with rfl | hj'
              · simp [ha0] at haj
              · rw [Finset.mem_singleton.mp hj'] at haj; exact haj
            · obtain ⟨j, hj, haj⟩ :=
                hall (insert 0 (S.image Fin.succ)) (Or.inl (Or.inr ⟨S, hS, rfl⟩))
              rcases Finset.mem_insert.mp hj with rfl | hj'
              · simp [ha0] at haj
              · obtain ⟨l, hlS, rfl⟩ := Finset.mem_image.mp hj'
                exact ⟨l, hlS, haj⟩
        · rw [mem_relSum_of_true ha0, hdef₁]
          simp only [ORConjFormula.evalOR_iff, hφ₁_p0, hφ₁_p1, Finset.notMem_empty, false_implies,
            implies_true, true_and]
          constructor
          · intro haC C hC
            rcases hC with (⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩) | ⟨i, hi, rfl⟩
            · obtain ⟨j, hjS, haj⟩ := haC S hS
              exact ⟨j.succ, Finset.mem_image.mpr ⟨j, hjS, rfl⟩, haj⟩
            · exact ⟨0, Finset.mem_insert_self _ _, ha0⟩
            · exact ⟨0, by simp, ha0⟩
          · intro hall S hS
            obtain ⟨j, hj, haj⟩ := hall (S.image Fin.succ) (Or.inl (Or.inl ⟨S, hS, rfl⟩))
            obtain ⟨l, hlS, rfl⟩ := Finset.mem_image.mp hj
            exact ⟨l, hlS, haj⟩
    -- Case 2: `¬ R₀ ⊆ R₁`.
    · by_cases hw : 0 < relWidth R₀ ∨ 0 < relWidth R₁
      · -- Case 2.1: one of `R₀, R₁` has positive width (hence width `≥ 2` and `rOr ≤_ppp R`).
        right; right
        have hOr_R : PPPReducible rOr R := by
          rcases hw with hw₀ | hw₁
          · have hge2 : 2 ≤ relWidth R₀ :=
              (relWidth_eq_zero_or_two_le hne₀ (Or.inl hOR₀)).resolve_left (by omega)
            have h1 : PPPReducible rOr R₀ := rOrK_two ▸ lemma_ORconj_OR hOR₀ le_rfl hge2
            exact h1.trans (relSlice_relSum_false R₀ R₁ ▸ relSlice_ppp false R)
          · have hge2 : 2 ≤ relWidth R₁ :=
              (relWidth_eq_zero_or_two_le hne₁ (Or.inl hOR₁)).resolve_left (by omega)
            have h1 : PPPReducible rOr R₁ := rOrK_two ▸ lemma_ORconj_OR hOR₁ le_rfl hge2
            exact h1.trans (relSlice_relSum_true R₀ R₁ ▸ relSlice_ppp true R)
        by_cases hR₁_const : ∃ k : Fin (r + 1), IsConstCol R₁ k
        · -- Case 2.1.1: `R₁` has a constant column `k`.
          obtain ⟨k, c, hck⟩ := hR₁_const
          set S := proj2 0 k.succ R
          have hS_ppp : PPPReducible S R := proj2_ppp (Fin.succ_ne_zero k).symm R
          have hS_nc0 : ¬ IsConstCol S 0 := fun ⟨d, hd⟩ =>
            hR_nonconst 0 ⟨d, fun b hb => hd (fun t => if t = 0 then b 0 else b k.succ)
              (mem_proj2.mpr ⟨b, hb, rfl, rfl⟩)⟩
          have hS_nc1 : ¬ IsConstCol S 1 := fun ⟨d, hd⟩ =>
            hR_nonconst k.succ ⟨d, fun b hb => hd (fun t => if t = 0 then b 0 else b k.succ)
              (mem_proj2.mpr ⟨b, hb, rfl, rfl⟩)⟩
          have hS_miss : (fun t : Fin 2 => if t = 0 then true else !c) ∉ S := by
            rw [mem_proj2]; rintro ⟨b, hbR, hb0, hbk⟩
            have h1 := hck (b ∘ Fin.succ) ((mem_relSum_of_true (by simpa using hb0)).mp hbR)
            simp only [Function.comp_apply] at h1
            cases c <;> simp_all
          rcases classify_nonconst_binary S hS_nc0 hS_nc1 with
            hC | hEq | hNeq | hImp | hPmi | hOr | hNand
          · exact absurd (hC.symm ▸ Finset.mem_univ _) hS_miss
          · exact Or.inl (hEq ▸ hS_ppp)
          · exact Or.inr (Or.inl (hNeq ▸ hS_ppp))
          · exact Or.inr (Or.inr (Or.inl (hImp ▸ hS_ppp)))
          · exact Or.inr (Or.inr (Or.inl (rImp_ppp_rPmi.trans (hPmi ▸ hS_ppp))))
          · exfalso; apply hS_miss; rw [hOr]; simp [mem_rOr]
          · exact Or.inr (Or.inr (Or.inr ⟨hOr_R, hNand ▸ hS_ppp⟩))
        · -- Case 2.1.2: `R₁` has no constant columns → `R₁` is monotone!
          push Not at hR₁_const
          have hmono : IsMonotone R₁ := fun a ha b hle =>
            (prop_OR_monotone R₁).mp hOR₁ a ha b (fun i hi => absurd hi (hR₁_const i)) hle
          obtain ⟨a, ha₀, ha₁⟩ := Finset.not_subset.mp hsub
          obtain ⟨b₀, hb₀⟩ := hne₁
          let b : Fin (r + 1) → Bool := fun i => a i || b₀ i
          have hb₁ : b ∈ R₁ := hmono b₀ hb₀ b fun i => by
            cases h1 : a i <;> cases h2 : b₀ i <;> simp [b, h1, h2]
          let F : Finset (Fin (r + 1)) := Finset.univ.filter fun i => a i = false ∧ b i = true
          have hF_ne : F.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have hab : a = b := by
              funext i
              have hi : i ∉ F := hemp ▸ Finset.notMem_empty i
              simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hi
              cases hai : a i <;> cases hbi : b₀ i <;> simp [b, hai, hbi] at hi ⊢
            exact ha₁ (hab ▸ hb₁)
          let eF : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
          let f : Fin (F.card + 1) ↪ Fin (r + 2) :=
            ⟨Fin.cases 0 (fun j => (eF j).1.succ), fun x y hxy => by
              cases x using Fin.cases with
              | zero =>
                cases y using Fin.cases with
                | zero => rfl
                | succ j =>
                  dsimp only [Fin.cases_zero, Fin.cases_succ] at hxy
                  exact absurd hxy.symm (Fin.succ_ne_zero _)
              | succ i =>
                cases y using Fin.cases with
                | zero =>
                  dsimp only [Fin.cases_zero, Fin.cases_succ] at hxy
                  exact absurd hxy (Fin.succ_ne_zero _)
                | succ j =>
                  dsimp only [Fin.cases_succ] at hxy
                  exact congrArg Fin.succ (eF.injective (Subtype.ext (Fin.succ_injective _ hxy)))⟩
          let P : Finset (Fin (r + 2) × Bool) :=
            (Finset.univ.filter fun i : Fin (r + 1) => i ∉ F).image fun i => (i.succ, a i)
          let R' : BoolRel (F.card + 1) := Finset.univ.filter fun t =>
            ∃ x ∈ R, (∀ l, x (f l) = t l) ∧ ∀ jc ∈ P, x jc.1 = jc.2
          have hR'_ppp : PPPReducible R' R :=
            ppPReducible_of_normalForm ⟨f, P, fun t => by simp [R']⟩
          have hR'_0 : IsZeroValid R' := by
            simp only [isZeroValid_iff, R', Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨Fin.cons false a, by simp [R, mem_relSum, ha₀], fun l => ?_, fun jc hjc => ?_⟩
            · cases l using Fin.cases with
              | zero => rfl
              | succ j => exact (Finset.mem_filter.mp (eF j).2).2.1
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hjc; simp
          have hR'_1 : IsOneValid R' := by
            simp only [isOneValid_iff, R', Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨Fin.cons true b, by simp [R, mem_relSum, hb₁], fun l => ?_, fun jc hjc => ?_⟩
            · cases l using Fin.cases with
              | zero => rfl
              | succ j => exact (Finset.mem_filter.mp (eF j).2).2.2
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hjc
              have hi' : i ∉ F := (Finset.mem_filter.mp hi).2
              simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hi'
              simp only [Fin.cons_succ]
              cases hai : a i <;> cases hbi : b₀ i <;> simp [b, hai, hbi] at hi' ⊢
          have hR'_nc : ¬ IsComplete R' := by
            intro hC
            have hmem : (fun l : Fin (F.card + 1) => decide (l = 0)) ∈ R' :=
              hC.symm ▸ Finset.mem_univ _
            simp only [R', Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            obtain ⟨x, hxR, hxf, hxP⟩ := hmem
            have hx0 : x 0 = true := hxf 0
            have hxR₁ : x ∘ Fin.succ ∈ R₁ := (mem_relSum_of_true hx0).mp hxR
            apply ha₁
            convert hxR₁
            funext i
            by_cases hiF : i ∈ F
            · let j := eF.symm ⟨i, hiF⟩
              have hj : (eF j).1 = i := congrArg Subtype.val (eF.apply_symm_apply ⟨i, hiF⟩)
              have hval := hxf j.succ
              change x (eF j).1.succ = decide (j.succ = 0) at hval
              rw [hj] at hval
              simp only [Fin.succ_ne_zero, decide_false] at hval
              have hai := (Finset.mem_filter.mp hiF).2.1
              exact hai.trans hval.symm
            · have hp := hxP (i.succ, a i) (Finset.mem_image.mpr
                ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiF⟩, rfl⟩)
              exact hp.symm
          have hge2 : 2 ≤ F.card + 1 := by have := Finset.card_pos.mpr hF_ne; omega
          rcases lemma_valid_ppp_eq_or_imp hge2 hR'_0 hR'_1 hR'_nc with hEq | hImp
          · exact Or.inl (hEq.trans hR'_ppp)
          · exact Or.inr (Or.inr (Or.inl (hImp.trans hR'_ppp)))
      · -- Case 2.2: `relWidth R₀ = 0 ∧ relWidth R₁ = 0`.
        push Not at hw
        have hw₀ : relWidth R₀ = 0 := Nat.eq_zero_of_le_zero hw.1
        have hw₁ : relWidth R₁ = 0 := Nat.eq_zero_of_le_zero hw.2
        have hS_class : ∀ i : Fin (r + 1),
            IsComplete (proj2 0 i.succ R) ∨ proj2 0 i.succ R = rEq ∨ proj2 0 i.succ R = rNeq ∨
            proj2 0 i.succ R = rImp ∨ proj2 0 i.succ R = rPmi ∨
            proj2 0 i.succ R = rOr ∨ proj2 0 i.succ R = rNand := fun i => by
          refine classify_nonconst_binary (proj2 0 i.succ R) ?_ ?_
          · intro ⟨d, hd⟩; exact hR_nonconst 0 ⟨d, fun b hb =>
              hd (fun t => if t = 0 then b 0 else b i.succ) (mem_proj2.mpr ⟨b, hb, rfl, rfl⟩)⟩
          · intro ⟨d, hd⟩; exact hR_nonconst i.succ ⟨d, fun b hb =>
              hd (fun t => if t = 0 then b 0 else b i.succ) (mem_proj2.mpr ⟨b, hb, rfl, rfl⟩)⟩
        by_cases hcore : ∃ i : Fin (r + 1),
            proj2 0 i.succ R = rEq ∨ proj2 0 i.succ R = rNeq ∨
            proj2 0 i.succ R = rImp ∨ proj2 0 i.succ R = rPmi
        · obtain ⟨i, hi⟩ := hcore
          have hppp := proj2_ppp (Fin.succ_ne_zero i).symm R
          right; right
          rcases hi with hEq | hNeq | hImp | hPmi
          · exact Or.inl (hEq ▸ hppp)
          · exact Or.inr (Or.inl (hNeq ▸ hppp))
          · exact Or.inr (Or.inr (Or.inl (hImp ▸ hppp)))
          · exact Or.inr (Or.inr (Or.inl (rImp_ppp_rPmi.trans (hPmi ▸ hppp))))
        by_cases hboth : (∃ i₁ : Fin (r + 1), proj2 0 i₁.succ R = rOr) ∧
            (∃ i₂ : Fin (r + 1), proj2 0 i₂.succ R = rNand)
        · obtain ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ := hboth
          right; right
          exact Or.inr (Or.inr (Or.inr ⟨hi₁ ▸ proj2_ppp (Fin.succ_ne_zero i₁).symm R,
            hi₂ ▸ proj2_ppp (Fin.succ_ne_zero i₂).symm R⟩))
        push Not at hcore
        by_cases hnoNand : ∀ i : Fin (r + 1), proj2 0 i.succ R ≠ rNand
        · -- Case 2.2.1: all `S_i` are complete/`rOr` → `R₁` complete, contradicting `¬ R₀ ⊆ R₁`.
          exfalso
          have hR₁_nc : ∀ i : Fin (r + 1), ¬ IsConstCol R₁ i := fun i ⟨c, hc⟩ => by
            have hSi : IsComplete (proj2 0 i.succ R) ∨ proj2 0 i.succ R = rOr := by
              rcases hS_class i with hC | hEq | hNeq | hImp | hPmi | hOr | hNand
              · exact Or.inl hC
              · exact absurd hEq (hcore i).1
              · exact absurd hNeq (hcore i).2.1
              · exact absurd hImp (hcore i).2.2.1
              · exact absurd hPmi (hcore i).2.2.2
              · exact Or.inr hOr
              · exact absurd hNand (hnoNand i)
            have hmem : (fun t : Fin 2 => if t = 0 then true else !c) ∈ proj2 0 i.succ R := by
              rcases hSi with hC | hOr
              · exact hC.symm ▸ Finset.mem_univ _
              · rw [hOr]; simp [mem_rOr]
            obtain ⟨b, hbR, hb0, hbi⟩ := mem_proj2.mp hmem
            have h1 := hc (b ∘ Fin.succ) ((mem_relSum_of_true (by simpa using hb0)).mp hbR)
            simp only [Function.comp_apply] at h1
            cases c <;> simp_all
          have hR₁_comp := width_zero_OR_complete_of_nonconst hne₁ hOR₁ hw₁ hR₁_nc
          exact hsub (fun x _ => hR₁_comp.symm ▸ Finset.mem_univ x)
        · -- Case 2.2.2: every `S_i` is `complete` or `rNand` → `R ∈ NAND-conj`!
          push Not at hnoNand
          have hnoOr : ∀ i : Fin (r + 1), proj2 0 i.succ R ≠ rOr := fun i hi =>
            hboth ⟨⟨i, hi⟩, hnoNand⟩
          have hS_or : ∀ i : Fin (r + 1),
              IsComplete (proj2 0 i.succ R) ∨ proj2 0 i.succ R = rNand := fun i => by
            rcases hS_class i with hC | hEq | hNeq | hImp | hPmi | hOr | hNand
            · exact Or.inl hC
            · exact absurd hEq (hcore i).1
            · exact absurd hNeq (hcore i).2.1
            · exact absurd hImp (hcore i).2.2.1
            · exact absurd hPmi (hcore i).2.2.2
            · exact absurd hOr (hnoOr i)
            · exact Or.inr hNand
          have hR₀_nc : ∀ i : Fin (r + 1), ¬ IsConstCol R₀ i := fun i ⟨c, hc⟩ => by
            have hmem : (fun t : Fin 2 => if t = 0 then false else !c) ∈ proj2 0 i.succ R := by
              rcases hS_or i with hC | hNand
              · exact hC.symm ▸ Finset.mem_univ _
              · rw [hNand]; simp [mem_rNand]
            obtain ⟨b, hbR, hb0, hbi⟩ := mem_proj2.mp hmem
            have h1 := hc (b ∘ Fin.succ) ((mem_relSum_of_false (by simpa using hb0)).mp hbR)
            simp only [Function.comp_apply] at h1
            cases c <;> simp_all
          have hR₀_comp := width_zero_OR_complete_of_nonconst hne₀ hOR₀ hw₀ hR₀_nc
          obtain ⟨P₀₁, P₁₁, hdef₁⟩ := width_zero_OR_pins_only hne₁ hOR₁ hw₁
          have hP₁₁_empty : P₁₁ = ∅ := by
            by_contra hne
            obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
            have hmem : (fun t : Fin 2 => decide (t = 0)) ∈ proj2 0 i.succ R := by
              rcases hS_or i with hC | hNand
              · exact hC.symm ▸ Finset.mem_univ _
              · rw [hNand]; simp [mem_rNand]
            obtain ⟨b, hbR, hb0, hbi⟩ := mem_proj2.mp hmem
            have hbR' : b ∘ Fin.succ ∈ R₁ := (mem_relSum_of_true (by simpa using hb0)).mp hbR
            have := ((hdef₁ _).mp hbR').2 i hi
            simp at hbi; exact Bool.false_ne_true (hbi.symm.trans this)
          right; left
          refine ⟨⟨∅, ∅, P₀₁.image fun i => {0, i.succ}⟩, fun a => ?_⟩
          simp only [ORConjFormula.evalNAND_iff, Finset.notMem_empty, false_implies, implies_true,
            true_and, Finset.mem_image, R]
          cases ha0 : a 0
          · rw [mem_relSum_of_false ha0, hR₀_comp]
            simp only [Finset.mem_univ, true_iff]
            rintro _ ⟨i, _, rfl⟩
            exact ⟨0, by simp, ha0⟩
          · rw [mem_relSum_of_true ha0, hdef₁]
            simp only [hP₁₁_empty, Finset.notMem_empty, false_implies, implies_true, and_true]
            constructor
            · rintro h0 _ ⟨i, hi, rfl⟩
              exact ⟨i.succ, by simp, h0 i hi⟩
            · intro hall i hi
              obtain ⟨j, hj, haj⟩ := hall {0, i.succ} ⟨i, hi, rfl⟩
              rcases Finset.mem_insert.mp hj with rfl | hj'
              · simp [ha0] at haj
              · rw [Finset.mem_singleton.mp hj'] at haj; exact haj

/-- **Lemma 10** (`lemma:OR-OR`, `dyer.tex:776-883`): if `R₀, R₁ ∈ OR-conj`, then `R₀ + R₁` is in
`OR-conj`, in `NAND-conj`, or `3`-simulates equality. -/
theorem lemma_OR_OR {r : ℕ} {R₀ R₁ : BoolRel r} (h₀ : IsORConj R₀) (h₁ : IsORConj R₁) :
    IsORConj (relSum R₀ R₁) ∨ IsNANDConj (relSum R₀ R₁) ∨ RelDSimulatesEq 3 (relSum R₀ R₁) := by
  rcases lemma_OR_OR_core h₀ h₁ with hO | hN | hE
  · exact Or.inl hO
  · exact Or.inr (Or.inl hN)
  · exact Or.inr (Or.inr (hE.toRelDSimulatesEq le_rfl))

/-- Dual of Lemma 10 for `R₀, R₁ ∈ NAND-conj`. -/
theorem lemma_NAND_NAND_core {r : ℕ} {R₀ R₁ : BoolRel r}
    (h₀ : IsNANDConj R₀) (h₁ : IsNANDConj R₁) :
    IsORConj (relSum R₀ R₁) ∨ IsNANDConj (relSum R₀ R₁) ∨ HasPPPEqCore (relSum R₀ R₁) := by
  have hbw : bwComp (relSum R₀ R₁) = relSum (bwComp R₁) (bwComp R₀) := by
    ext a
    simp only [mem_bwComp, mem_relSum]
    cases ha0 : a 0 <;> simp [Function.comp_def]
  rcases lemma_OR_OR_core (isORConj_bwComp_iff.mpr h₁) (isORConj_bwComp_iff.mpr h₀) with
    hO | hN | hE
  · rw [← hbw] at hO
    exact Or.inr (Or.inl (isORConj_bwComp_iff.mp hO))
  · rw [← hbw] at hN
    exact Or.inl (isNANDConj_bwComp_iff.mp hN)
  · rw [← hbw] at hE
    exact Or.inr (Or.inr (bwComp_bwComp (relSum R₀ R₁) ▸ hE.bwComp))

/-! ### Theorem 11 (`thrm:trichotomy`) -/

/-- Strengthened **Theorem 11**: every Boolean relation `R` is in `OR-conj`, in `NAND-conj`, or
has a ppp equality core (`HasPPPEqCore R`, hence an explicit `BinaryEqGadget` and
`RelDSimulatesEq d R` for all `d ≥ 3`). -/
theorem thrm_trichotomy_core : ∀ {r : ℕ} (R : BoolRel r),
    IsORConj R ∨ IsNANDConj R ∨ HasPPPEqCore R := by
  intro r
  induction r with
  | zero =>
    intro R
    left
    rcases R.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⟨∅, ∅, {∅}⟩, fun a => by simp [ORConjFormula.evalOR_iff]⟩
    · refine ⟨⟨∅, ∅, ∅⟩, fun a => ?_⟩
      simp only [ORConjFormula.evalOR_iff, Finset.notMem_empty, false_implies, implies_true,
        and_self, iff_true]
      obtain ⟨b, hb⟩ := hne
      convert hb
  | succ r ih =>
    intro R
    set R₀ := relSlice false R
    set R₁ := relSlice true R
    have hsum : relSum R₀ R₁ = R := relSum_relSlice R
    have hppp₀ : PPPReducible R₀ R := relSlice_ppp false R
    have hppp₁ : PPPReducible R₁ R := relSlice_ppp true R
    rcases ih R₀ with hO₀ | hN₀ | hE₀
    · rcases ih R₁ with hO₁ | hN₁ | hE₁
      · rw [← hsum]; exact lemma_OR_OR_core hO₀ hO₁
      · -- `R₀ ∈ OR-conj`, `R₁ ∈ NAND-conj`.
        rcases R₀.eq_empty_or_nonempty with h0e | h0ne
        · have h0N : IsNANDConj R₀ :=
            h0e ▸ ⟨⟨∅, ∅, {∅}⟩, fun a => by simp [ORConjFormula.evalNAND_iff]⟩
          rw [← hsum]; exact lemma_NAND_NAND_core h0N hN₁
        rcases R₁.eq_empty_or_nonempty with h1e | h1ne
        · have h1O : IsORConj R₁ :=
            h1e ▸ ⟨⟨∅, ∅, {∅}⟩, fun a => by simp [ORConjFormula.evalOR_iff]⟩
          rw [← hsum]; exact lemma_OR_OR_core hO₀ h1O
        rcases relWidth_eq_zero_or_two_le h0ne (Or.inl hO₀) with hw0 | hw0
        · rw [← hsum]; exact lemma_NAND_NAND_core (width_zero_OR_isNAND h0ne hO₀ hw0) hN₁
        rcases relWidth_eq_zero_or_two_le h1ne (Or.inr hN₁) with hw1 | hw1
        · rw [← hsum]; exact lemma_OR_OR_core hO₀ (width_zero_NAND_isOR h1ne hN₁ hw1)
        · -- Both have width `≥ 2` → `rOr ≤_ppp R₀ ≤_ppp R` and `rNand ≤_ppp R₁ ≤_ppp R`!
          right; right
          have hOrR : PPPReducible rOr R :=
            (rOrK_two ▸ lemma_ORconj_OR hO₀ le_rfl hw0).trans hppp₀
          have hNandR : PPPReducible rNand R :=
            (rNandK_two ▸ lemma_NANDconj_NAND hN₁ le_rfl hw1).trans hppp₁
          exact Or.inr (Or.inr (Or.inr ⟨hOrR, hNandR⟩))
      · exact Or.inr (Or.inr (hE₁.trans hppp₁))
    · rcases ih R₁ with hO₁ | hN₁ | hE₁
      · -- `R₀ ∈ NAND-conj`, `R₁ ∈ OR-conj` (symmetric).
        rcases R₀.eq_empty_or_nonempty with h0e | h0ne
        · have h0O : IsORConj R₀ :=
            h0e ▸ ⟨⟨∅, ∅, {∅}⟩, fun a => by simp [ORConjFormula.evalOR_iff]⟩
          rw [← hsum]; exact lemma_OR_OR_core h0O hO₁
        rcases R₁.eq_empty_or_nonempty with h1e | h1ne
        · have h1N : IsNANDConj R₁ :=
            h1e ▸ ⟨⟨∅, ∅, {∅}⟩, fun a => by simp [ORConjFormula.evalNAND_iff]⟩
          rw [← hsum]; exact lemma_NAND_NAND_core hN₀ h1N
        rcases relWidth_eq_zero_or_two_le h0ne (Or.inr hN₀) with hw0 | hw0
        · rw [← hsum]; exact lemma_OR_OR_core (width_zero_NAND_isOR h0ne hN₀ hw0) hO₁
        rcases relWidth_eq_zero_or_two_le h1ne (Or.inl hO₁) with hw1 | hw1
        · rw [← hsum]; exact lemma_NAND_NAND_core hN₀ (width_zero_OR_isNAND h1ne hO₁ hw1)
        · right; right
          have hNandR : PPPReducible rNand R :=
            (rNandK_two ▸ lemma_NANDconj_NAND hN₀ le_rfl hw0).trans hppp₀
          have hOrR : PPPReducible rOr R :=
            (rOrK_two ▸ lemma_ORconj_OR hO₁ le_rfl hw1).trans hppp₁
          exact Or.inr (Or.inr (Or.inr ⟨hOrR, hNandR⟩))
      · rw [← hsum]; exact lemma_NAND_NAND_core hN₀ hN₁
      · exact Or.inr (Or.inr (hE₁.trans hppp₁))
    · exact Or.inr (Or.inr (hE₀.trans hppp₀))

/-- **Theorem 11** (`thrm:trichotomy`, `dyer.tex:893-897`): every Boolean relation is in `OR-conj`,
in `NAND-conj`, or `3`-simulates equality. -/
theorem thrm_trichotomy {r : ℕ} (R : BoolRel r) :
    IsORConj R ∨ IsNANDConj R ∨ RelDSimulatesEq 3 R := by
  rcases thrm_trichotomy_core R with hO | hN | hE
  · exact Or.inl hO
  · exact Or.inr (Or.inl hN)
  · exact Or.inr (Or.inr (hE.toRelDSimulatesEq le_rfl))

end Papers.arxiv_1001_4987
