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

public import CslibFrontier.Computability.Complexity.Problems.CSP.Declared
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Logics.Propositional.CSP.Affine
public import CslibFrontier.Logics.Propositional.CSP.Boolean
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Core definitions for bounded-degree Boolean #CSP

This module defines Boolean relations, ppp-definability (`PPPReducible`), the relation classes
`IsAffine`, `IsIMConj`, `IsORConj`, `IsNANDConj`, normalized `OR`/`NAND` conjunctions
(`ORConjFormula`, `IsNormalized`), monotonicity/pseudo-monotonicity, bounded-degree Boolean `#CSP`
(`numCSP`, `numCSPd`), equality simulation (`SimulatesEqK`, `DSimulatesEq`), and the counting
problems `#BIS` (`numBIS`), `#w-HIS_d` (`numWHISd`), and `#IS_d` (`numISd`).

## Main definitions

* `Papers.arxiv_1001_4987.BoolRel`: finite Boolean relation of arity `r`.
* `Papers.arxiv_1001_4987.PPPReducible`: ppp-definability (column permutation, pinning,
  projection).
* `Papers.arxiv_1001_4987.IsAffine`, `IsIMConj`, `IsORConj`, `IsNANDConj`: the four relation
  classes appearing in the classification.
* `Papers.arxiv_1001_4987.ORConjFormula`, `ORConjFormula.IsNormalized`: explicit `OR`/`NAND`
  conjunctive formulas and normalization conditions.
* `Papers.arxiv_1001_4987.WithPins`, `numCSP`, `numCSPd`: unbounded and bounded-degree Boolean
  counting CSP with optional constant pins.
* `Papers.arxiv_1001_4987.DSimulatesEq`: `d`-simulation of equality.
* `Papers.arxiv_1001_4987.BipartiteGraph`, `numBIS`: counting independent sets in bipartite
  graphs (`#BIS`).
* `Papers.arxiv_1001_4987.HypergraphInstance`, `numWHISd`: counting independent sets in
  bounded-width, bounded-degree hypergraphs (`#w-HIS_d`).
* `Papers.arxiv_1001_4987.numIS`, `numISd`: counting independent sets in general and
  bounded-degree graphs.
-/

public section

namespace Papers.arxiv_1001_4987

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Boolean relations and basic operations -/

/-- A Boolean relation of arity `r` represented as a finite set of Boolean `r`-tuples. -/
abbrev BoolRel (r : ℕ) : Type := Finset (Fin r → Bool)

/-- Bit-wise complement of a Boolean relation: `a ∈ bwComp R ↔ (fun i => !a i) ∈ R`. -/
@[expose] def bwComp {r : ℕ} (R : BoolRel r) : BoolRel r :=
  R.image (fun a i => !(a i))

theorem mem_bwComp {r : ℕ} {R : BoolRel r} {a : Fin r → Bool} :
    a ∈ bwComp R ↔ (fun i => !(a i)) ∈ R := by
  simp only [bwComp, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    convert hb using 1
    funext i; simp
  · intro ha
    refine ⟨fun i => !(a i), ha, ?_⟩
    funext i; simp

theorem bwComp_bwComp {r : ℕ} (R : BoolRel r) : bwComp (bwComp R) = R := by
  ext a; simp [mem_bwComp]

/-- Sum `R₀ + R₁ = {0 a | a ∈ R₀} ∪ {1 a | a ∈ R₁}` of two `r`-ary relations. -/
@[expose] def relSum {r : ℕ} (R₀ R₁ : BoolRel r) : BoolRel (r + 1) :=
  Finset.univ.filter fun a => if a 0 then (a ∘ Fin.succ) ∈ R₁ else (a ∘ Fin.succ) ∈ R₀

theorem mem_relSum {r : ℕ} {R₀ R₁ : BoolRel r} {a : Fin (r + 1) → Bool} :
    a ∈ relSum R₀ R₁ ↔
      (a 0 = false ∧ (a ∘ Fin.succ) ∈ R₀) ∨ (a 0 = true ∧ (a ∘ Fin.succ) ∈ R₁) := by
  simp only [relSum, Finset.mem_filter, Finset.mem_univ, true_and]
  cases ha : a 0 <;> simp

/-- Slice of an `(r + 1)`-ary relation on `a 0 = c`. -/
@[expose] def relSlice {r : ℕ} (c : Bool) (R : BoolRel (r + 1)) : BoolRel r :=
  Finset.univ.filter fun a => Fin.cons c a ∈ R

theorem mem_relSlice {r : ℕ} {c : Bool} {R : BoolRel (r + 1)} {a : Fin r → Bool} :
    a ∈ relSlice c R ↔ Fin.cons c a ∈ R := by
  simp [relSlice]

theorem relSum_relSlice {r : ℕ} (R : BoolRel (r + 1)) :
    relSum (relSlice false R) (relSlice true R) = R := by
  ext a
  rw [mem_relSum, mem_relSlice, mem_relSlice]
  have hcons : Fin.cons (a 0) (a ∘ Fin.succ) = a := Fin.cons_self_tail a
  cases ha : a 0 <;> simp [← ha, hcons]

theorem bwComp_relSum {r : ℕ} (R₀ R₁ : BoolRel r) :
    bwComp (relSum R₀ R₁) = relSum (bwComp R₁) (bwComp R₀) := by
  ext a
  rw [mem_bwComp, mem_relSum, mem_relSum, mem_bwComp, mem_bwComp]
  cases ha : a 0 <;> simp [Function.comp_def]

/-! ### Standard named Boolean relations -/

/-- Unary constant relation `{0}`. -/
@[expose] def rZero : BoolRel 1 := {fun _ => false}

/-- Unary constant relation `{1}`. -/
@[expose] def rOne : BoolRel 1 := {fun _ => true}

/-- Binary equality relation `{00, 11}`. -/
@[expose] def rEq : BoolRel 2 := Finset.univ.filter fun a => a 0 = a 1

/-- Binary disequality relation `{01, 10}`. -/
@[expose] def rNeq : BoolRel 2 := Finset.univ.filter fun a => a 0 ≠ a 1

/-- Binary OR relation `{01, 10, 11}`. -/
@[expose] def rOr : BoolRel 2 := Finset.univ.filter fun a => a 0 = true ∨ a 1 = true

/-- Binary NAND relation `{00, 01, 10}`. -/
@[expose] def rNand : BoolRel 2 := Finset.univ.filter fun a => a 0 = false ∨ a 1 = false

/-- Binary implication relation `{00, 01, 11}` (`a 0 → a 1`). -/
@[expose] def rImp : BoolRel 2 := Finset.univ.filter fun a => a 0 = true → a 1 = true

/-- Reverse binary implication relation `{00, 10, 11}` (`a 1 → a 0`). -/
@[expose] def rPmi : BoolRel 2 := Finset.univ.filter fun a => a 1 = true → a 0 = true

/-- `k`-ary equality relation `{0^k, 1^k}`. -/
@[expose] def rEqK (k : ℕ) : BoolRel k := {fun _ => false, fun _ => true}

/-- `k`-ary OR relation `{0, 1}^k \ {0^k}`. -/
@[expose] def rOrK (k : ℕ) : BoolRel k := Finset.univ.erase (fun _ => false)

/-- `k`-ary NAND relation `{0, 1}^k \ {1^k}`. -/
@[expose] def rNandK (k : ℕ) : BoolRel k := Finset.univ.erase (fun _ => true)

theorem mem_rZero {a : Fin 1 → Bool} : a ∈ rZero ↔ a 0 = false := by
  simp only [rZero, Finset.mem_singleton]
  exact ⟨fun h => by simp [h], fun h => funext fun i => by fin_cases i; exact h⟩

theorem mem_rOne {a : Fin 1 → Bool} : a ∈ rOne ↔ a 0 = true := by
  simp only [rOne, Finset.mem_singleton]
  exact ⟨fun h => by simp [h], fun h => funext fun i => by fin_cases i; exact h⟩

theorem mem_rEq {a : Fin 2 → Bool} : a ∈ rEq ↔ a 0 = a 1 := by
  simp [rEq]

theorem mem_rNeq {a : Fin 2 → Bool} : a ∈ rNeq ↔ a 0 ≠ a 1 := by
  simp [rNeq]

theorem mem_rOr {a : Fin 2 → Bool} : a ∈ rOr ↔ a 0 = true ∨ a 1 = true := by
  simp [rOr]

theorem mem_rNand {a : Fin 2 → Bool} : a ∈ rNand ↔ a 0 = false ∨ a 1 = false := by
  simp [rNand]

theorem mem_rImp {a : Fin 2 → Bool} : a ∈ rImp ↔ (a 0 = true → a 1 = true) := by
  simp [rImp]

theorem mem_rPmi {a : Fin 2 → Bool} : a ∈ rPmi ↔ (a 1 = true → a 0 = true) := by
  simp [rPmi]

theorem mem_rOrK {k : ℕ} {a : Fin k → Bool} : a ∈ rOrK k ↔ a ≠ fun _ => false := by
  simp [rOrK]

theorem mem_rNandK {k : ℕ} {a : Fin k → Bool} : a ∈ rNandK k ↔ a ≠ fun _ => true := by
  simp [rNandK]

theorem rOrK_two : rOrK 2 = rOr := by
  ext a
  simp only [rOrK, rOr, Finset.mem_erase, Finset.mem_univ, Finset.mem_filter, and_true, true_and]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    apply h
    funext i
    fin_cases i
    · exact Bool.eq_false_iff.mpr h'.1
    · exact Bool.eq_false_iff.mpr h'.2
  · rintro (h0 | h1) heq
    · have := congrFun heq 0; simp [h0] at this
    · have := congrFun heq 1; simp [h1] at this

theorem rNandK_two : rNandK 2 = rNand := by
  ext a
  simp only [rNandK, rNand, Finset.mem_erase, Finset.mem_univ, Finset.mem_filter, and_true,
    true_and]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    apply h
    funext i
    fin_cases i
    · exact Bool.eq_true_of_not_eq_false h'.1
    · exact Bool.eq_true_of_not_eq_false h'.2
  · rintro (h0 | h1) heq
    · have := congrFun heq 0; simp [h0] at this
    · have := congrFun heq 1; simp [h1] at this

theorem bwComp_rOrK (k : ℕ) : bwComp (rOrK k) = rNandK k := by
  ext a
  simp only [mem_bwComp, rOrK, rNandK, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor <;> intro h heq <;> apply h <;> funext i <;>
    have hi := congrFun heq i <;> simp_all

theorem bwComp_rNandK (k : ℕ) : bwComp (rNandK k) = rOrK k := by
  rw [← bwComp_rOrK, bwComp_bwComp]

/-! ### ppp-definability (permutation, pinning, projection) -/

/-- Permute columns of `R` by `σ : Equiv.Perm (Fin r)`. -/
@[expose] def permuteCol {r : ℕ} (σ : Equiv.Perm (Fin r)) (R : BoolRel r) : BoolRel r :=
  R.image (fun a => a ∘ σ)

/-- Pin column `i` of `R` to value `c` (keeping column `i`). -/
@[expose] def pinCol {r : ℕ} (i : Fin r) (c : Bool) (R : BoolRel r) : BoolRel r :=
  R.filter (fun a => a i = c)

/-- Project out (delete) column `i` of `R`. -/
@[expose] def projCol {r : ℕ} (i : Fin (r + 1)) (R : BoolRel (r + 1)) : BoolRel r :=
  R.image (fun a => a ∘ i.succAbove)

theorem mem_permuteCol {r : ℕ} {σ : Equiv.Perm (Fin r)} {R : BoolRel r} {a : Fin r → Bool} :
    a ∈ permuteCol σ R ↔ (a ∘ σ.symm) ∈ R := by
  simp only [permuteCol, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    convert hb using 1; funext i; simp
  · intro ha
    refine ⟨a ∘ σ.symm, ha, ?_⟩
    funext i; simp

theorem mem_pinCol {r : ℕ} {i : Fin r} {c : Bool} {R : BoolRel r} {a : Fin r → Bool} :
    a ∈ pinCol i c R ↔ a ∈ R ∧ a i = c := by
  simp [pinCol]

theorem mem_projCol {r : ℕ} {i : Fin (r + 1)} {R : BoolRel (r + 1)} {a : Fin r → Bool} :
    a ∈ projCol i R ↔ ∃ b ∈ R, b ∘ i.succAbove = a := by
  simp [projCol]

/-- `PPPReducible R R'` (`R ≤_ppp R'`): `R` can be obtained from `R'` by a finite sequence of
column permutations, pinnings, and projections. -/
inductive PPPReducible : {r r' : ℕ} → BoolRel r → BoolRel r' → Prop
  | refl {r : ℕ} (R : BoolRel r) : PPPReducible R R
  | permute {r r' : ℕ} {R : BoolRel r} {R' : BoolRel r'} (σ : Equiv.Perm (Fin r))
      (h : PPPReducible R R') : PPPReducible (permuteCol σ R) R'
  | pin {r r' : ℕ} {R : BoolRel r} {R' : BoolRel r'} (i : Fin r) (c : Bool)
      (h : PPPReducible R R') : PPPReducible (pinCol i c R) R'
  | proj {r r' : ℕ} {R : BoolRel (r + 1)} {R' : BoolRel r'} (i : Fin (r + 1))
      (h : PPPReducible R R') : PPPReducible (projCol i R) R'

theorem PPPReducible.trans {r₁ r₂ r₃ : ℕ} {R₁ : BoolRel r₁} {R₂ : BoolRel r₂} {R₃ : BoolRel r₃}
    (h₁₂ : PPPReducible R₁ R₂) (h₂₃ : PPPReducible R₂ R₃) : PPPReducible R₁ R₃ := by
  induction h₁₂ with
  | refl => exact h₂₃
  | permute σ _ ih => exact .permute σ (ih h₂₃)
  | pin i c _ ih => exact .pin i c (ih h₂₃)
  | proj i _ ih => exact .proj i (ih h₂₃)

/-- Normal form for ppp-definability: `R` is obtained from `R'` by selecting an injective tuple
of columns `f : Fin r ↪ Fin r'` and pinning a finite set `P : Finset (Fin r' × Bool)` of
`(column, value)` constraints on `R'`, projecting away all remaining columns. -/
@[expose] def IsPPPNormalForm {r r' : ℕ} (R : BoolRel r) (R' : BoolRel r') : Prop :=
  ∃ (f : Fin r ↪ Fin r') (P : Finset (Fin r' × Bool)),
    ∀ a : Fin r → Bool, a ∈ R ↔ ∃ b ∈ R', (∀ i, b (f i) = a i) ∧ ∀ jc ∈ P, b jc.1 = jc.2

theorem ppPReducible_of_normalForm {r r' : ℕ} {R : BoolRel r} {R' : BoolRel r'}
    (h : IsPPPNormalForm R R') : PPPReducible R R' := by
  obtain ⟨f, P, hspec⟩ := h
  have hpin : ∀ S : Finset (Fin r' × Bool),
      PPPReducible (R'.filter fun b => ∀ jc ∈ S, b jc.1 = jc.2) R' := by
    intro S
    classical
    induction S using Finset.induction with
    | empty =>
      simpa using PPPReducible.refl R'
    | @insert x s hx ih =>
      have heq : (R'.filter fun b => ∀ jc ∈ insert x s, b jc.1 = jc.2) =
          pinCol x.1 x.2 (R'.filter fun b => ∀ jc ∈ s, b jc.1 = jc.2) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_insert, mem_pinCol]
        constructor
        · rintro ⟨hb, hall⟩
          exact ⟨⟨hb, fun jc hjc => hall jc (Or.inr hjc)⟩, hall x (Or.inl rfl)⟩
        · rintro ⟨⟨hb, hs⟩, hx'⟩
          refine ⟨hb, fun jc hjc => ?_⟩
          rcases hjc with rfl | hjcs
          · exact hx'
          · exact hs jc hjcs
      rw [heq]
      exact .pin x.1 x.2 ih
  have hinj : ∀ {k m : ℕ} (g : Fin k ↪ Fin m) (S : BoolRel m),
      PPPReducible (S.image fun b => b ∘ g) S := by
    intro k m
    induction m generalizing k with
    | zero =>
      intro g S
      have hk : k = 0 := by
        by_contra hne
        exact (g ⟨0, Nat.pos_of_ne_zero hne⟩).elim0
      subst hk
      have heq : (S.image fun b => b ∘ g) = S := by
        ext a; simp only [Finset.mem_image]
        constructor
        · rintro ⟨b, hb, rfl⟩
          convert hb
        · intro ha
          exact ⟨a, ha, funext fun i => i.elim0⟩
      rw [heq]; exact .refl S
    | succ m ih =>
      intro g S
      by_cases hsurj : Function.Surjective g
      · have hcard := Fintype.card_of_bijective (⟨g.injective, hsurj⟩ : Function.Bijective g)
        simp only [Fintype.card_fin] at hcard
        subst hcard
        let σ : Equiv.Perm (Fin (m + 1)) := Equiv.ofBijective g ⟨g.injective, hsurj⟩
        have heq : (S.image fun b => b ∘ g) = permuteCol σ S := rfl
        rw [heq]
        exact .permute σ (.refl S)
      · unfold Function.Surjective at hsurj
        push Not at hsurj
        obtain ⟨j₀, hj₀⟩ := hsurj
        have hmem : ∀ i : Fin k, ∃ l : Fin m, j₀.succAbove l = g i := fun i =>
          Fin.exists_succAbove_eq (hj₀ i)
        choose g' hg' using hmem
        have hg'_inj : Function.Injective g' := fun i₁ i₂ heq =>
          g.injective (by rw [← hg' i₁, ← hg' i₂, heq])
        let e' : Fin k ↪ Fin m := ⟨g', hg'_inj⟩
        have hcomp : (S.image fun b => b ∘ g) =
            (projCol j₀ S).image (fun c => c ∘ e') := by
          ext a
          simp only [Finset.mem_image, mem_projCol]
          constructor
          · rintro ⟨b, hb, rfl⟩
            refine ⟨b ∘ j₀.succAbove, ⟨b, hb, rfl⟩, ?_⟩
            funext i; simp [e', hg' i]
          · rintro ⟨c, ⟨b, hb, rfl⟩, rfl⟩
            refine ⟨b, hb, ?_⟩
            funext i; simp [e', hg' i]
        rw [hcomp]
        exact (ih e' (projCol j₀ S)).trans (.proj j₀ (.refl S))
  set R_pin := R'.filter fun b => ∀ jc ∈ P, b jc.1 = jc.2
  have hReq : R = R_pin.image (fun b => b ∘ f) := by
    ext a
    rw [hspec a]
    simp only [R_pin, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨b, hb, hbf, hbp⟩
      exact ⟨b, ⟨hb, hbp⟩, funext hbf⟩
    · rintro ⟨b, ⟨hb, hbp⟩, rfl⟩
      exact ⟨b, hb, fun _ => rfl, hbp⟩
  rw [hReq]
  exact (hinj f R_pin).trans (hpin P)

theorem ppPReducible_iff_normalForm {r r' : ℕ} {R : BoolRel r} {R' : BoolRel r'} :
    PPPReducible R R' ↔ IsPPPNormalForm R R' := by
  refine ⟨fun h => ?_, ppPReducible_of_normalForm⟩
  induction h with
  | refl R =>
    refine ⟨Function.Embedding.refl _, ∅, fun a => ?_⟩
    simp only [Function.Embedding.refl_apply, Finset.notMem_empty, false_implies, implies_true,
      and_true]
    exact ⟨fun ha => ⟨a, ha, fun _ => rfl⟩, fun ⟨b, hb, hba⟩ => by
      convert hb; exact (funext hba).symm⟩
  | permute σ _ ih =>
    obtain ⟨f, P, hspec⟩ := ih
    refine ⟨σ.toEmbedding.trans f, P, fun a => ?_⟩
    rw [mem_permuteCol, hspec]
    refine exists_congr fun b => and_congr_right fun _ => and_congr_left fun _ => ?_
    constructor
    · intro h i; simpa using h (σ i)
    · intro h i; simpa using h (σ.symm i)
  | @pin r r' R R' i₀ c _ ih =>
    obtain ⟨f, P, hspec⟩ := ih
    classical
    refine ⟨f, insert (f i₀, c) P, fun a => ?_⟩
    rw [mem_pinCol, hspec]
    constructor
    · rintro ⟨⟨b, hb, hbf, hbp⟩, hai⟩
      refine ⟨b, hb, hbf, fun jc hjc => ?_⟩
      rcases Finset.mem_insert.mp hjc with rfl | hjc'
      · exact (hbf i₀).trans hai
      · exact hbp jc hjc'
    · rintro ⟨b, hb, hbf, hbp⟩
      exact ⟨⟨b, hb, hbf, fun jc hjc => hbp jc (Finset.mem_insert_of_mem hjc)⟩,
        (hbf i₀).symm.trans (hbp (f i₀, c) (Finset.mem_insert_self ..))⟩
  | proj i₀ _ ih =>
    obtain ⟨f, P, hspec⟩ := ih
    refine ⟨(⟨i₀.succAbove, Fin.succAbove_right_injective⟩ : Fin _ ↪ Fin _).trans f, P, fun a => ?_⟩
    rw [mem_projCol]
    constructor
    · rintro ⟨a', ha', rfl⟩
      obtain ⟨b, hb, hbf, hbp⟩ := (hspec a').mp ha'
      exact ⟨b, hb, fun i => hbf (i₀.succAbove i), hbp⟩
    · rintro ⟨b, hb, hbf, hbp⟩
      refine ⟨fun j => b (f j), (hspec _).mpr ⟨b, hb, fun _ => rfl, hbp⟩, ?_⟩
      funext i; exact hbf i

theorem PPPReducible.bwComp {r r' : ℕ} {R : BoolRel r} {R' : BoolRel r'}
    (h : PPPReducible R R') :
    PPPReducible (Papers.arxiv_1001_4987.bwComp R) (Papers.arxiv_1001_4987.bwComp R') := by
  induction h with
  | refl R => exact .refl (Papers.arxiv_1001_4987.bwComp R)
  | @permute r r' R R' σ _ ih =>
    have heq : Papers.arxiv_1001_4987.bwComp (permuteCol σ R) =
        permuteCol σ (Papers.arxiv_1001_4987.bwComp R) := by
      ext a; simp [mem_bwComp, mem_permuteCol, Function.comp_def]
    rw [heq]; exact .permute σ ih
  | @pin r r' R R' i c _ ih =>
    have heq : Papers.arxiv_1001_4987.bwComp (pinCol i c R) =
        pinCol i (!c) (Papers.arxiv_1001_4987.bwComp R) := by
      ext a
      simp only [mem_bwComp, mem_pinCol]
      cases a i <;> cases c <;> simp
    rw [heq]; exact .pin i (!c) ih
  | @proj r r' R R' i _ ih =>
    have heq : Papers.arxiv_1001_4987.bwComp (projCol i R) =
        projCol i (Papers.arxiv_1001_4987.bwComp R) := by
      ext a
      simp only [mem_bwComp, mem_projCol]
      constructor
      · rintro ⟨b, hb, heq⟩
        refine ⟨fun j => !(b j), by simpa using hb, ?_⟩
        funext j; have := congrFun heq j
        simp only [Function.comp_apply, Bool.not_eq_eq_eq_not] at this ⊢; exact this
      · rintro ⟨b, hb, rfl⟩
        refine ⟨fun j => !(b j), hb, ?_⟩
        funext j; simp
    rw [heq]; exact .proj i ih

/-! ### Relation classes: affine, IM-conj, OR-conj, NAND-conj, monotonicity -/

/-- A Boolean relation is **affine** if it is the solution set of a system of linear equations
over `GF(2)`. -/
@[expose] def IsAffine {r : ℕ} (R : BoolRel r) : Prop :=
  ∃ S : AffineSystem (Fin r), ∀ a : Fin r → Bool, a ∈ R ↔ S.Holds a

theorem isAffine_iff_parity {r : ℕ} (R : BoolRel r) :
    IsAffine R ↔ Cslib.Logic.IsPolymorphism (Cslib.parity 3) (R : Set (Fin r → Bool)) := by
  rw [isPolymorphism_parity_iff_exists_affineSystem]
  simp only [IsAffine, Finset.mem_coe]

/-- A Boolean relation is in **`IM-conj`** if it is empty or definable by a conjunction of pins
(`x_i = 0`, `x_i = 1`) and binary implications (`x_i → x_j`). (For `r ≥ 1`, emptiness is already
expressible by pinning `x_0 = 0 ∧ x_0 = 1`; including `R = ∅` handles `r = 0` uniformly.) -/
@[expose] def IsIMConj {r : ℕ} (R : BoolRel r) : Prop :=
  R = ∅ ∨
    ∃ (P₀ P₁ : Finset (Fin r)) (E : Finset (Fin r × Fin r)),
      ∀ a : Fin r → Bool, a ∈ R ↔
        (∀ i ∈ P₀, a i = false) ∧ (∀ i ∈ P₁, a i = true) ∧
        (∀ e ∈ E, a e.1 = true → a e.2 = true)

/-- An explicit formula representing a conjunction of pins (`pins0`, `pins1`) and multi-ary
disjunctions (for `OR-conj`) or negated conjunctions (for `NAND-conj`). -/
@[ext] structure ORConjFormula (r : ℕ) where
  /-- Variables pinned to `0`. -/
  pins0 : Finset (Fin r)
  /-- Variables pinned to `1`. -/
  pins1 : Finset (Fin r)
  /-- Clauses (each represented as a finite set of distinct variable indices). -/
  clauses : Finset (Finset (Fin r))
  deriving DecidableEq

namespace ORConjFormula

/-- Evaluate `φ` as an `OR-conj` formula (pins + disjunctions). -/
@[expose] def evalOR {r : ℕ} (φ : ORConjFormula r) (a : Fin r → Bool) : Prop :=
  (∀ i ∈ φ.pins0, a i = false) ∧ (∀ i ∈ φ.pins1, a i = true) ∧
  (∀ S ∈ φ.clauses, ∃ i ∈ S, a i = true)

/-- Evaluate `φ` as a `NAND-conj` formula (pins + negated conjunctions). -/
@[expose] def evalNAND {r : ℕ} (φ : ORConjFormula r) (a : Fin r → Bool) : Prop :=
  (∀ i ∈ φ.pins0, a i = false) ∧ (∀ i ∈ φ.pins1, a i = true) ∧
  (∀ S ∈ φ.clauses, ∃ i ∈ S, a i = false)

/-- The relation defined by `φ` as an `OR-conj` formula. -/
noncomputable def toORRel {r : ℕ} (φ : ORConjFormula r) : BoolRel r := by
  classical
  exact Finset.univ.filter fun a => φ.evalOR a

/-- The relation defined by `φ` as a `NAND-conj` formula. -/
noncomputable def toNANDRel {r : ℕ} (φ : ORConjFormula r) : BoolRel r := by
  classical
  exact Finset.univ.filter fun a => φ.evalNAND a

/-- Normalization conditions of `dyer.tex` §3: no pinned variable appears in any clause,
every clause has at least two distinct arguments, and no clause is a subset of another. -/
@[expose] def IsNormalized {r : ℕ} (φ : ORConjFormula r) : Prop :=
  (∀ S ∈ φ.clauses, ∀ i ∈ S, i ∉ φ.pins0 ∧ i ∉ φ.pins1) ∧
  (∀ S ∈ φ.clauses, 2 ≤ S.card) ∧
  (∀ S ∈ φ.clauses, ∀ T ∈ φ.clauses, S ⊆ T → S = T)

/-- Width of a formula: the maximum arity of its clauses (`0` if there are no clauses). -/
@[expose] def width {r : ℕ} (φ : ORConjFormula r) : ℕ :=
  φ.clauses.sup Finset.card

/-- Maximum number of times any variable appears in `φ` (in pins or clauses). -/
@[expose] def maxVarOcc {r : ℕ} (φ : ORConjFormula r) : ℕ :=
  Finset.univ.sup fun i : Fin r =>
    (φ.clauses.filter fun S => i ∈ S).card +
      (if i ∈ φ.pins0 then 1 else 0) + (if i ∈ φ.pins1 then 1 else 0)

/-- Swap `0`-pins and `1`-pins (dualizing `OR-conj` ↔ `NAND-conj` under `bwComp`). -/
@[expose] def dual {r : ℕ} (φ : ORConjFormula r) : ORConjFormula r :=
  ⟨φ.pins1, φ.pins0, φ.clauses⟩

theorem evalOR_iff {r : ℕ} {φ : ORConjFormula r} {a : Fin r → Bool} :
    φ.evalOR a ↔
      (∀ i ∈ φ.pins0, a i = false) ∧ (∀ i ∈ φ.pins1, a i = true) ∧
      (∀ S ∈ φ.clauses, ∃ i ∈ S, a i = true) := Iff.rfl

theorem evalNAND_iff {r : ℕ} {φ : ORConjFormula r} {a : Fin r → Bool} :
    φ.evalNAND a ↔
      (∀ i ∈ φ.pins0, a i = false) ∧ (∀ i ∈ φ.pins1, a i = true) ∧
      (∀ S ∈ φ.clauses, ∃ i ∈ S, a i = false) := Iff.rfl

theorem isNormalized_iff {r : ℕ} {φ : ORConjFormula r} :
    φ.IsNormalized ↔
      (∀ S ∈ φ.clauses, ∀ i ∈ S, i ∉ φ.pins0 ∧ i ∉ φ.pins1) ∧
      (∀ S ∈ φ.clauses, 2 ≤ S.card) ∧
      (∀ S ∈ φ.clauses, ∀ T ∈ φ.clauses, S ⊆ T → S = T) := Iff.rfl

theorem width_eq_sup {r : ℕ} (φ : ORConjFormula r) :
    φ.width = φ.clauses.sup Finset.card := rfl

theorem maxVarOcc_eq_sup {r : ℕ} (φ : ORConjFormula r) :
    φ.maxVarOcc = Finset.univ.sup fun i : Fin r =>
      (φ.clauses.filter fun S => i ∈ S).card +
        (if i ∈ φ.pins0 then 1 else 0) + (if i ∈ φ.pins1 then 1 else 0) := rfl

theorem evalNAND_dual {r : ℕ} (φ : ORConjFormula r) (a : Fin r → Bool) :
    φ.dual.evalNAND a ↔ φ.evalOR (fun i => !(a i)) := by
  simp only [dual, evalNAND, evalOR, Bool.not_eq_false', Bool.not_eq_true']
  tauto

theorem isNormalized_dual {r : ℕ} {φ : ORConjFormula r} :
    φ.dual.IsNormalized ↔ φ.IsNormalized := by
  simp only [IsNormalized, dual]
  exact and_congr_left fun _ => forall₂_congr fun _ _ => forall₂_congr fun _ _ => and_comm

theorem width_dual {r : ℕ} (φ : ORConjFormula r) : φ.dual.width = φ.width := rfl

theorem maxVarOcc_dual {r : ℕ} (φ : ORConjFormula r) : φ.dual.maxVarOcc = φ.maxVarOcc := by
  unfold maxVarOcc dual
  refine Finset.sup_congr rfl fun i _ => ?_
  dsimp only
  omega

end ORConjFormula

/-- A Boolean relation is in **`OR-conj`** if it is definable by a conjunction of pins and
multi-ary `OR`s. -/
@[expose] def IsORConj {r : ℕ} (R : BoolRel r) : Prop :=
  ∃ φ : ORConjFormula r, ∀ a, a ∈ R ↔ φ.evalOR a

/-- A Boolean relation is in **`NAND-conj`** if it is definable by a conjunction of pins and
multi-ary `NAND`s. -/
@[expose] def IsNANDConj {r : ℕ} (R : BoolRel r) : Prop :=
  ∃ φ : ORConjFormula r, ∀ a, a ∈ R ↔ φ.evalNAND a

theorem isORConj_bwComp_iff {r : ℕ} {R : BoolRel r} :
    IsORConj (bwComp R) ↔ IsNANDConj R := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ.dual, fun a => ?_⟩
    rw [ORConjFormula.evalNAND_dual, ← hφ, mem_bwComp]
    have heq : (fun i => !(!a i)) = a := funext fun i => Bool.not_not (a i)
    rw [heq]
  · rintro ⟨φ, hφ⟩
    refine ⟨φ.dual, fun a => ?_⟩
    rw [mem_bwComp, hφ]
    have hdd : φ.dual.dual = φ := by cases φ; rfl
    have := ORConjFormula.evalNAND_dual φ.dual (fun i => !a i)
    rw [hdd] at this
    have heq : (fun i => !(!a i)) = a := funext fun i => Bool.not_not (a i)
    rw [heq] at this
    exact this

theorem isNANDConj_bwComp_iff {r : ℕ} {R : BoolRel r} :
    IsNANDConj (bwComp R) ↔ IsORConj R := by
  rw [← isORConj_bwComp_iff, bwComp_bwComp]

/-- `0`-valid: contains the all-`false` tuple. -/
@[expose] def IsZeroValid {r : ℕ} (R : BoolRel r) : Prop :=
  (fun _ => false) ∈ R

/-- `1`-valid: contains the all-`true` tuple. -/
@[expose] def IsOneValid {r : ℕ} (R : BoolRel r) : Prop :=
  (fun _ => true) ∈ R

/-- Complete relation: contains all `2^r` tuples. -/
@[expose] def IsComplete {r : ℕ} (R : BoolRel r) : Prop :=
  R = Finset.univ

theorem isZeroValid_iff {r : ℕ} {R : BoolRel r} :
    IsZeroValid R ↔ (fun _ => false) ∈ R := Iff.rfl

theorem isOneValid_iff {r : ℕ} {R : BoolRel r} :
    IsOneValid R ↔ (fun _ => true) ∈ R := Iff.rfl

theorem isComplete_iff {r : ℕ} {R : BoolRel r} :
    IsComplete R ↔ R = Finset.univ := Iff.rfl

/-- Monotone relation: upward-closed under coordinatewise `≤`. -/
@[expose] def IsMonotone {r : ℕ} (R : BoolRel r) : Prop :=
  ∀ a ∈ R, ∀ b : Fin r → Bool, (∀ i, a i ≤ b i) → b ∈ R

/-- Antitone relation: downward-closed under coordinatewise `≤`. -/
@[expose] def IsAntitone {r : ℕ} (R : BoolRel r) : Prop :=
  ∀ a ∈ R, ∀ b : Fin r → Bool, (∀ i, b i ≤ a i) → b ∈ R

/-- Column `i` of `R` is constant if all tuples in `R` agree on coordinate `i`. -/
@[expose] def IsConstCol {r : ℕ} (R : BoolRel r) (i : Fin r) : Prop :=
  ∃ c : Bool, ∀ a ∈ R, a i = c

/-- Pseudo-monotone relation: restriction to non-constant columns is monotone. -/
@[expose] def IsPseudoMonotone {r : ℕ} (R : BoolRel r) : Prop :=
  ∀ a ∈ R, ∀ b : Fin r → Bool,
    (∀ i, IsConstCol R i → b i = a i) → (∀ i, a i ≤ b i) → b ∈ R

/-- Pseudo-antitone relation: restriction to non-constant columns is antitone. -/
@[expose] def IsPseudoAntitone {r : ℕ} (R : BoolRel r) : Prop :=
  ∀ a ∈ R, ∀ b : Fin r → Bool,
    (∀ i, IsConstCol R i → b i = a i) → (∀ i, b i ≤ a i) → b ∈ R

theorem isPseudoMonotone_bwComp_iff {r : ℕ} {R : BoolRel r} :
    IsPseudoMonotone (bwComp R) ↔ IsPseudoAntitone R := by
  have hconst (i : Fin r) : IsConstCol (bwComp R) i ↔ IsConstCol R i := by
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨!c, fun a ha => ?_⟩
      have h1 : (fun j => !a j) ∈ bwComp R := mem_bwComp.mpr (by convert ha; simp)
      have := hc _ h1
      cases h : a i <;> cases c <;> simp_all
    · rintro ⟨c, hc⟩
      refine ⟨!c, fun a ha => ?_⟩
      have := hc (fun j => !a j) (mem_bwComp.mp ha)
      cases h : a i <;> cases c <;> simp_all
  constructor
  · intro h a ha b hcb hle
    have ha' : (fun i => !a i) ∈ bwComp R := mem_bwComp.mpr (by convert ha; simp)
    have hb' := h _ ha' (fun i => !b i) (fun i hi => by
      have := hcb i ((hconst i).mp hi); simp [this]) (fun i => by
      have hi := hle i; cases ha_i : a i <;> cases hb_i : b i <;> simp_all)
    simpa [mem_bwComp] using hb'
  · intro h a ha b hcb hle
    have hb' := h (fun i => !a i) (mem_bwComp.mp ha) (fun i => !b i) (fun i hi => by
      have := hcb i ((hconst i).mpr hi); simp [this]) (fun i => by
      have hi := hle i; cases ha_i : a i <;> cases hb_i : b i <;> simp_all)
    exact mem_bwComp.mpr hb'

/-! ### Boolean constraint languages, pinning, `#CSP`, and `#CSP_d` -/

/-- Extract the `BoolRel (arity R)` associated with a symbol `R` in `(arity, sem)`. -/
@[expose] def langRel {Rel : Type} (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) (R : Rel) :
    BoolRel (arity R) :=
  Finset.univ.filter fun a => sem R (List.ofFn a) = true

theorem mem_langRel {Rel : Type} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    {R : Rel} {a : Fin (arity R) → Bool} :
    a ∈ langRel arity sem R ↔ sem R (List.ofFn a) = true := by
  simp [langRel]

/-- Extending a constraint language alphabet `Rel` by the two constant unary pins `R_0, R_1`. -/
inductive WithPins (Rel : Type) where
  | base (r : Rel)
  | pinZero
  | pinOne
  deriving DecidableEq, Repr

/-- Equivalence between `WithPins Rel` and `Rel ⊕ Bool`. -/
@[expose] def withPinsEquiv (Rel : Type) : WithPins Rel ≃ Rel ⊕ Bool where
  toFun
    | .base r => Sum.inl r
    | .pinZero => Sum.inr false
    | .pinOne => Sum.inr true
  invFun
    | Sum.inl r => .base r
    | Sum.inr false => .pinZero
    | Sum.inr true => .pinOne
  left_inv := fun | .base _ => rfl | .pinZero => rfl | .pinOne => rfl
  right_inv := fun | Sum.inl _ => rfl | Sum.inr false => rfl | Sum.inr true => rfl

instance {Rel : Type} [Fintype Rel] : Fintype (WithPins Rel) :=
  Fintype.ofEquiv (Rel ⊕ Bool) (withPinsEquiv Rel).symm

/-- Arities for `Γ ∪ Γ_pin`. -/
@[expose] def withPinsArity {Rel : Type} (arity : Rel → ℕ) : WithPins Rel → ℕ
  | .base r => arity r
  | .pinZero => 1
  | .pinOne => 1

@[simp] theorem withPinsArity_base {Rel : Type} (arity : Rel → ℕ) (r : Rel) :
    withPinsArity arity (.base r) = arity r := rfl

@[simp] theorem withPinsArity_pinZero {Rel : Type} (arity : Rel → ℕ) :
    withPinsArity arity .pinZero = 1 := rfl

@[simp] theorem withPinsArity_pinOne {Rel : Type} (arity : Rel → ℕ) :
    withPinsArity arity .pinOne = 1 := rfl

/-- Semantics for `Γ ∪ Γ_pin`. -/
@[expose] def withPinsSem {Rel : Type} (sem : Rel → List Bool → Bool) :
    WithPins Rel → List Bool → Bool
  | .base r, xs => sem r xs
  | .pinZero, [false] => true
  | .pinOne, [true] => true
  | _, _ => false

@[simp] theorem withPinsSem_base {Rel : Type} (sem : Rel → List Bool → Bool) (r : Rel)
    (xs : List Bool) : withPinsSem sem (.base r) xs = sem r xs := rfl

@[simp] theorem withPinsSem_pinZero_singleton {Rel : Type} (sem : Rel → List Bool → Bool)
    (b : Bool) : withPinsSem sem .pinZero [b] = !b := by cases b <;> rfl

@[simp] theorem withPinsSem_pinOne_singleton {Rel : Type} (sem : Rel → List Bool → Bool)
    (b : Bool) : withPinsSem sem .pinOne [b] = b := by cases b <;> rfl

theorem withPinsSem_pinZero_eq_true {Rel : Type} (sem : Rel → List Bool → Bool)
    (xs : List Bool) : withPinsSem sem .pinZero xs = true ↔ xs = [false] := by
  cases xs with
  | nil => simp [withPinsSem]
  | cons b tl =>
    cases tl with
    | nil => cases b <;> simp [withPinsSem]
    | cons b' tl' => simp [withPinsSem]

theorem withPinsSem_pinOne_eq_true {Rel : Type} (sem : Rel → List Bool → Bool)
    (xs : List Bool) : withPinsSem sem .pinOne xs = true ↔ xs = [true] := by
  cases xs with
  | nil => simp [withPinsSem]
  | cons b tl =>
    cases tl with
    | nil => cases b <;> simp [withPinsSem]
    | cons b' tl' => simp [withPinsSem]

/-- Canonical encoding for `WithPins Rel`, via `encSum encRel encBool`. -/
@[expose] def encWithPins {Rel : Type} (encRel : Rel ↪ List Bool) : WithPins Rel ↪ List Bool :=
  (withPinsEquiv Rel).toEmbedding.trans (encSum encRel encBool)

/-- A `DeclaredCSP` instance is well-formed for `(arity)` when every constraint has exact arity
and every variable appearing in a scope lies in `0, ..., numVars - 1`. -/
@[expose] def ValidCSP {Rel : Type} (arity : Rel → ℕ) (I : DeclaredCSP Rel) : Prop :=
  I.formula.WellFormed arity ∧ ∀ v ∈ I.formula.vars, v < I.numVars

theorem validCSP_iff {Rel : Type} {arity : Rel → ℕ} {I : DeclaredCSP Rel} :
    ValidCSP arity I ↔ I.formula.WellFormed arity ∧ ∀ v ∈ I.formula.vars, v < I.numVars := Iff.rfl

/-- Maximum variable occurrence degree at most `d` (`dyer.tex` §2.2). -/
@[expose] def HasMaxDegree {Rel : Type} (d : ℕ) (F : CSP Rel ℕ) : Prop :=
  ∀ v : ℕ, F.vars.count v ≤ d

theorem hasMaxDegree_iff {Rel : Type} {d : ℕ} {F : CSP Rel ℕ} :
    HasMaxDegree d F ↔ ∀ v : ℕ, F.vars.count v ≤ d := Iff.rfl

/-- A `DeclaredCSP` instance is valid of degree at most `d`. -/
@[expose] def ValidCSPd {Rel : Type} (arity : Rel → ℕ) (d : ℕ) (I : DeclaredCSP Rel) : Prop :=
  ValidCSP arity I ∧ HasMaxDegree d I.formula

/-- Unbounded-degree `#CSP(Γ)`: number of satisfying assignments to `0, ..., I.numVars - 1`
(returning `0` on syntactically malformed instances). -/
noncomputable def numCSP {Rel : Type} (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (I : DeclaredCSP Rel) : ℕ := by
  classical
  exact if ValidCSP arity I then I.formula.modelCountOn sem (Finset.range I.numVars) else 0

theorem numCSP_of_valid {Rel : Type} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    {I : DeclaredCSP Rel} (h : ValidCSP arity I) :
    numCSP arity sem I = I.formula.modelCountOn sem (Finset.range I.numVars) := by
  classical
  unfold numCSP
  simp only [h, ↓reduceIte]

theorem numCSP_of_not_valid {Rel : Type} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    {I : DeclaredCSP Rel} (h : ¬ ValidCSP arity I) :
    numCSP arity sem I = 0 := by
  classical
  unfold numCSP
  simp only [h, ↓reduceIte]

/-- Bounded-degree `#CSP_d(Γ)`: restriction of `#CSP(Γ)` to instances of degree at most `d`. -/
noncomputable def numCSPd {Rel : Type} (d : ℕ) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (I : DeclaredCSP Rel) : ℕ := by
  classical
  exact if ValidCSPd arity d I then I.formula.modelCountOn sem (Finset.range I.numVars) else 0

theorem numCSPd_of_valid {Rel : Type} {d : ℕ} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    {I : DeclaredCSP Rel} (h : ValidCSPd arity d I) :
    numCSPd d arity sem I = I.formula.modelCountOn sem (Finset.range I.numVars) := by
  classical
  unfold numCSPd
  simp only [h, ↓reduceIte]

theorem numCSPd_of_not_valid {Rel : Type} {d : ℕ} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    {I : DeclaredCSP Rel} (h : ¬ ValidCSPd arity d I) :
    numCSPd d arity sem I = 0 := by
  classical
  unfold numCSPd
  simp only [h, ↓reduceIte]

/-! ### Simulating equality (`dyer.tex` §4) -/

/-- The language `(arity, sem)` **`d`-simulates `k`-ary equality** (`R_{=,k}`) if there is a
`(Γ ∪ Γ_pin)`-CSP instance `F` on `ℓ ≥ k` variables of maximum degree at most `d`, with each
port variable `0, ..., k - 1` occurring at most `d - 1` times, having `m ≥ 1` satisfying
assignments with all ports `0`, `m` with all ports `1`, and no other satisfying assignments. -/
@[expose] def DSimulatesEqK {Rel : Type} (d : ℕ) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (k : ℕ) : Prop :=
  ∃ (ℓ : ℕ) (_hℓ : k ≤ ℓ) (F : CSP (WithPins Rel) ℕ) (m : ℕ),
    1 ≤ m ∧
    F.WellFormed (withPinsArity arity) ∧
    (∀ v ∈ F.vars, v < ℓ) ∧
    HasMaxDegree d F ∧
    (∀ i < k, F.vars.count i ≤ d - 1) ∧
    (∀ σ : Fin ℓ → Bool,
      F.eval (withPinsSem sem) (fun v => if hv : v < ℓ then σ ⟨v, hv⟩ else false) = true →
      (∀ i : Fin ℓ, i.val < k → σ i = false) ∨ (∀ i : Fin ℓ, i.val < k → σ i = true)) ∧
    (Finset.univ.filter fun σ : Fin ℓ → Bool =>
      F.eval (withPinsSem sem) (fun v => if hv : v < ℓ then σ ⟨v, hv⟩ else false) = true ∧
      ∀ i : Fin ℓ, i.val < k → σ i = false).card = m ∧
    (Finset.univ.filter fun σ : Fin ℓ → Bool =>
      F.eval (withPinsSem sem) (fun v => if hv : v < ℓ then σ ⟨v, hv⟩ else false) = true ∧
      ∀ i : Fin ℓ, i.val < k → σ i = true).card = m

/-- The language `(arity, sem)` **`d`-simulates equality** if it `d`-simulates `R_{=,k}` for
all `k ≥ 2`. -/
@[expose] def DSimulatesEq {Rel : Type} (d : ℕ) (arity : Rel → ℕ)
    (sem : Rel → List Bool → Bool) : Prop :=
  ∀ k : ℕ, 2 ≤ k → DSimulatesEqK d arity sem k

/-- Semantics function for a single Boolean relation `R : BoolRel r`. -/
@[expose] def singleSem {r : ℕ} (R : BoolRel r) : Unit → List Bool → Bool :=
  fun _ xs =>
    if h : xs.length = r then decide ((fun i : Fin r => xs[i.val]'(h ▸ i.2)) ∈ R) else false

theorem singleSem_of_length {r : ℕ} (R : BoolRel r) (u : Unit) {xs : List Bool}
    (h : xs.length = r) :
    singleSem R u xs = decide ((fun i : Fin r => xs[i.val]'(h ▸ i.2)) ∈ R) := by
  simp only [singleSem, h, ↓reduceDIte]

@[simp] theorem singleSem_ofFn {r : ℕ} (R : BoolRel r) (u : Unit) (a : Fin r → Bool) :
    singleSem R u (List.ofFn a) = decide (a ∈ R) := by
  rw [singleSem_of_length R u (List.length_ofFn)]
  congr 2; funext i; simp

theorem langRel_singleSem {r : ℕ} (R : BoolRel r) (u : Unit) :
    langRel (fun _ : Unit => r) (singleSem R) u = R := by
  ext a; simp [mem_langRel]

/-- A single relation `R` `d`-simulates equality. -/
@[expose] def RelDSimulatesEq {r : ℕ} (d : ℕ) (R : BoolRel r) : Prop :=
  DSimulatesEq d (fun _ : Unit => r) (singleSem R)

/-- Arity function for a pair of Boolean relations of arities `r` and `r'`. -/
@[expose] def pairArity (r r' : ℕ) : Bool → ℕ := fun b => if b then r' else r

@[simp] theorem pairArity_false (r r' : ℕ) : pairArity r r' false = r := rfl

@[simp] theorem pairArity_true (r r' : ℕ) : pairArity r r' true = r' := rfl

/-- Semantics function for a pair of Boolean relations `R : BoolRel r` and `R' : BoolRel r'`. -/
@[expose] def pairSem {r r' : ℕ} (R : BoolRel r) (R' : BoolRel r') : Bool → List Bool → Bool
  | false, xs => singleSem R () xs
  | true, xs => singleSem R' () xs

@[simp] theorem pairSem_false {r r' : ℕ} (R : BoolRel r) (R' : BoolRel r') (xs : List Bool) :
    pairSem R R' false xs = singleSem R () xs := rfl

@[simp] theorem pairSem_true {r r' : ℕ} (R : BoolRel r) (R' : BoolRel r') (xs : List Bool) :
    pairSem R R' true xs = singleSem R' () xs := rfl

/-- A pair of relations `{R, R'}` `d`-simulates equality. -/
@[expose] def PairDSimulatesEq {r r' : ℕ} (d : ℕ) (R : BoolRel r) (R' : BoolRel r') : Prop :=
  DSimulatesEq d (pairArity r r') (pairSem R R')

/-! ### Bipartite independent sets (`#BIS`), hypergraph independent sets (`#w-HIS_d`), `#IS_d` -/

/-- A bipartite graph on `leftVars` left vertices and `rightVars` right vertices. -/
@[ext] structure BipartiteGraph where
  /-- Number of left vertices (`0, ..., leftVars - 1`). -/
  leftVars : ℕ
  /-- Number of right vertices (`0, ..., rightVars - 1`). -/
  rightVars : ℕ
  /-- Edges `(u, v)` joining left vertex `u` to right vertex `v`. -/
  edges : List (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Canonical bit encoding of `BipartiteGraph`. -/
enc_structure encBipartite : BipartiteGraph where
  leftVars : encUnary,
  rightVars : encUnary,
  edges : (encList (encPair encNat encNat))

/-- Every edge endpoint lies within its declared bipartition side. -/
@[expose] def BipartiteGraph.Valid (G : BipartiteGraph) : Prop :=
  ∀ e ∈ G.edges, e.1 < G.leftVars ∧ e.2 < G.rightVars

/-- Number of independent sets in a bipartite graph (`#BIS`), returning `0` if malformed. -/
noncomputable def numBIS (G : BipartiteGraph) : ℕ := by
  classical
  exact if G.Valid then
    ((Finset.range G.leftVars).powerset ×ˢ (Finset.range G.rightVars).powerset).filter
      (fun ST => ∀ e ∈ G.edges, ¬ (e.1 ∈ ST.1 ∧ e.2 ∈ ST.2)) |>.card
  else 0

theorem numBIS_of_valid {G : BipartiteGraph} (h : G.Valid)
    [DecidablePred fun ST : Finset ℕ × Finset ℕ => ∀ e ∈ G.edges, ¬ (e.1 ∈ ST.1 ∧ e.2 ∈ ST.2)] :
    numBIS G =
      (((Finset.range G.leftVars).powerset ×ˢ (Finset.range G.rightVars).powerset).filter
        fun ST => ∀ e ∈ G.edges, ¬ (e.1 ∈ ST.1 ∧ e.2 ∈ ST.2)).card := by
  classical
  unfold numBIS
  simp only [h, ↓reduceIte]
  congr 1
  ext ST
  simp

theorem numBIS_of_not_valid {G : BipartiteGraph} (h : ¬ G.Valid) : numBIS G = 0 := by
  classical
  unfold numBIS
  simp only [h, ↓reduceIte]

/-- A hypergraph instance on `0, ..., numVars - 1` with explicit hyper-edge list. -/
@[ext] structure HypergraphInstance where
  /-- Number of declared vertices (`0, ..., numVars - 1`). -/
  numVars : ℕ
  /-- List of hyper-edges (each a list of vertex indices). -/
  edges : List (List ℕ)
  deriving DecidableEq, Repr

/-- Canonical bit encoding of `HypergraphInstance`. -/
enc_structure encHypergraph : HypergraphInstance where
  numVars : encUnary,
  edges : (encList (encList encNat))

/-- A hypergraph is valid of width at most `w` and degree at most `d`: every hyper-edge is a
nonempty duplicate-free list of at most `w` vertices in `0, ..., numVars - 1`, hyper-edges are
pairwise distinct as vertex sets, and each vertex lies in at most `d` hyper-edges. -/
@[expose] def HypergraphInstance.Valid (w d : ℕ) (H : HypergraphInstance) : Prop :=
  (∀ e ∈ H.edges, 1 ≤ e.length ∧ e.length ≤ w ∧ e.Nodup ∧ ∀ v ∈ e, v < H.numVars) ∧
  (H.edges.map List.toFinset).Nodup ∧
  ∀ v : ℕ, H.edges.countP (fun e => decide (v ∈ e)) ≤ d

theorem HypergraphInstance.valid_iff {w d : ℕ} {H : HypergraphInstance} :
    H.Valid w d ↔
      (∀ e ∈ H.edges, 1 ≤ e.length ∧ e.length ≤ w ∧ e.Nodup ∧ ∀ v ∈ e, v < H.numVars) ∧
      (H.edges.map List.toFinset).Nodup ∧
      ∀ v : ℕ, H.edges.countP (fun e => decide (v ∈ e)) ≤ d := Iff.rfl

/-- `S` is an independent set of hypergraph `H` if `S ⊆ {0, ..., numVars - 1}` and no hyper-edge
is contained in `S`. -/
@[expose] def HypergraphInstance.IsIndep (H : HypergraphInstance) (S : Finset ℕ) : Prop :=
  S ⊆ Finset.range H.numVars ∧ ∀ e ∈ H.edges, ¬ (e.toFinset ⊆ S)

theorem HypergraphInstance.isIndep_iff {H : HypergraphInstance} {S : Finset ℕ} :
    H.IsIndep S ↔ S ⊆ Finset.range H.numVars ∧ ∀ e ∈ H.edges, ¬ (e.toFinset ⊆ S) := Iff.rfl

/-- Counting independent sets in width-`w`, degree-`d` hypergraphs (`#w-HIS_d`). -/
noncomputable def numWHISd (w d : ℕ) (H : HypergraphInstance) : ℕ := by
  classical
  exact if H.Valid w d then
    ((Finset.range H.numVars).powerset.filter fun S => H.IsIndep S).card
  else 0

theorem numWHISd_of_valid {w d : ℕ} {H : HypergraphInstance} (h : H.Valid w d)
    [DecidablePred fun S : Finset ℕ => H.IsIndep S] :
    numWHISd w d H = ((Finset.range H.numVars).powerset.filter fun S => H.IsIndep S).card := by
  classical
  unfold numWHISd
  simp only [h, ↓reduceIte]
  congr 1
  ext S
  simp

theorem numWHISd_of_not_valid {w d : ℕ} {H : HypergraphInstance} (h : ¬ H.Valid w d) :
    numWHISd w d H = 0 := by
  classical
  unfold numWHISd
  simp only [h, ↓reduceIte]

/-- Number of independent sets of an encoded `Cslib.Complexity.Graph`. -/
noncomputable def numIS (G : Graph) : ℕ := by
  classical
  exact (G.vertices.toFinset.powerset.filter fun (S : Finset ℕ) =>
    G.toSimpleGraph.IsIndepSet (S : Set ℕ)).card

theorem numIS_eq_card (G : Graph)
    [DecidablePred fun S : Finset ℕ => G.toSimpleGraph.IsIndepSet (S : Set ℕ)] :
    numIS G = (G.vertices.toFinset.powerset.filter fun S : Finset ℕ =>
      G.toSimpleGraph.IsIndepSet (S : Set ℕ)).card := by
  classical
  unfold numIS
  congr 1
  ext S
  simp

/-- A `Graph` has maximum degree at most `d` if every declared vertex has at most `d` neighbors
in `G.induced`. -/
@[expose] def GraphHasMaxDegree (d : ℕ) (G : Graph) : Prop :=
  ∀ v : {u // u ∈ G.vertices}, (Finset.univ.filter fun w => G.induced.Adj v w).card ≤ d

theorem graphHasMaxDegree_iff {d : ℕ} {G : Graph} :
    GraphHasMaxDegree d G ↔
      ∀ v : {u // u ∈ G.vertices}, (Finset.univ.filter fun w => G.induced.Adj v w).card ≤ d :=
  Iff.rfl

/-- Counting independent sets in graphs of maximum degree at most `d` (`#IS_d`). -/
noncomputable def numISd (d : ℕ) (G : Graph) : ℕ := by
  classical
  exact if GraphHasMaxDegree d G then numIS G else 0

theorem numISd_of_valid {d : ℕ} {G : Graph} (h : GraphHasMaxDegree d G) :
    numISd d G = numIS G := by
  classical
  unfold numISd
  simp only [h, ↓reduceIte]

theorem numISd_of_not_valid {d : ℕ} {G : Graph} (h : ¬ GraphHasMaxDegree d G) :
    numISd d G = 0 := by
  classical
  unfold numISd
  simp only [h, ↓reduceIte]

/-! ### Total decoders for encodings used in transitivity and FPRAS closure -/

private theorem computableInDegree_decide_eq_const (c : List Bool) :
    ∃ d, ComputableInDegree (fun w : List Bool => decide (c = w)) encBits encBool d 1 := by
  induction c with
  | nil =>
    refine ⟨1, Internal.DecoderWords.empty_degree.of_enc_eq fun w => ?_⟩
    cases w <;> simp
  | cons b cs ih =>
    obtain ⟨d, hcs⟩ := ih
    have htail := hcs.comp Internal.DecoderWords.tail_degree
    have hhead : ComputableInDegree (fun w : List Bool => decide (b = w.headD false))
        encBits encBool 1 1 := by
      cases b
      · have hnot : ComputableInDegree (fun w : List Bool => if w.headD false then false else true)
            encBits encBool 1 1 :=
          ComputableInDegree.ite_le Internal.DecoderWords.bool_degree
            (ComputableInDegree.const false) (ComputableInDegree.const true) le_rfl (by omega)
        exact hnot.of_enc_eq fun w => by cases w.headD false <;> rfl
      · exact Internal.DecoderWords.bool_degree.of_enc_eq fun w => by cases w.headD false <;> rfl
    have hinner := ComputableInDegree.ite_le hhead htail (ComputableInDegree.const false)
      le_rfl (by omega : max (1 * 1) 0 ≤ 1)
    have hfull := ComputableInDegree.ite_le Internal.DecoderWords.empty_degree
      (ComputableInDegree.const false) hinner le_rfl (by omega : max 0 1 ≤ 1)
    refine ⟨_, hfull.of_enc_eq fun w => ?_⟩
    cases w with
    | nil => simp
    | cons b' ws =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
        Function.comp_apply, List.tail_cons, List.cons.injEq]
      by_cases hb : b = b'
      · subst hb
        by_cases hcs : cs = ws <;> simp [hcs]
      · simp [hb]

/-- Any encoding `encRel : Rel ↪ List Bool` on a nonempty finite type has a total polynomial-time
decoder. -/
noncomputable def decoderOfFintype {Rel : Type} [Fintype Rel] [Nonempty Rel]
    (encRel : Rel ↪ List Bool) : Decoder encRel := by
  classical
  let fallback : Rel := Classical.arbitrary Rel
  let elems : List Rel := Finset.univ.toList
  have hmem : ∀ r : Rel, r ∈ elems := fun r => Finset.mem_toList.mpr (Finset.mem_univ r)
  let dec : List Bool → Rel := fun w =>
    (elems.find? fun r => decide (encRel r = w)).getD fallback
  have hdec_enc : ∀ r : Rel, dec (encRel r) = r := by
    intro r
    dsimp only [dec]
    cases hf : elems.find? (fun r' => decide (encRel r' = encRel r)) with
    | none =>
      exact absurd (decide_eq_true rfl) (List.find?_eq_none.mp hf r (hmem r))
    | some r' =>
      have hr' := of_decide_eq_true
        (List.find?_some (p := fun r' => decide (encRel r' = encRel r)) hf)
      exact encRel.injective hr'
  have hdeg : ∀ (l : List Rel), ∃ d e,
      ComputableInDegree
        (fun w => (l.find? fun r => decide (encRel r = w)).getD fallback)
        encBits encRel d e := by
    intro l
    induction l with
    | nil =>
      exact ⟨1, 0, ComputableInDegree.const fallback⟩
    | cons a tl ih =>
      obtain ⟨d, e, htl⟩ := ih
      obtain ⟨da, heq⟩ := computableInDegree_decide_eq_const (encRel a)
      have hite := ComputableInDegree.ite_le heq (ComputableInDegree.const a) htl le_rfl le_rfl
      refine ⟨_, _, hite.of_enc_eq fun w => ?_⟩
      simp only [List.find?_cons]
      cases decide (encRel a = w) <;> simp
  exact ⟨dec, hdec_enc, hdeg elems⟩

/-- Total polynomial-time decoder for `encBipartite`. -/
def bipartiteDecoder : Decoder encBipartite :=
  Decoder.map (Decoder.pair Decoder.unary (Decoder.pair Decoder.unary
      (Decoder.list (Decoder.pair Decoder.nat Decoder.nat))))
    (fun p => ⟨p.1, p.2.1, p.2.2⟩)
    (fun G => (G.leftVars, (G.rightVars, G.edges)))
    (fun _ => rfl)
    (fun _ => rfl)

/-- Total polynomial-time decoder for `encHypergraph`. -/
def hypergraphDecoder : Decoder encHypergraph :=
  Decoder.map (Decoder.pair Decoder.unary (Decoder.list (Decoder.list Decoder.nat)))
    (fun p => ⟨p.1, p.2⟩)
    (fun H => (H.numVars, H.edges))
    (fun _ => rfl)
    (fun _ => rfl)

/-- Total polynomial-time decoder for `encGraph`. -/
def graphDecoder : Decoder encGraph :=
  Decoder.map (Decoder.pair (Decoder.list Decoder.nat)
      (Decoder.list (Decoder.pair Decoder.nat Decoder.nat)))
    (fun p => ⟨p.1, p.2⟩)
    (fun G => (G.vertices, G.edges))
    (fun _ => rfl)
    (fun _ => rfl)

/-- Total polynomial-time decoder for `encDeclaredCSP encRel` given `Decoder encRel`. -/
def declaredCSPDecoder {Rel : Type} {encRel : Rel ↪ List Bool} (D : Decoder encRel) :
    Decoder (encDeclaredCSP encRel) :=
  Decoder.map
    (Decoder.pair Decoder.unary
      (Decoder.list (Decoder.map (Decoder.pair D (Decoder.list Decoder.nat))
        (fun p => ⟨p.1, p.2⟩) (fun c => (c.rel, c.scope)) (fun _ => rfl) (fun _ => rfl))))
    (fun p => ⟨p.1, p.2⟩)
    (fun I => (I.numVars, I.formula))
    (fun _ => rfl)
    (fun _ => rfl)

/-- Total polynomial-time decoder for `encWithPins encRel` given `Decoder encRel`. -/
def withPinsDecoder {Rel : Type} {encRel : Rel ↪ List Bool} (D : Decoder encRel) :
    Decoder (encWithPins encRel) :=
  Decoder.map (Decoder.sum D Decoder.bool)
    (withPinsEquiv Rel).symm
    (withPinsEquiv Rel)
    (withPinsEquiv Rel).symm_apply_apply
    (fun a => by simp [encWithPins])

end Papers.arxiv_1001_4987
