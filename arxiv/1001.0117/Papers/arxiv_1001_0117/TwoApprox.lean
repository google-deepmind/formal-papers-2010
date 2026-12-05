module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyang Gu, John M. Hitchcock, A. Pavan,
   "Collapsing and Separating Completeness Notions under Average-Case and Worst-Case
   Hypotheses", arXiv:1001.0117, https://arxiv.org/abs/1001.0117. Original paper copyright (c)
   2010 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1001_0117.Defs
import Papers.arxiv_1001_0117.PippengerFischer
import CslibFrontier.Computability.Circuit.Boolean.AtLeast
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Foundations.Combinatorics.MajorityVote
import Mathlib.Data.Nat.Log

/-!
# Circuit complexity of 2-approximable languages (Theorem `\label{2mctheorem}`)

Formalizes **Theorem `\label{2mctheorem}`** (`section2.tex:48-51`): if `t : ℕ → ℕ` is
superpolynomial and `A` is infinitely-often lengthwise `2`-approximable in time `O(t(n))`, then
`circuitComplexity A n ≤ t n ^ 2` for infinitely many `n`.

## Proof overview

1. **Deterministic elimination + Adleman majority (`circuitComplexity_le_of_twoApprox`)**:
   Given a 2-approximator `(g₁, g₂)` for `A` at length `n` with De Morgan circuit size at most `S`,
   iteratively pick advice strings `y ∈ U` deciding at least `|U| / 4` remaining elements of `U`
   (either via `g₂(x, y) = χ_A(y)` or `g₁(y, x) = χ_A(y)`). After at most `3n + 1` rounds, every
   surviving `x ∈ U` decides fewer than `|U| / 4` elements of `U`, hence at least `3/4 > 2/3` of
   `y ∈ U` satisfy `!g₁(x, y) = χ_A(x)`. Applying `Cslib.exists_forall_lt_card_filter_mem` yields
   `12(n + 1)` majority advice strings, giving total circuit size `O((n + 1) * (S + n + 1))`.
2. **Pippenger–Fischer simulation (`exists_complexity_pair_le_mul_log`)**:
   Each coordinate of the `O(t(n))`-time 2-approximator has circuit size
   `O((t(n) + 1) * (log₂(n + t(n) + 2) + 1))`.
3. **Asymptotic absorption**:
   Since `t` is superpolynomial, for all sufficiently large `n` we have
   `C * (n + 1) * (t(n) + 1) * (log₂(t(n)) + K) + C * (n + 1)^2 ≤ t(n)^2`.

## Main results

* `circuitComplexity_le_of_twoApprox`: circuit-size upper bound from a 2-approximator at length `n`.
* `theorem_2mctheorem`: Theorem `\label{2mctheorem}` (`section2.tex:48-51`).
-/

public section

namespace Papers.arxiv_1001_0117

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Filter

section TwoApproxCombinatorics

variable {n : ℕ}

/-- Whether `y` (with known membership bit `a y`) deterministically certifies `x` via `(g₁, g₂)`. -/
private abbrev decidesAt (g₁ g₂ : BitString n → BitString n → Bool) (a : BitString n → Bool)
    (y x : BitString n) : Prop :=
  g₂ x y = a y ∨ g₁ y x = a y

private lemma three_pow_mul_two_pow_lt_four_pow' (n : ℕ) :
    3 ^ (3 * n + 1) * 2 ^ n < 4 ^ (3 * n + 1) := by
  have h54 : 54 ^ n ≤ 64 ^ n := Nat.pow_le_pow_left (by omega) n
  have hpos : 1 ≤ 64 ^ n := Nat.one_le_pow _ _ (by omega)
  have hL : 3 ^ (3 * n + 1) * 2 ^ n = 3 * 54 ^ n := by
    rw [pow_succ, pow_mul, show (3 : ℕ) ^ 3 = 27 by norm_num]
    calc 27 ^ n * 3 * 2 ^ n = 3 * (27 ^ n * 2 ^ n) := by ring
      _ = 3 * (27 * 2) ^ n := by rw [mul_pow]
      _ = 3 * 54 ^ n := by norm_num
  have hR : 4 ^ (3 * n + 1) = 4 * 64 ^ n := by
    rw [pow_succ', pow_mul, show (4 : ℕ) ^ 3 = 64 by norm_num]
  omega

/-- Iterative quarter-elimination: starting from `U` with `3 ^ m * #U < 4 ^ m`, after at most `m`
elimination rounds we reach a list `ys` (`ys.length ≤ m`) and residual set `U' ⊆ U` such that every
`x ∈ U \ U'` is decided by some `y ∈ ys`, and every `z ∈ U'` decides strictly fewer than `#U' / 4`
elements of `U'`. -/
private lemma exists_elim_list (g₁ g₂ : BitString n → BitString n → Bool)
    (a : BitString n → Bool) :
    ∀ (m : ℕ) (U : Finset (BitString n)), 3 ^ m * #U < 4 ^ m →
      ∃ (ys : List (BitString n)) (U' : Finset (BitString n)),
        ys.length ≤ m ∧ U' ⊆ U ∧
        (∀ x ∈ U, x ∉ U' → ∃ y ∈ ys, decidesAt g₁ g₂ a y x) ∧
        (∀ z ∈ U', 4 * #{w ∈ U' | decidesAt g₁ g₂ a z w} < #U')
  | 0, U, hm => by
    have hU : U = ∅ := Finset.card_eq_zero.1 (by simpa using hm)
    subst hU
    exact ⟨[], ∅, le_rfl, Subset.rfl, by simp, by simp⟩
  | m + 1, U, hm => by
    by_cases hlow : ∀ z ∈ U, 4 * #{w ∈ U | decidesAt g₁ g₂ a z w} < #U
    · exact ⟨[], U, by simp, Subset.rfl, fun x _ hx => (hx ‹_›).elim, hlow⟩
    · push Not at hlow
      obtain ⟨y, hyU, hycard⟩ := hlow
      let D := U.filter fun w => decidesAt g₁ g₂ a y w
      let U₁ := U \ D
      have hD_ge : #U ≤ 4 * #D := hycard
      have hDsub : D ⊆ U := filter_subset _ _
      have hU₁4 : 4 * #U₁ ≤ 3 * #U := by
        have hcard : #U₁ = #U - #D := card_sdiff_of_subset hDsub
        have hle : #D ≤ #U := card_le_card hDsub
        omega
      have hm' : 3 ^ m * #U₁ < 4 ^ m := by
        have hmul : 4 * (3 ^ m * #U₁) < 4 * 4 ^ m := by
          calc 4 * (3 ^ m * #U₁) = 3 ^ m * (4 * #U₁) := by ring
            _ ≤ 3 ^ m * (3 * #U) := Nat.mul_le_mul_left _ hU₁4
            _ = 3 ^ (m + 1) * #U := by rw [pow_succ]; ring
            _ < 4 ^ (m + 1) := hm
            _ = 4 * 4 ^ m := by rw [pow_succ']
        omega
      obtain ⟨ys, U', hlen, hsub, hcov, hres⟩ := exists_elim_list g₁ g₂ a m U₁ hm'
      refine ⟨y :: ys, U', by simp; omega, hsub.trans sdiff_subset, fun x hxU hxU' => ?_, hres⟩
      by_cases hxD : x ∈ D
      · exact ⟨y, List.mem_cons_self, (mem_filter.1 hxD).2⟩
      · obtain ⟨z, hz, hzx⟩ := hcov x (mem_sdiff.2 ⟨hxU, hxD⟩) hxU'
        exact ⟨z, List.mem_cons_of_mem y hz, hzx⟩

/-- Complexity of `if b then f x else !f x` is at most `complexity f + 1`. -/
private lemma complexity_xor_const_le (f : BooleanFunction n) (b : Bool) :
    complexity interpretation (single fun x => if b then f x else !f x) ≤
      complexity interpretation (single f) + 1 := by
  cases b
  · simpa using complexity_not_le f
  · simp

/-- Complexity of an `if c then t else e` expression is at most
`2 * C(c) + C(t) + C(e) + 4`. -/
private lemma complexity_ite_le (c t e : BooleanFunction n) :
    complexity interpretation (single fun x => if c x then t x else e x) ≤
      2 * complexity interpretation (single c) + complexity interpretation (single t) +
        complexity interpretation (single e) + 4 := by
  have heq : (fun x => if c x then t x else e x) = fun x => (c x && t x) || (!c x && e x) := by
    funext x; cases c x <;> simp
  rw [heq]
  have h1 := complexity_or_le (fun x => c x && t x) (fun x => !c x && e x)
  have h2 := complexity_and_le c t
  have h3 := complexity_and_le (fun x => !c x) e
  have h4 := complexity_not_le c
  calc complexity interpretation (single fun x => (c x && t x) || (!c x && e x))
      ≤ complexity interpretation (single fun x => c x && t x) +
        complexity interpretation (single fun x => !c x && e x) + 1 := h1
    _ ≤ (complexity interpretation (single c) + complexity interpretation (single t) + 1) +
        (complexity interpretation (single fun x => !c x) +
          complexity interpretation (single e) + 1) + 1 :=
        Nat.add_le_add_right (Nat.add_le_add h2 h3) 1
    _ ≤ (complexity interpretation (single c) + complexity interpretation (single t) + 1) +
        ((complexity interpretation (single c) + 1) +
          complexity interpretation (single e) + 1) + 1 :=
        Nat.add_le_add_right
          (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right h4 _) 1) _) 1
    _ = 2 * complexity interpretation (single c) + complexity interpretation (single t) +
        complexity interpretation (single e) + 4 := by ring

/-- **Circuit-size bound for 2-approximable functions at a single length `n`**.
If `G₁, G₂ : BitString (n + n) → Bool` exclude `(a x, a y)` on every pair `(x, y)` and each has
De Morgan circuit complexity at most `S`, then `a` has circuit complexity at most
`40 * (n + 1) * S + 500 * (n + 1) ^ 2`. -/
theorem complexity_le_of_twoApprox {n S : ℕ} (a : BitString n → Bool)
    (G₁ G₂ : BooleanFunction (n + n))
    (hS₁ : complexity interpretation (single G₁) ≤ S)
    (hS₂ : complexity interpretation (single G₂) ≤ S)
    (happrox : ∀ x y : BitString n, (G₁ (Fin.append x y), G₂ (Fin.append x y)) ≠ (a x, a y)) :
    complexity interpretation (single a) ≤ 40 * (n + 1) * S + 500 * (n + 1) ^ 2 := by
  classical
  let g₁ (x y : BitString n) : Bool := G₁ (Fin.append x y)
  let g₂ (x y : BitString n) : Bool := G₂ (Fin.append x y)
  have hU0 : 3 ^ (3 * n + 1) * #(univ : Finset (BitString n)) < 4 ^ (3 * n + 1) := by
    simpa [BitString.card] using three_pow_mul_two_pow_lt_four_pow' n
  obtain ⟨ys, U', hys_len, _, hcov, hres⟩ := exists_elim_list g₁ g₂ a (3 * n + 1) univ hU0
  -- Build the fallback function `base : BooleanFunction n` agreeing with `a` on `U'`
  have hbase : ∃ base : BooleanFunction n, (∀ x ∈ U', base x = a x) ∧
      complexity interpretation (single base) ≤
        (12 * n + 12) * (S + 3) + (2 + (12 * n + 12) * (2 * (12 * n + 12 + 2))) := by
    rcases U'.eq_empty_or_nonempty with rfl | hne
    · refine ⟨fun _ => false, by simp, ?_⟩
      exact (Synthesis.const false).complexity_le.trans (by omega)
    · let X := { x : BitString n // x ∈ U' }
      let Ω := { y : BitString n // y ∈ U' }
      have : Nonempty Ω := ⟨⟨hne.choose, hne.choose_spec⟩⟩
      have hcardX : Fintype.card X ≤ 2 ^ n :=
        (Fintype.card_subtype_le _).trans (by simp)
      have hcardΩ : Fintype.card Ω = #U' := Fintype.card_coe U'
      have hgood : ∀ x : X,
          2 * Fintype.card Ω ≤
            3 * (univ.filter fun y : Ω => !g₁ x.1 y.1 = a x.1).card := by
        intro ⟨x, hx⟩
        let bad := univ.filter fun y : Ω => g₁ x y.1 = a x
        have hgood_eq : (univ.filter fun y : Ω => !g₁ x y.1 = a x) = univ \ bad := by
          ext y
          simp only [bad, Finset.mem_sdiff, mem_filter, mem_univ, true_and]
          cases g₁ x y.1 <;> cases a x <;> simp
        have hbad_le : bad.card ≤ #{w ∈ U' | decidesAt g₁ g₂ a x w} := by
          have hinj : Set.InjOn Subtype.val (bad : Set Ω) := fun _ _ _ _ h => Subtype.ext h
          have hmaps : Set.MapsTo Subtype.val (bad : Set Ω)
              ({w ∈ U' | decidesAt g₁ g₂ a x w} : Finset (BitString n)) := by
            intro y hy
            have hy' : g₁ x y.1 = a x := (mem_filter.1 (mem_coe.1 hy)).2
            exact mem_coe.2 (mem_filter.2 ⟨y.2, Or.inr hy'⟩)
          exact Finset.card_le_card_of_injOn Subtype.val hmaps hinj
        have hstrict := hres x hx
        rw [hgood_eq, card_univ_sdiff]
        have hleΩ : bad.card ≤ Fintype.card Ω := card_le_univ bad
        omega
      obtain ⟨ω, hω⟩ := Cslib.exists_forall_lt_card_filter_mem hcardX
        (fun x : X => univ.filter fun y : Ω => !g₁ x.1 y.1 = a x.1) hgood
      let R := 6 * n + 6
      let f : Fin (2 * R) → BooleanFunction n := fun i x => !g₁ x (ω i).1
      refine ⟨fun x => threshold (2 * R) (R + 1) fun i => f i x, fun x hx => ?_, ?_⟩
      · have hc : R < (univ.filter fun i : Fin (2 * R) =>
            ω i ∈ univ.filter fun y : Ω => !g₁ x y.1 = a x).card := hω ⟨x, hx⟩
        dsimp only
        rw [threshold_apply, BitString.weight, Bool.eq_iff_iff, decide_eq_true_iff]
        cases hax : a x
        · have he : (univ.filter fun i : Fin (2 * R) => f i x = true) =
              univ \ (univ.filter fun i : Fin (2 * R) =>
                ω i ∈ univ.filter fun y : Ω => !g₁ x y.1 = a x) := by
            ext i; simp [f, hax]
          rw [he, card_univ_sdiff, Fintype.card_fin]
          simp only [Bool.false_eq_true, iff_false, not_le]
          omega
        · have he : (univ.filter fun i : Fin (2 * R) => f i x = true) =
              univ.filter fun i : Fin (2 * R) =>
                ω i ∈ univ.filter fun y : Ω => !g₁ x y.1 = a x := by
            ext i; simp [f, hax]
          rw [he]
          simpa [R] using hc
      · have hf_le (i : Fin (2 * R)) : complexity interpretation (single (f i)) ≤ S + 3 := by
          have h1 : complexity interpretation (single fun x => g₁ x (ω i).1) ≤ S + 2 := by
            have hsub := complexity_substitute_le (appendInputs (ω i).1) G₁
            have heq : (fun x => G₁ (substitute (appendInputs (ω i).1) x)) =
                fun x => g₁ x (ω i).1 := funext fun x => by simp [g₁]
            rw [heq] at hsub
            exact hsub.trans (Nat.add_le_add_right hS₁ 2)
          exact (complexity_not_le _).trans (Nat.add_le_add_right h1 1)
        have hth := complexity_threshold_pi_le_of_le (j := R + 1) f hf_le
        simpa [show 2 * R = 12 * n + 12 by omega] using hth
  obtain ⟨base, hbase_eq, hbase_comp⟩ := hbase
  -- Helper: complexity of the four hardwired functions for a fixed `y : BitString n`
  have hc_g1R (y : BitString n) :
      complexity interpretation (single fun x => g₁ x y) ≤ S + 2 := by
    have hsub := complexity_substitute_le (appendInputs y) G₁
    have heq : (fun x => G₁ (substitute (appendInputs y) x)) = fun x => g₁ x y :=
      funext fun x => by simp [g₁]
    rw [heq] at hsub
    exact hsub.trans (Nat.add_le_add_right hS₁ 2)
  have hc_g2R (y : BitString n) :
      complexity interpretation (single fun x => g₂ x y) ≤ S + 2 := by
    have hsub := complexity_substitute_le (appendInputs y) G₂
    have heq : (fun x => G₂ (substitute (appendInputs y) x)) = fun x => g₂ x y :=
      funext fun x => by simp [g₂]
    rw [heq] at hsub
    exact hsub.trans (Nat.add_le_add_right hS₂ 2)
  have hc_g1L (y : BitString n) :
      complexity interpretation (single fun x => g₁ y x) ≤ S + 2 := by
    have hsub := complexity_substitute_le (prependInputs y) G₁
    have heq : (fun x => G₁ (substitute (prependInputs y) x)) = fun x => g₁ y x :=
      funext fun x => by simp [g₁]
    rw [heq] at hsub
    exact hsub.trans (Nat.add_le_add_right hS₁ 2)
  have hc_g2L (y : BitString n) :
      complexity interpretation (single fun x => g₂ y x) ≤ S + 2 := by
    have hsub := complexity_substitute_le (prependInputs y) G₂
    have heq : (fun x => G₂ (substitute (prependInputs y) x)) = fun x => g₂ y x :=
      funext fun x => by simp [g₂]
    rw [heq] at hsub
    exact hsub.trans (Nat.add_le_add_right hS₂ 2)
  -- For any `y`, define `hit y` and `val y`
  let eqA (h : BooleanFunction n) (b : Bool) : BooleanFunction n := fun x => if b then h x else !h x
  have heqA_true (h : BooleanFunction n) (b : Bool) (x : BitString n) :
      eqA h b x = true ↔ h x = b := by
    dsimp [eqA]; cases b <;> cases h x <;> simp
  let hit (y : BitString n) : BooleanFunction n :=
    fun x => eqA (fun z => g₂ z y) (a y) x || eqA (fun z => g₁ y z) (a y) x
  let val (y : BitString n) : BooleanFunction n :=
    fun x => if eqA (fun z => g₂ z y) (a y) x then !g₁ x y else !g₂ y x
  have hhit_iff (y x : BitString n) : hit y x = true ↔ decidesAt g₁ g₂ a y x := by
    simp [hit, decidesAt, heqA_true]
  have hval_eq (y x : BitString n) (h : hit y x = true) : val y x = a x := by
    dsimp [val]
    by_cases h2 : eqA (fun z => g₂ z y) (a y) x = true
    · rw [ite_eq_left h2]
      have hg2 : g₂ x y = a y := (heqA_true _ _ _).1 h2
      have hne := happrox x y
      cases h1 : g₁ x y <;> cases hax : a x <;> simp_all [g₁, g₂]
    · rw [ite_eq_right h2]
      have h1 : eqA (fun z => g₁ y z) (a y) x = true := by
        simp only [hit, Bool.or_eq_true] at h
        exact h.resolve_left h2
      have hg1 : g₁ y x = a y := (heqA_true _ _ _).1 h1
      have hne := happrox y x
      cases h2' : g₂ y x <;> cases hax : a x <;> simp_all [g₁, g₂]
  have hc_hit (y : BitString n) : complexity interpretation (single (hit y)) ≤ 2 * S + 7 := by
    have h1 : complexity interpretation (single (eqA (fun x => g₂ x y) (a y))) ≤ S + 3 :=
      (complexity_xor_const_le (fun x => g₂ x y) (a y)).trans (Nat.add_le_add_right (hc_g2R y) 1)
    have h2 : complexity interpretation (single (eqA (fun x => g₁ y x) (a y))) ≤ S + 3 :=
      (complexity_xor_const_le (fun x => g₁ y x) (a y)).trans (Nat.add_le_add_right (hc_g1L y) 1)
    have h3 := complexity_or_le (eqA (fun x => g₂ x y) (a y)) (eqA (fun x => g₁ y x) (a y))
    exact h3.trans (by omega)
  have hc_val (y : BitString n) : complexity interpretation (single (val y)) ≤ 4 * S + 16 := by
    have h1 : complexity interpretation (single (eqA (fun x => g₂ x y) (a y))) ≤ S + 3 :=
      (complexity_xor_const_le (fun x => g₂ x y) (a y)).trans (Nat.add_le_add_right (hc_g2R y) 1)
    have h2 : complexity interpretation (single fun x => !g₁ x y) ≤ S + 3 :=
      (complexity_not_le (fun x => g₁ x y)).trans (Nat.add_le_add_right (hc_g1R y) 1)
    have h3 : complexity interpretation (single fun x => !g₂ y x) ≤ S + 3 :=
      (complexity_not_le (fun x => g₂ y x)).trans (Nat.add_le_add_right (hc_g2L y) 1)
    have h4 := complexity_ite_le (eqA (fun x => g₂ x y) (a y))
      (fun x => !g₁ x y) (fun x => !g₂ y x)
    calc complexity interpretation (single (val y))
        ≤ 2 * complexity interpretation (single (eqA (fun x => g₂ x y) (a y))) +
            complexity interpretation (single fun x => !g₁ x y) +
            complexity interpretation (single fun x => !g₂ y x) + 4 := h4
      _ ≤ 2 * (S + 3) + (S + 3) + (S + 3) + 4 :=
          Nat.add_le_add_right
            (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h1) h2) h3) 4
      _ = 4 * S + 16 := by ring
  -- Chain the elimination list on top of `base`
  let chain (l : List (BitString n)) : BooleanFunction n :=
    l.foldr (fun y acc x => if hit y x then val y x else acc x) base
  have hchain_eq : ∀ (l : List (BitString n)) (x : BitString n),
      (x ∈ U' ∨ ∃ y ∈ l, decidesAt g₁ g₂ a y x) → chain l x = a x := by
    intro l
    induction l with
    | nil =>
      intro x hx
      rcases hx with hxU | ⟨_, h, _⟩
      · exact hbase_eq x hxU
      · exact (List.not_mem_nil h).elim
    | cons y rest ih =>
      intro x hx
      dsimp only [chain, List.foldr_cons]
      by_cases hy : hit y x = true
      · rw [ite_eq_left hy]; exact hval_eq y x hy
      · rw [ite_eq_right hy]
        apply ih
        rcases hx with hxU | ⟨z, hz, hzx⟩
        · exact Or.inl hxU
        · rcases List.mem_cons.1 hz with rfl | hz'
          · exact absurd ((hhit_iff z x).2 hzx) hy
          · exact Or.inr ⟨z, hz', hzx⟩
  have hchain_comp : ∀ l : List (BitString n),
      complexity interpretation (single (chain l)) ≤
        complexity interpretation (single base) + l.length * (8 * S + 34) := by
    intro l
    induction l with
    | nil => simp [chain]
    | cons y rest ih =>
      have hstep := complexity_ite_le (hit y) (val y) (chain rest)
      have hhi := hc_hit y
      have hva := hc_val y
      dsimp only [chain, List.foldr_cons]
      simp only [List.length_cons]
      calc complexity interpretation (single fun x => if hit y x then val y x else chain rest x)
          ≤ 2 * complexity interpretation (single (hit y)) +
              complexity interpretation (single (val y)) +
              complexity interpretation (single (chain rest)) + 4 := hstep
        _ ≤ 2 * (2 * S + 7) + (4 * S + 16) +
              (complexity interpretation (single base) + rest.length * (8 * S + 34)) + 4 :=
            Nat.add_le_add_right
              (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hhi) hva) ih) 4
        _ = complexity interpretation (single base) + (rest.length + 1) * (8 * S + 34) := by ring
  have ha_eq : a = chain ys := funext fun x => (hchain_eq ys x (by
    by_cases hx : x ∈ U'
    · exact Or.inl hx
    · exact Or.inr (hcov x (mem_univ x) hx))).symm
  rw [ha_eq]
  have hc1 := hchain_comp ys
  have hc2 : ys.length * (8 * S + 34) ≤ (3 * n + 1) * (8 * S + 34) :=
    Nat.mul_le_mul_right _ hys_len
  nlinarith

end TwoApproxCombinatorics

/-! ### Arithmetic absorption and Theorem `\label{2mctheorem}` -/

private lemma sq_add_one_le_two_pow : ∀ k : ℕ, 6 ≤ k → (k + 1) ^ 2 ≤ 2 ^ k
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, h => by omega
  | 6, _ => by norm_num
  | k + 1, hk => by
    by_cases h6 : 6 ≤ k
    · have ih := sq_add_one_le_two_pow k h6
      calc (k + 1 + 1) ^ 2 ≤ 2 * (k + 1) ^ 2 := by nlinarith
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := (pow_succ' 2 k).symm
    · have : k = 5 := by omega
      subst this; norm_num

private lemma log_add_one_sq_le {X : ℕ} (hX : 64 ≤ X) : (Nat.log 2 X + 1) ^ 2 ≤ X := by
  have hlog6 : 6 ≤ Nat.log 2 X := by
    rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
    norm_num; omega
  exact (sq_add_one_le_two_pow _ hlog6).trans (Nat.pow_log_le_self 2 (by omega))

/-- **Theorem `\label{2mctheorem}`** (`section2.tex:48-51`):
If `t : ℕ → ℕ` is superpolynomial and `A` is infinitely-often lengthwise `2`-approximable in time
`O(t(n))`, then `circuitComplexity A n ≤ t n ^ 2` for infinitely many `n`. -/
theorem theorem_2mctheorem {t : ℕ → ℕ} {A : Set (List Bool)}
    (ht : IsSuperpolynomial t) (hA : IsIOLengthwiseTwoApproximable t A) :
    ∃ᶠ n in atTop, circuitComplexity A n ≤ t n ^ 2 := by
  obtain ⟨f, ⟨c₁, c₂, sFn, hf_comp⟩, hio⟩ := hA
  obtain ⟨C, hC⟩ := exists_complexity_pair_le_mul_log hf_comp
  -- Combine Pippenger–Fischer simulation with `complexity_le_of_twoApprox`
  let K : ℕ := c₁ + c₂ + 6
  let M : ℕ := 40 * C * (c₁ + c₂ + 2) * (K + 1) + 501
  -- Since `t` is superpolynomial, eventually `max 64 ((2 * M * (n + 1)) ^ 2) ≤ t n`
  have hsuper : ∀ᶠ n in atTop, 64 ≤ t n ∧ (2 * M * (n + 1)) ^ 2 ≤ t n ∧ n + 1 ≤ t n := by
    have h4 := ht 4
    filter_upwards [h4, eventually_ge_atTop (4 * M + 64)] with n hn4 hnge
    have h2M : 2 * M * (n + 1) ≤ n ^ 2 := by
      have : n + 1 ≤ 2 * n := by omega
      nlinarith
    have hsq : (2 * M * (n + 1)) ^ 2 ≤ n ^ 4 := by
      calc (2 * M * (n + 1)) ^ 2 ≤ (n ^ 2) ^ 2 := Nat.pow_le_pow_left h2M 2
        _ = n ^ 4 := by ring
    have hn2 : n + 1 ≤ n ^ 2 := by nlinarith
    have hn4_ge : n ^ 2 ≤ n ^ 4 := by
      calc n ^ 2 = n ^ 2 * 1 := by ring
        _ ≤ n ^ 2 * n ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
        _ = n ^ 4 := by ring
    refine ⟨?_, hsq.trans hn4, ?_⟩
    · have : 64 ≤ n ^ 4 := by omega
      omega
    · omega
  refine (hio.and_eventually hsuper).mono fun n ⟨happrox, ht64, htsq, hnt⟩ => ?_
  let T : ℕ := c₁ * t n + c₂
  have hT_bound : ∀ x y : List Bool, x.length = n → y.length = n →
      c₁ * t (max x.length y.length) + c₂ ≤ T := by
    intro x y hx hy
    simp [T, hx, hy]
  obtain ⟨hS₁, hS₂⟩ := hC n T hT_bound
  let G₁ : BooleanFunction (n + n) := fun p =>
    (f (List.ofFn fun i : Fin n => p (Fin.castAdd n i),
        List.ofFn fun i : Fin n => p (Fin.natAdd n i))).1
  let G₂ : BooleanFunction (n + n) := fun p =>
    (f (List.ofFn fun i : Fin n => p (Fin.castAdd n i),
        List.ofFn fun i : Fin n => p (Fin.natAdd n i))).2
  let ALang : Language Bool := A
  have hpair : ∀ x y : BitString n,
      (G₁ (Fin.append x y), G₂ (Fin.append x y)) ≠ (ALang.slice n x, ALang.slice n y) := by
    intro x y hEq
    have h1 : (fun i : Fin n => Fin.append x y (Fin.castAdd n i)) = x :=
      funext fun i => Fin.append_left x y i
    have h2 : (fun i : Fin n => Fin.append x y (Fin.natAdd n i)) = y :=
      funext fun i => Fin.append_right x y i
    have hap := happrox (List.ofFn x) (List.ofFn y) List.length_ofFn List.length_ofFn
    simp only [G₁, G₂, h1, h2, Prod.mk.injEq] at hEq
    have ha1 : ALang.slice n x = true ↔ List.ofFn x ∈ A := by
      simp [ALang, Language.slice]; rfl
    have ha2 : ALang.slice n y = true ↔ List.ofFn y ∈ A := by
      simp [ALang, Language.slice]; rfl
    exact hap ⟨by rw [hEq.1]; exact ha1, by rw [hEq.2]; exact ha2⟩
  have hcc : circuitComplexity A n ≤
      40 * (n + 1) * (C * (T + 1) * (Nat.log 2 (n + T + 2) + 1)) + 500 * (n + 1) ^ 2 :=
    complexity_le_of_twoApprox (ALang.slice n) G₁ G₂ hS₁ hS₂ hpair
  -- Simplify the log and linear factors into `t n ^ 2`
  have hT1 : T + 1 ≤ (c₁ + c₂ + 2) * t n := by
    dsimp [T]; nlinarith
  have harg : n + T + 2 ≤ 2 ^ K * t n := by
    have h2K : K + 1 ≤ 2 ^ K := Nat.succ_le_of_lt Nat.lt_two_pow_self
    have h1 : n + T + 2 ≤ (c₁ + c₂ + 4) * t n := by dsimp [T]; nlinarith
    have h2 : c₁ + c₂ + 4 ≤ 2 ^ K := (show c₁ + c₂ + 4 ≤ K + 1 by dsimp [K]; omega).trans h2K
    exact h1.trans (Nat.mul_le_mul_right _ h2)
  have hlog : Nat.log 2 (n + T + 2) + 1 ≤ (K + 1) * (Nat.log 2 (t n) + 1) := by
    have h1 : Nat.log 2 (n + T + 2) ≤ Nat.log 2 (2 ^ K * t n) := Nat.log_mono_right harg
    have h2 : Nat.log 2 (2 ^ K * t n) = K + Nat.log 2 (t n) := by
      refine (Nat.log_eq_iff (Or.inr ⟨by norm_num, Nat.mul_ne_zero (by positivity) (by omega)⟩)).2
        ⟨?_, ?_⟩
      · conv_lhs => rw [pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))
      · conv_rhs => rw [add_assoc, pow_add]
        exact Nat.mul_lt_mul_of_pos_left
          (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (t n)) (Nat.two_pow_pos K)
    nlinarith
  have hlog_lin : 2 * M * (n + 1) * (Nat.log 2 (t n) + 1) ≤ t n := by
    have hlsq := log_add_one_sq_le ht64
    have hprod : (2 * M * (n + 1) * (Nat.log 2 (t n) + 1)) ^ 2 ≤ (t n) ^ 2 := by
      calc (2 * M * (n + 1) * (Nat.log 2 (t n) + 1)) ^ 2
          = (2 * M * (n + 1)) ^ 2 * (Nat.log 2 (t n) + 1) ^ 2 := by ring
        _ ≤ t n * t n := Nat.mul_le_mul htsq hlsq
        _ = (t n) ^ 2 := by ring
    nlinarith
  have hS_bound : C * (T + 1) * (Nat.log 2 (n + T + 2) + 1) ≤
      C * (c₁ + c₂ + 2) * (K + 1) * t n * (Nat.log 2 (t n) + 1) := by
    calc C * (T + 1) * (Nat.log 2 (n + T + 2) + 1)
        ≤ C * ((c₁ + c₂ + 2) * t n) * ((K + 1) * (Nat.log 2 (t n) + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hT1) hlog
      _ = C * (c₁ + c₂ + 2) * (K + 1) * t n * (Nat.log 2 (t n) + 1) := by ring
  have h40 : 40 * (n + 1) * (C * (T + 1) * (Nat.log 2 (n + T + 2) + 1)) ≤
      40 * C * (c₁ + c₂ + 2) * (K + 1) * (n + 1) * (Nat.log 2 (t n) + 1) * t n := by
    calc 40 * (n + 1) * (C * (T + 1) * (Nat.log 2 (n + T + 2) + 1))
        ≤ 40 * (n + 1) * (C * (c₁ + c₂ + 2) * (K + 1) * t n * (Nat.log 2 (t n) + 1)) :=
          Nat.mul_le_mul_left _ hS_bound
      _ = 40 * C * (c₁ + c₂ + 2) * (K + 1) * (n + 1) * (Nat.log 2 (t n) + 1) * t n := by ring
  have h500 : 500 * (n + 1) ^ 2 ≤ 500 * (n + 1) * t n := by nlinarith
  have hsum : 40 * C * (c₁ + c₂ + 2) * (K + 1) * (n + 1) * (Nat.log 2 (t n) + 1) +
      500 * (n + 1) ≤ M * (n + 1) * (Nat.log 2 (t n) + 1) := by
    have hlog1 : 1 ≤ Nat.log 2 (t n) + 1 := Nat.succ_pos _
    dsimp [M]; nlinarith
  have hfin : 40 * (n + 1) * (C * (T + 1) * (Nat.log 2 (n + T + 2) + 1)) + 500 * (n + 1) ^ 2 ≤
      M * (n + 1) * (Nat.log 2 (t n) + 1) * t n := by
    calc 40 * (n + 1) * (C * (T + 1) * (Nat.log 2 (n + T + 2) + 1)) + 500 * (n + 1) ^ 2
        ≤ 40 * C * (c₁ + c₂ + 2) * (K + 1) * (n + 1) * (Nat.log 2 (t n) + 1) * t n +
          500 * (n + 1) * t n := Nat.add_le_add h40 h500
      _ = (40 * C * (c₁ + c₂ + 2) * (K + 1) * (n + 1) * (Nat.log 2 (t n) + 1) +
          500 * (n + 1)) * t n := by ring
      _ ≤ M * (n + 1) * (Nat.log 2 (t n) + 1) * t n := Nat.mul_le_mul_right _ hsum
  have hfinal : M * (n + 1) * (Nat.log 2 (t n) + 1) * t n ≤ t n ^ 2 := by
    have hle : M * (n + 1) * (Nat.log 2 (t n) + 1) ≤ t n := by
      have hmul : M * (n + 1) * (Nat.log 2 (t n) + 1) ≤
          2 * M * (n + 1) * (Nat.log 2 (t n) + 1) := by
        have : M * (n + 1) * (Nat.log 2 (t n) + 1) ≤ 2 * (M * (n + 1) * (Nat.log 2 (t n) + 1)) :=
          Nat.le_mul_of_pos_left _ (by decide)
        linarith
      exact hmul.trans hlog_lin
    calc M * (n + 1) * (Nat.log 2 (t n) + 1) * t n ≤ t n * t n := Nat.mul_le_mul_right _ hle
      _ = t n ^ 2 := by ring
  exact hcc.trans (hfin.trans hfinal)

end Papers.arxiv_1001_0117
