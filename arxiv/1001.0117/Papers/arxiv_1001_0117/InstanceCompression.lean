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
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Infinitely-often nondeterministic AND-compression (`Theorem fs-bh`)

Proves Theorem `\label{fs-bh}` (`section2.tex:60-66`, Fortnow–Santhanam / Buhrman–Hitchcock):
if the fixed-length AND-tuple language `H = andTupleLang H'` admits an infinitely-often
nondeterministic polynomial-size circuit compression into `L^{\le n}`, then `H' ∈ io-NP/poly`.

## Main results

* `exists_quarter_tupleCover`, `exists_tupleCover_four_pow`: 1/4-halving tuple cover for maps
  into fewer than `4 ^ t` targets.
* `theorem_fs_bh`: Theorem `\label{fs-bh}` (`section2.tex:60-66`).
-/

public section

namespace Papers.arxiv_1001_0117

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean Filter Finset
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1/4-Halving tuple cover -/

section TupleCoverFour

variable {α β : Type*} {t : ℕ}

/-- Elements of `R` appearing in some `t`-tuple of `R` mapped by `F` to `y`. -/
private noncomputable def quarterCover (R : Finset α) (F : (Fin t → α) → β) (y : β) : Finset α :=
  @Finset.filter α (fun a => ∃ g : Fin t → α, (∀ i, g i ∈ R) ∧ a ∈ Set.range g ∧ F g = y)
    (fun _ => Classical.propDecidable _) R

private theorem mem_quarterCover {R : Finset α} {F : (Fin t → α) → β} {y : β} {a : α} :
    a ∈ quarterCover R F y ↔
      a ∈ R ∧ ∃ g : Fin t → α, (∀ i, g i ∈ R) ∧ a ∈ Set.range g ∧ F g = y := by
  classical
  dsimp only [quarterCover]
  exact Finset.mem_filter

private theorem quarterCover_subset (R : Finset α) (F : (Fin t → α) → β) (y : β) :
    quarterCover R F y ⊆ R :=
  fun _ h => (mem_quarterCover.1 h).1

/-- If `F` maps `t`-tuples of a nonempty set `R` into a set `Y` of fewer than `4 ^ t` values, then
some `y ∈ Y` covers at least one quarter of `R`. -/
theorem exists_quarter_tupleCover (R : Finset α) (hR : R.Nonempty) (F : (Fin t → α) → β)
    (Y : Finset β) (hY : #Y < 4 ^ t) (hFY : ∀ g : Fin t → α, (∀ i, g i ∈ R) → F g ∈ Y) :
    ∃ y ∈ Y, ∃ C ⊆ R, #R ≤ 4 * #C ∧
      ∀ a ∈ C, ∃ g : Fin t → α, (∀ i, g i ∈ R) ∧ a ∈ Set.range g ∧ F g = y := by
  classical
  suffices h : ∃ y ∈ Y, #R ≤ 4 * #(quarterCover R F y) by
    obtain ⟨y, hy, hq⟩ := h
    exact ⟨y, hy, quarterCover R F y, quarterCover_subset R F y, hq,
      fun a ha => (mem_quarterCover.1 ha).2⟩
  by_contra hcon
  push Not at hcon
  have hcount : #(Fintype.piFinset fun _ : Fin t => R) ≤
      ∑ y ∈ Y, #(Fintype.piFinset fun _ : Fin t => quarterCover R F y) := by
    calc #(Fintype.piFinset fun _ : Fin t => R)
        ≤ ∑ y ∈ Y, #((Fintype.piFinset fun _ : Fin t => R).filter fun g => F g = y) := by
          rw [← Finset.card_biUnion]
          · refine Finset.card_le_card fun g hg => Finset.mem_biUnion.2
              ⟨F g, hFY g (Fintype.mem_piFinset.1 hg), Finset.mem_filter.2 ⟨hg, rfl⟩⟩
          · intro y _ y' _ hne
            rw [Function.onFun, Finset.disjoint_filter]
            intro g _ h1 h2
            exact hne (h1.symm.trans h2)
      _ ≤ ∑ y ∈ Y, #(Fintype.piFinset fun _ : Fin t => quarterCover R F y) := by
          refine Finset.sum_le_sum fun y _ => Finset.card_le_card fun g hg => ?_
          rw [Finset.mem_filter, Fintype.mem_piFinset] at hg
          rw [Fintype.mem_piFinset]
          exact fun i => mem_quarterCover.2 ⟨hg.1 i, g, hg.1, ⟨i, rfl⟩, hg.2⟩
  simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    at hcount
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hYe : Y = ∅ := Finset.card_eq_zero.1 (by simpa using hY)
    have := hFY (fun i => i.elim0) (fun i => i.elim0)
    simp [hYe] at this
  · have hlt : ∀ y ∈ Y, 4 ^ t * #(quarterCover R F y) ^ t < #R ^ t := fun y hy => by
      rw [← mul_pow]
      exact Nat.pow_lt_pow_left (hcon y hy) ht.ne'
    have h1 : 4 ^ t * #R ^ t ≤ ∑ y ∈ Y, 4 ^ t * #(quarterCover R F y) ^ t := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ hcount
    have hYne : Y.Nonempty := by
      obtain ⟨a, ha⟩ := hR
      exact ⟨_, hFY (fun _ => a) fun _ => ha⟩
    have h2 : ∑ y ∈ Y, 4 ^ t * #(quarterCover R F y) ^ t < ∑ _y ∈ Y, #R ^ t :=
      Finset.sum_lt_sum_of_nonempty hYne hlt
    rw [Finset.sum_const, smul_eq_mul] at h2
    have h3 : #Y * #R ^ t ≤ 4 ^ t * #R ^ t := Nat.mul_le_mul_right _ hY.le
    omega

/-- Iterated 1/4-halving cover: whenever `3 ^ m * #R < 4 ^ m` and `#Y < 4 ^ t`, at most `m`
values of `Y` cover `R`. -/
theorem exists_tupleCover_four_pow (F : (Fin t → α) → β) (Y : Finset β) (hY : #Y < 4 ^ t) :
    ∀ (m : ℕ) (R : Finset α), 3 ^ m * #R < 4 ^ m →
      (∀ g : Fin t → α, (∀ i, g i ∈ R) → F g ∈ Y) →
      ∃ S ⊆ Y, #S ≤ m ∧
        ∀ a ∈ R, ∃ g : Fin t → α, (∀ i, g i ∈ R) ∧ a ∈ Set.range g ∧ F g ∈ S
  | 0, R, hm, _ => by
    have hR0 : R = ∅ := Finset.card_eq_zero.1 (by simpa using hm)
    exact ⟨∅, Finset.empty_subset _, by simp, by simp [hR0]⟩
  | m + 1, R, hm, hFY => by
    classical
    rcases R.eq_empty_or_nonempty with rfl | hR
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    obtain ⟨y, hy, C, hsub, hq, hCcov⟩ := exists_quarter_tupleCover R hR F Y hY hFY
    set R' := R \ C
    have hR'4 : 4 * #R' ≤ 3 * #R := by
      have hcard : #R' = #R - #C := Finset.card_sdiff_of_subset hsub
      have hle : #C ≤ #R := Finset.card_le_card hsub
      omega
    have hm' : 3 ^ m * #R' < 4 ^ m := by
      have hmul : 4 * (3 ^ m * #R') < 4 * 4 ^ m := by
        calc 4 * (3 ^ m * #R') = 3 ^ m * (4 * #R') := by ring
          _ ≤ 3 ^ m * (3 * #R) := Nat.mul_le_mul_left _ hR'4
          _ = 3 ^ (m + 1) * #R := by rw [pow_succ]; ring
          _ < 4 ^ (m + 1) := hm
          _ = 4 * 4 ^ m := by rw [pow_succ']
      omega
    obtain ⟨S', hS'Y, hS'card, hS'cov⟩ :=
      exists_tupleCover_four_pow F Y hY m R' hm' fun g hg =>
        hFY g fun i => (Finset.mem_sdiff.1 (hg i)).1
    refine ⟨insert y S', Finset.insert_subset hy hS'Y,
      (Finset.card_insert_le _ _).trans (by omega), fun a ha => ?_⟩
    by_cases hac : a ∈ C
    · obtain ⟨g, hg, hag, hgy⟩ := hCcov a hac
      exact ⟨g, hg, hag, hgy ▸ Finset.mem_insert_self _ _⟩
    · obtain ⟨g, hg, hag, hgS⟩ := hS'cov a (Finset.mem_sdiff.2 ⟨ha, hac⟩)
      exact ⟨g, fun i => (Finset.mem_sdiff.1 (hg i)).1, hag, Finset.mem_insert_of_mem hgS⟩

private theorem three_pow_mul_two_pow_lt_four_pow (n : ℕ) :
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

end TupleCoverFour

/-! ### Decoding circuit advice for `Theorem fs-bh` -/

/-- Decode a natural number (from `Op.toNat`) into a De Morgan gate operation. -/
private def natToOp (k : ℕ) : Boolean.Op :=
  if k = 0 then .const false
  else if k = 1 then .const true
  else if k = 2 then .not
  else if k = 3 then .and
  else .or

private theorem natToOp_toNat (op : Boolean.Op) : natToOp op.toNat = op := by
  cases op with
  | const b => cases b <;> rfl
  | not => rfl
  | and => rfl
  | or => rfl

private theorem computableInPolyTime_natToOp :
    ComputableInPolyTime natToOp encUnary Boolean.encOp := by
  unfold natToOp
  refine ite_decide (decide_eq' id' (const 0)) (const (Boolean.Op.const false)) ?_
  refine ite_decide (decide_eq' id' (const 1)) (const (Boolean.Op.const true)) ?_
  refine ite_decide (decide_eq' id' (const 2)) (const Boolean.Op.not) ?_
  exact ite_decide (decide_eq' id' (const 3)) (const Boolean.Op.and) (const Boolean.Op.or)

private abbrev RawCode : Type := List (ℕ × List ℕ) × List ℕ

private abbrev encRawCode : RawCode ↪ List Bool :=
  encPair (encList (encPair encUnary (encList encNat))) (encList encNat)

private def rawCodeOfCode (code : CircuitCode) : RawCode :=
  (code.1.map fun g => (g.1.toNat, g.2), code.2)

private def codeOfRawCode (raw : RawCode) : CircuitCode :=
  (raw.1.map fun g => (natToOp g.1, g.2), raw.2)

private theorem codeOfRawCode_rawCodeOfCode (code : CircuitCode) :
    codeOfRawCode (rawCodeOfCode code) = code := by
  rcases code with ⟨gates, outs⟩
  simp only [codeOfRawCode, rawCodeOfCode, List.map_map, Prod.mk.injEq, and_true]
  conv_rhs => rw [← List.map_id gates]
  refine List.map_congr_left fun g _ => ?_
  simp [natToOp_toNat]

private theorem encRawCode_rawCodeOfCode (code : CircuitCode) :
    encRawCode (rawCodeOfCode code) = Boolean.encCode code := by
  rcases code with ⟨gates, outs⟩
  simp only [encRawCode, rawCodeOfCode, Boolean.encCode, Circuit.encCode, encPair_apply]
  congr 1
  congr 1
  induction gates with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, encList_cons, ih]
    rfl

private theorem computableInPolyTime_codeOfRawCode :
    ComputableInPolyTime codeOfRawCode encRawCode Boolean.encCode := by
  unfold codeOfRawCode Boolean.encCode Circuit.encCode
  have hgate : ComputableInPolyTime (fun g : ℕ × List ℕ => (natToOp g.1, g.2))
      (encPair encUnary (encList encNat)) Boolean.encGate :=
    (computableInPolyTime_natToOp.comp (fst _ _)).prod (snd _ _)
  exact (ComputableInPolyTime.map hgate |>.comp (fst _ _)).prod (snd _ _)

private def rawAdviceDecoder : Decoder (encPair encRawCode (encList encBits)) :=
  Decoder.pair
    (Decoder.pair (Decoder.list (Decoder.pair Decoder.unary (Decoder.list Decoder.nat)))
      (Decoder.list Decoder.nat))
    (Decoder.list Decoder.bits)

private theorem ofFn_ofList_eq {n : ℕ} {w : List Bool} (h : w.length = n) :
    List.ofFn (BitString.ofList n w) = w := by
  rw [BitString.ofFn_ofList_eq_take]
  simp [h]

/-- Flatten `n` bit strings of length `n` into a `BitString (n * n)`. -/
private def flattenTuple {n : ℕ} (g : Fin n → BitString n) : BitString (n * n) :=
  fun k => g ⟨k.val / n, Nat.div_lt_of_lt_mul k.isLt⟩
    ⟨k.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 k)⟩

private theorem getElem?_flatten_ofFn {n : ℕ} :
    ∀ (m : ℕ) (f : Fin m → BitString n) (j : ℕ) (hj : j < m * n),
      ((List.ofFn fun i => List.ofFn (f i)).flatten)[j]? =
        some (f ⟨j / n, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)⟩
          ⟨j % n, Nat.mod_lt j (Nat.pos_of_ne_zero fun h => by subst h; simp at hj)⟩)
  | 0, _, _, hj => by simp at hj
  | m + 1, f, j, hj => by
    have hn : 0 < n := Nat.pos_of_ne_zero fun h => by subst h; simp at hj
    rw [List.ofFn_succ, List.flatten_cons]
    by_cases hjn : j < n
    · rw [List.getElem?_append_left (by simp [hjn]),
        List.getElem?_eq_getElem (by simp [hjn]), List.getElem_ofFn]
      congr 1; congr 1 <;> apply Fin.ext
      · exact (Nat.div_eq_of_lt hjn).symm
      · exact (Nat.mod_eq_of_lt hjn).symm
    · rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_ofFn]
      have hj' : j - n < m * n := by rw [Nat.succ_mul] at hj; omega
      rw [getElem?_flatten_ofFn m (fun i => f i.succ) (j - n) hj']
      congr 1; congr 1 <;> apply Fin.ext
      · simp only [Fin.val_succ]
        have hsub : j = (j - n) + n := by omega
        conv_rhs => rw [hsub, Nat.add_div_right _ hn]
      · dsimp only
        have hsub : j = (j - n) + n := by omega
        conv_rhs => rw [hsub, Nat.add_mod_right]

private theorem ofFn_flattenTuple {n : ℕ} (g : Fin n → BitString n) :
    List.ofFn (flattenTuple g) = (List.ofFn fun i => List.ofFn (g i)).flatten := by
  have hlen : ((List.ofFn fun i => List.ofFn (g i)).flatten).length = n * n := by
    simp [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  refine List.ext_getElem? fun k => ?_
  by_cases hk : k < n * n
  · rw [List.getElem?_eq_getElem (by simpa using hk), List.getElem_ofFn,
      getElem?_flatten_ofFn n g k hk]
    rfl
  · rw [List.getElem?_eq_none (by simpa using hk), List.getElem?_eq_none (by omega)]

private theorem drop_take_flattenTuple {n : ℕ} (g : Fin n → BitString n) {i : ℕ} (hi : i < n) :
    ((List.ofFn (flattenTuple g)).drop (i * n)).take n = List.ofFn (g ⟨i, hi⟩) := by
  have hn : 0 < n := by omega
  have hsub : i * n + n ≤ n * n := by
    have := Nat.mul_le_mul_right n hi
    rw [Nat.succ_mul] at this
    exact this
  refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
  rw [List.length_ofFn] at hj2
  rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
  simp only [flattenTuple]
  congr 1 <;> apply Fin.ext <;> dsimp only
  · rw [mul_comm i n, Nat.mul_add_div hn, Nat.div_eq_of_lt hj2, add_zero]
  · rw [mul_comm i n, Nat.mul_add_mod, Nat.mod_eq_of_lt hj2]

private theorem flattenTuple_mem_andTupleLang {H' : Set (List Bool)} {n : ℕ}
    {g : Fin n → BitString n} (hg : ∀ i, List.ofFn (g i) ∈ H') :
    List.ofFn (flattenTuple g) ∈ andTupleLang H' :=
  ⟨n, List.length_ofFn, fun i hi => by rw [drop_take_flattenTuple g hi]; exact hg ⟨i, hi⟩⟩

private theorem drop_take_mem_of_flatten {n : ℕ} {xs : List (List Bool)}
    (hlen : xs.length = n) (heach : ∀ w ∈ xs, w.length = n) {i : ℕ} (hi : i < n) :
    (xs.flatten.drop (i * n)).take n = xs[i]'(hlen ▸ hi) := by
  have hflat : xs.flatten = List.ofFn (flattenTuple fun j : Fin n =>
      BitString.ofList n (xs[j.val]'(hlen ▸ j.isLt))) := by
    rw [ofFn_flattenTuple]
    congr 1
    refine List.ext_getElem (by simp [hlen]) fun j hj1 hj2 => ?_
    rw [List.getElem_ofFn]
    exact (ofFn_ofList_eq (heach _ (List.getElem_mem _))).symm
  rw [hflat, drop_take_flattenTuple _ hi]
  exact ofFn_ofList_eq (heach _ (List.getElem_mem _))

private theorem flatten_mem_andTupleLang_iff {H' : Set (List Bool)} {n : ℕ} {xs : List (List Bool)}
    (hlen : xs.length = n) (heach : ∀ w ∈ xs, w.length = n) :
    xs.flatten ∈ andTupleLang H' ↔ ∀ w ∈ xs, w ∈ H' := by
  have hflen : xs.flatten.length = n * n := by
    rw [List.length_flatten, List.map_congr_left (fun w hw => heach w hw), List.map_const',
      List.sum_replicate, hlen, smul_eq_mul]
  constructor
  · rintro ⟨m, hm, hall⟩ w hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have hmn : m = n := by
      have : m * m = n * n := hm.symm.trans hflen
      nlinarith
    subst hmn
    have hi' : i < m := hlen ▸ hi
    have hdt := drop_take_mem_of_flatten hlen heach hi'
    rw [← hdt]
    exact hall i hi'
  · intro hall
    refine ⟨n, hflen, fun i hi => ?_⟩
    rw [drop_take_mem_of_flatten hlen heach hi]
    exact hall _ (List.getElem_mem _)

/-! ### Theorem `fs-bh` (`section2.tex:60-66`) -/

/-- **Theorem `\label{fs-bh}`** (`section2.tex:60-66`, Fortnow–Santhanam / Buhrman–Hitchcock):
if the fixed-length AND-tuple language `H = andTupleLang H'` has an infinitely-often
nondeterministic polynomial-size circuit compression into `L^{\le n}` (output decoded via
`unframe`), then `H' ∈ io-NP/poly`. -/
theorem theorem_fs_bh (H' L : Set (List Bool)) (p : Polynomial ℕ) (outLen : ℕ → ℕ)
    (hout : PolynomiallyBounded outLen)
    (C : ∀ n, Circuit signature (n * n + p.eval n) (outLen n))
    (hCsize : PolynomiallyBounded fun n => (C n).size)
    (hinf : ∃ᶠ n in atTop, ∀ x : BitString (n * n),
      List.ofFn x ∈ andTupleLang H' ↔
        ∃ y : BitString (p.eval n),
          let w := unframe (List.ofFn ((C n).eval interpretation (Fin.append x y)))
          w.length ≤ n ∧ w ∈ L) :
    H' ∈ InfinitelyOften (NPPoly encBits) := by
  classical
  -- Good lengths `n ≥ 1` where the compression holds
  let Good (n : ℕ) : Prop :=
    1 ≤ n ∧ ∀ x : BitString (n * n),
      List.ofFn x ∈ andTupleLang H' ↔
        ∃ y : BitString (p.eval n),
          let w := unframe (List.ofFn ((C n).eval interpretation (Fin.append x y)))
          w.length ≤ n ∧ w ∈ L
  have hGood_io : ∃ᶠ n in atTop, Good n :=
    hinf.and_eventually (eventually_ge_atTop 1) |>.mono fun _ ⟨h1, h2⟩ => ⟨h2, h1⟩
  -- At each good length `n`, construct a small cover `S n ⊆ L^{≤ n}` of `H' ∩ {0,1}^n`
  have hcover : ∀ n, Good n →
      ∃ S : Finset (List Bool), #S ≤ 3 * n + 1 ∧ (∀ w ∈ S, w.length ≤ n ∧ w ∈ L) ∧
        (∀ a : BitString n, List.ofFn a ∈ H' →
          ∃ g : Fin n → BitString n, (∀ i, List.ofFn (g i) ∈ H') ∧ a ∈ Set.range g ∧
            ∃ y : BitString (p.eval n),
              unframe (List.ofFn ((C n).eval interpretation
                (Fin.append (flattenTuple g) y))) ∈ S) := by
    intro n ⟨hn1, hcomp⟩
    let R : Finset (BitString n) := univ.filter fun a => List.ofFn a ∈ H'
    let Y : Finset (List Bool) := (BitString.shortWords n).filter fun w => w ∈ L
    have hYcard : #Y < 4 ^ n := by
      have h1 : #Y ≤ #(BitString.shortWords n) := card_filter_le _ _
      have h2 : #(BitString.shortWords n) < 2 ^ (n + 1) := BitString.card_shortWords_lt n
      have h3 : 2 ^ (n + 1) ≤ 4 ^ n := by
        rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hRcard : 3 ^ (3 * n + 1) * #R < 4 ^ (3 * n + 1) := by
      have hle : #R ≤ 2 ^ n := (card_le_univ R).trans_eq BitString.card
      exact (Nat.mul_le_mul_left _ hle).trans_lt (three_pow_mul_two_pow_lt_four_pow n)
    -- For each tuple `g` in `R`, choose a witness `y` compressing `flattenTuple g` into `Y`
    have hexY : ∀ g : Fin n → BitString n, (∀ i, g i ∈ R) →
        ∃ y : BitString (p.eval n),
          unframe (List.ofFn ((C n).eval interpretation (Fin.append (flattenTuple g) y))) ∈ Y := by
      intro g hg
      have hmem : List.ofFn (flattenTuple g) ∈ andTupleLang H' :=
        flattenTuple_mem_andTupleLang fun i => (mem_filter.1 (hg i)).2
      obtain ⟨y, hy_len, hy_L⟩ := (hcomp (flattenTuple g)).1 hmem
      exact ⟨y, mem_filter.2 ⟨BitString.mem_shortWords.2 hy_len, hy_L⟩⟩
    let pickY (g : Fin n → BitString n) : BitString (p.eval n) :=
      if h : ∀ i, g i ∈ R then (hexY g h).choose else fun _ => false
    let F (g : Fin n → BitString n) : List Bool :=
      unframe (List.ofFn ((C n).eval interpretation (Fin.append (flattenTuple g) (pickY g))))
    have hFY : ∀ g : Fin n → BitString n, (∀ i, g i ∈ R) → F g ∈ Y := by
      intro g hg
      simp only [F, pickY, dite_eq_left hg]
      exact (hexY g hg).choose_spec
    obtain ⟨S, hSY, hScard, hScov⟩ :=
      exists_tupleCover_four_pow F Y hYcard (3 * n + 1) R hRcard hFY
    refine ⟨S, hScard, fun w hw => ?_, fun a ha => ?_⟩
    · have hwY := mem_filter.1 (hSY hw)
      exact ⟨BitString.mem_shortWords.1 hwY.1, hwY.2⟩
    · obtain ⟨g, hg, hag, hFgS⟩ := hScov a (mem_filter.2 ⟨mem_univ _, ha⟩)
      exact ⟨g, fun i => (mem_filter.1 (hg i)).2, hag, pickY g, hFgS⟩
  -- Build advice family encoding `(rawCodeOfCode (C n).code, S.toList)` on good lengths
  let covSet (n : ℕ) : Finset (List Bool) :=
    if h : Good n then (hcover n h).choose else ∅
  let adv : ℕ → List Bool := fun n =>
    if Good n then
      encPair encRawCode (encList encBits) (rawCodeOfCode (C n).code, (covSet n).toList)
    else []
  -- Advice length is polynomially bounded
  have hadv_poly : PolynomiallyBounded (fun n => (adv n).length) := by
    have hCpoly : PolynomiallyBounded fun n =>
        2 * (C n).size * (23 + 8 * (n * n + p.eval n + (C n).size)) + 1 +
          outLen n * (2 * (n * n + p.eval n + (C n).size) + 1) := by
      have : PolynomiallyBounded fun n => (C n).size := hCsize
      have : PolynomiallyBounded outLen := hout
      fun_prop
    refine PolynomiallyBounded.mono_of_le
      (g := fun n =>
        2 * (2 * (C n).size * (23 + 8 * (n * n + p.eval n + (C n).size)) + 1 +
          outLen n * (2 * (n * n + p.eval n + (C n).size) + 1)) + 1 +
        (3 * n + 1) * (2 * n + 1)) (by fun_prop) fun n => ?_
    simp only [adv]
    split_ifs with hgood
    · rw [length_encPair]
      dsimp only
      rw [encRawCode_rawCodeOfCode]
      have hcode := length_encCode_le (C n)
      have hspec := (hcover n hgood).choose_spec
      have hSlen : (encList encBits (covSet n).toList).length ≤ (3 * n + 1) * (2 * n + 1) := by
        rw [length_encList]
        have hsum := List.sum_le_length_nsmul
          ((covSet n).toList.map fun w => 2 * (encBits w).length + 1) (2 * n + 1) (by
            simp only [List.mem_map, Finset.mem_toList]
            rintro _ ⟨w, hw, rfl⟩
            have hwn : w.length ≤ n := by
              simp only [covSet, dite_eq_left hgood] at hw
              exact (hspec.2.1 w hw).1
            simp only [encBits_apply]
            omega)
        rw [List.length_map, Finset.length_toList, smul_eq_mul] at hsum
        have hcard : #(covSet n) ≤ 3 * n + 1 := by
          simp only [covSet, dite_eq_left hgood]
          exact hspec.1
        exact hsum.trans (Nat.mul_le_mul_right _ hcard)
      omega
    · simp
  -- Define the NP witness verifier on `(adv, x)` with witness `(xs, y)`
  let check : (List Bool × List Bool) × (List (List Bool) × List Bool) → Bool := fun q =>
    let rawAdv := rawAdviceDecoder.decode q.1.1
    let code := codeOfRawCode rawAdv.1
    let S := rawAdv.2
    let x := q.1.2
    let xs := q.2.1
    let y := q.2.2
    decide (xs.length = x.length) &&
      xs.all (fun w => decide (w.length = x.length)) &&
      decide (x ∈ xs) &&
      decide (y.length = p.eval x.length) &&
      decide (unframe (evalCircuitOutputs code (xs.flatten ++ y)) ∈ S)
  have hcheck : ComputableInPolyTime check
      (encPair (encPair encBits encBits) (encPair (encList encBits) encBits)) encBool := by
    let encIn := encPair (encPair encBits encBits) (encPair (encList encBits) encBits)
    have hadvIn : ComputableInPolyTime (fun q : (List Bool × List Bool) ×
        (List (List Bool) × List Bool) => q.1.1) encIn encBits := (fst _ _).fst'
    have hxIn : ComputableInPolyTime (fun q : (List Bool × List Bool) ×
        (List (List Bool) × List Bool) => q.1.2) encIn encBits := (fst _ _).snd'
    have hxsIn : ComputableInPolyTime (fun q : (List Bool × List Bool) ×
        (List (List Bool) × List Bool) => q.2.1) encIn (encList encBits) := (snd _ _).fst'
    have hyIn : ComputableInPolyTime (fun q : (List Bool × List Bool) ×
        (List (List Bool) × List Bool) => q.2.2) encIn encBits := (snd _ _).snd'
    have hraw : ComputableInPolyTime (fun q => rawAdviceDecoder.decode q.1.1) encIn
        (encPair encRawCode (encList encBits)) :=
      rawAdviceDecoder.computableInPolyTime.comp hadvIn
    have hcode : ComputableInPolyTime (fun q => codeOfRawCode (rawAdviceDecoder.decode q.1.1).1)
        encIn Boolean.encCode :=
      computableInPolyTime_codeOfRawCode.comp hraw.fst'
    have hS : ComputableInPolyTime (fun q => (rawAdviceDecoder.decode q.1.1).2)
        encIn (encList encBits) := hraw.snd'
    have hflat : ComputableInPolyTime (fun q : (List Bool × List Bool) ×
        (List (List Bool) × List Bool) => q.2.1.flatten ++ q.2.2) encIn encBits := by
      have hfl : ComputableInPolyTime (fun q : (List Bool × List Bool) ×
          (List (List Bool) × List Bool) => q.2.1.flatten) encIn encBits := by
        simpa [Function.comp_def, List.map_id] using
          ComputableInPolyTime.listToBits.comp ((ComputableInPolyTime.flatten encBool).comp
            ((ComputableInPolyTime.map ComputableInPolyTime.bitsToList).comp hxsIn))
      exact bitsAppend hfl hyIn
    have heval : ComputableInPolyTime (fun q =>
        unframe (evalCircuitOutputs (codeOfRawCode (rawAdviceDecoder.decode q.1.1).1)
          (q.2.1.flatten ++ q.2.2))) encIn encBits :=
      ComputableInPolyTime.unframe.comp (computableInPolyTime_evalCircuitOutputs hcode hflat)
    have h1 : ComputableInPolyTime (fun q : (List Bool × List Bool) ×
        (List (List Bool) × List Bool) => decide (q.2.1.length = q.1.2.length)) encIn encBool :=
      decide_eq' ((length_list encBits).comp hxsIn) (length_bits.comp hxIn)
    have h2 : ComputableInPolyTime (fun q : (List Bool × List Bool) ×
        (List (List Bool) × List Bool) =>
          q.2.1.all fun w => decide (w.length = q.1.2.length)) encIn encBool := by
      refine allWithInput hxsIn ?_
      exact decide_eq' (length_bits.comp (snd _ _))
        (length_bits.comp (hxIn.comp (fst _ _)))
    have h3 : ComputableInPolyTime (fun q : (List Bool × List Bool) ×
        (List (List Bool) × List Bool) => decide (q.1.2 ∈ q.2.1)) encIn encBool :=
      decide_mem hxsIn hxIn
    have h4 : ComputableInPolyTime (fun q : (List Bool × List Bool) ×
        (List (List Bool) × List Bool) => decide (q.2.2.length = p.eval q.1.2.length))
        encIn encBool :=
      decide_eq' (length_bits.comp hyIn) ((unary_eval p).comp (length_bits.comp hxIn))
    have h5 : ComputableInPolyTime (fun q =>
        decide (unframe (evalCircuitOutputs (codeOfRawCode (rawAdviceDecoder.decode q.1.1).1)
          (q.2.1.flatten ++ q.2.2)) ∈ (rawAdviceDecoder.decode q.1.1).2)) encIn encBool :=
      decide_mem hS heval
    exact bool_and' (bool_and' (bool_and' (bool_and' h1 h2) h3) h4) h5
  -- Witness size polynomial bound
  let Q : Polynomial ℕ :=
    Polynomial.C 2 * (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) + 1 + p
  let Bpair : Set (List Bool × List Bool) :=
    {px | ∃ w : List (List Bool) × List Bool, check (px, w) = true}
  have hBpair_NP : Bpair ∈ NP (encPair encBits encBits) := by
    refine mem_NP_of_witness (p := Q) (R := fun px w => check (px, w) = true)
      (Decoder.pair (Decoder.list Decoder.bits) Decoder.bits) hcheck
      (fun _ _ => Iff.rfl) fun px w hw => ⟨w, hw, ?_⟩
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
    obtain ⟨⟨⟨⟨hxslen, hxseach⟩, -⟩, hylen⟩, -⟩ := hw
    have hlen_xs : (encList encBits w.1).length ≤ px.2.length * (2 * px.2.length + 1) := by
      rw [length_encList]
      have hsum := List.sum_le_length_nsmul (w.1.map fun u => 2 * (encBits u).length + 1)
        (2 * px.2.length + 1) (by
          simp only [List.mem_map]
          rintro _ ⟨u, hu, rfl⟩
          simp only [encBits_apply, hxseach u hu, le_rfl])
      rw [List.length_map, hxslen, smul_eq_mul] at hsum
      exact hsum
    have hpx_le : px.2.length ≤ (encPair encBits encBits px).length := by
      simp
    have hpair_len : (encPair (encList encBits) encBits w).length ≤ Q.eval px.2.length := by
      rw [length_encPair]
      simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, encBits_apply, hylen]
      omega
    exact hpair_len.trans (Q.eval_mono hpx_le)
  -- Define `B ∈ NPPoly encBits` and verify `B_n = H'_n` on every good length `n`
  let B : Set (List Bool) := {x | (adv x.length, x) ∈ Bpair}
  have hB_mem : B ∈ NPPoly encBits := ⟨adv, hadv_poly, Bpair, hBpair_NP, fun _ => Iff.rfl⟩
  refine ⟨B, hB_mem, hGood_io.mono fun n hgood x hxlen => ?_⟩
  subst hxlen
  change x ∈ H' ↔ (adv x.length, x) ∈ Bpair
  have hadv_eq : adv x.length =
      encPair encRawCode (encList encBits)
        (rawCodeOfCode (C x.length).code, (covSet x.length).toList) := by
    simp only [adv, ite_eq_left hgood]
  have hdec : rawAdviceDecoder.decode (adv x.length) =
      (rawCodeOfCode (C x.length).code, (covSet x.length).toList) := by
    rw [hadv_eq, rawAdviceDecoder.decode_enc]
  have hcov_spec := (hcover x.length hgood).choose_spec
  have hcov_eq : covSet x.length = (hcover x.length hgood).choose := by
    simp only [covSet, dite_eq_left hgood]
  simp only [Bpair, Set.mem_ofPred_eq, check, hdec, codeOfRawCode_rawCodeOfCode,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Finset.mem_toList, hcov_eq]
  constructor
  · intro hxH'
    let a : BitString x.length := BitString.ofList x.length x
    have ha : List.ofFn a = x := ofFn_ofList_eq rfl
    obtain ⟨g, hgH', ⟨i0, hi0⟩, y, hyS⟩ := hcov_spec.2.2 a (ha.symm ▸ hxH')
    let xs : List (List Bool) := List.ofFn fun i => List.ofFn (g i)
    refine ⟨(xs, List.ofFn y), ⟨⟨⟨⟨by simp [xs], ?_⟩, ?_⟩, by simp⟩, ?_⟩⟩
    · intro w hw
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hw
      exact List.length_ofFn
    · exact List.mem_ofFn.2 ⟨i0, (congrArg List.ofFn hi0).trans ha⟩
    · have hflat : xs.flatten ++ List.ofFn y = List.ofFn (Fin.append (flattenTuple g) y) := by
        rw [← ofFn_flattenTuple, List.ofFn_fin_append]
      rw [hflat, evalCircuitOutputs_code]
      exact hyS
  · rintro ⟨⟨xs, y⟩, ⟨⟨⟨⟨hxslen, hxseach⟩, hxmem⟩, hylen⟩, hevalS⟩⟩
    have hfl : xs.flatten.length = x.length * x.length := by
      rw [List.length_flatten, List.map_congr_left (fun w hw => hxseach w hw), List.map_const',
        List.sum_replicate, hxslen, smul_eq_mul]
    let xFlat : BitString (x.length * x.length) := BitString.ofList (x.length * x.length) xs.flatten
    let yVec : BitString (p.eval x.length) := BitString.ofList (p.eval x.length) y
    have hxFlat : List.ofFn xFlat = xs.flatten := ofFn_ofList_eq hfl
    have hyVec : List.ofFn yVec = y := ofFn_ofList_eq hylen
    have happ : xs.flatten ++ y = List.ofFn (Fin.append xFlat yVec) := by
      rw [List.ofFn_fin_append, hxFlat, hyVec]
    rw [happ, evalCircuitOutputs_code] at hevalS
    have hwSpec := hcov_spec.2.1 _ hevalS
    have htuple : List.ofFn xFlat ∈ andTupleLang H' := (hgood.2 xFlat).2 ⟨yVec, hwSpec⟩
    rw [hxFlat, flatten_mem_andTupleLang_iff hxslen hxseach] at htuple
    exact htuple x hxmem

end Papers.arxiv_1001_0117
