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

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.FunctionTime
public import CslibFrontier.Computability.Complexity.Classes.NP.Advice
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.Reduction.Turing
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

/-!
# Core definitions for `arXiv:1001.0117`

Shared complexity-theoretic definitions, hypotheses, reduction notions, cryptographic security
notions, and tally encodings for Xiaoyang Gu, John M. Hitchcock, and A. Pavan, *Collapsing and
Separating Completeness Notions under Average-Case and Worst-Case Hypotheses* (STACS 2010,
`arXiv:1001.0117`).

All definitions are built directly on canonical `CslibFrontier` carriers (`Language Bool`,
`Cslib.Complexity.{P, NP, coNP, DTIME, NTIME, FTIME, E, NPPoly, NPComplete, coNPComplete,
NPTuringComplete}`, `Cslib.Circuits.{Circuit, complexity, single}`, and
`Cslib.Circuits.Boolean.interpretation`).

## Main definitions

* `circuitComplexity`, `InfinitelyOften`, `IsSuperpolynomial`.
* `LengthIncreasing`, `PolyBoundedFn`, `PPolyComputableFn`, `QPComputableFn`,
  `PPolyLIReducible`, `QPLIReducible`, `NPCompleteViaPPolyLI`, `coNPCompleteViaPPolyLI`,
  `NPCompleteViaQPLI`.
* `TwoApproximatesAt`, `IsTwoApproximable`, `IsIOLengthwiseTwoApproximable`.
* `andTupleLang`: the fixed-length AND-tuple language `H` associated with a language `H'`.
* `IsCircuitSecureAt`, `IsCircuitSecure`, `IsSecureOneWayPermutation`, `IsPRGFamily`,
  `IsSparselyManyOne`.
* `Hypothesis1`, `Hypothesis2`, `Hypothesis3`.
* `EEE`, `NEEE`, `coNEEE`, `IsLogAdvice`, `IsEEEComputablePair`, `EEELog`.
* `towerTwo`, `lexVal`, `rankOfBits`, `bitsOfRank`, `tallySet`, `tallyBlock`, `tallyEncode`,
  `tauIndex`.
-/

public section

namespace Papers.arxiv_1001_0117

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean Filter Finset
open Turing.MultiTapeTM

/-! ### Circuit complexity, infinitely-often classes, and growth rates -/

/-- Minimum De Morgan circuit size computing the length-`n` slice `A_n` of a binary language `A`
(`CC(A_n)` in Section 2). -/
@[expose] noncomputable def circuitComplexity (A : Language Bool) (n : ℕ) : ℕ :=
  complexity interpretation (single (A.slice n))

/-- Transfer a De Morgan complexity upper bound across equal binary languages. -/
theorem circuitComplexity_le_of_eq {L₁ L₂ : Language Bool} (h : L₁ = L₂) {n k : ℕ}
    (hk : complexity interpretation (single (L₂.slice n)) ≤ k) :
    circuitComplexity L₁ n ≤ k :=
  h ▸ hk

/-- The infinitely-often closure `io-C` of a class `C` of binary languages: `A ∈ io-C` iff there is
`B ∈ C` whose length-`n` slice equals `A_n` for infinitely many `n` (Section 2). -/
@[expose] def InfinitelyOften (C : Set (Set (List Bool))) : Set (Set (List Bool)) :=
  {A | ∃ B ∈ C, ∃ᶠ n in atTop, ∀ x : List Bool, x.length = n → (x ∈ A ↔ x ∈ B)}

/-- A time bound `t : ℕ → ℕ` is superpolynomial if it eventually dominates every monomial `n ^ d`.
-/
@[expose] def IsSuperpolynomial (t : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∀ᶠ n in atTop, n ^ d ≤ t n

/-! ### Function classes and length-increasing reductions -/

/-- A string function is length-increasing if `|f(x)| > |x|` for every `x`. -/
@[expose] def LengthIncreasing (f : List Bool → List Bool) : Prop :=
  ∀ x : List Bool, x.length < (f x).length

/-- A string function is polynomially bounded if there is a polynomial `p` with `|f(x)| ≤ p(|x|)`
for all `x` (Section 4). -/
@[expose] def PolyBoundedFn (f : List Bool → List Bool) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x : List Bool, (f x).length ≤ p.eval x.length

/-- A string function is `P/poly`-computable if there is a polynomially bounded advice family
`adv : ℕ → List Bool` and a polynomial-time function `g` computing `f(x) = g(adv(|x|), x)`. -/
@[expose] def PPolyComputableFn (f : List Bool → List Bool) : Prop :=
  ∃ adv : ℕ → List Bool, PolynomiallyBounded (fun n => (adv n).length) ∧
    ∃ g : List Bool × List Bool → List Bool,
      ComputableInPolyTime g (encPair encBits encBits) encBits ∧
      ∀ x : List Bool, f x = g (adv x.length, x)

/-- A string function is quasipolynomial-time (`QP`) computable if it is computed in deterministic
time `O(2 ^ (⌊log₂(n + 2)⌋ ^ c))` for some constant `c` (Section 2). -/
@[expose] def QPComputableFn (f : List Bool → List Bool) : Prop :=
  ∃ c : ℕ, f ∈ FTIME encBits encBits (fun n => 2 ^ (Nat.log 2 (n + 2)) ^ c)

/-- `A` reduces to `B` via a `P/poly`-computable, length-increasing many-one reduction. -/
@[expose] def PPolyLIReducible (A B : Set (List Bool)) : Prop :=
  ∃ f : List Bool → List Bool, PPolyComputableFn f ∧ LengthIncreasing f ∧ ∀ x, x ∈ A ↔ f x ∈ B

/-- `A` reduces to `B` via a quasipolynomial-time, polynomially bounded, length-increasing
many-one reduction (Section 4). -/
@[expose] def QPLIReducible (A B : Set (List Bool)) : Prop :=
  ∃ f : List Bool → List Bool, QPComputableFn f ∧ PolyBoundedFn f ∧ LengthIncreasing f ∧
    ∀ x, x ∈ A ↔ f x ∈ B

/-- `A` is complete for `NP` via `P/poly`-computable, length-increasing reductions (Section 3). -/
@[expose] def NPCompleteViaPPolyLI (A : Set (List Bool)) : Prop :=
  A ∈ NP encBits ∧ ∀ B ∈ NP encBits, PPolyLIReducible B A

/-- `A` is complete for `coNP` via `P/poly`-computable, length-increasing reductions (Section 3). -/
@[expose] def coNPCompleteViaPPolyLI (A : Set (List Bool)) : Prop :=
  A ∈ coNP encBits ∧ ∀ B ∈ coNP encBits, PPolyLIReducible B A

/-- `A` is complete for `NP` via quasipolynomial-time, polynomially bounded, length-increasing
many-one reductions (Section 4). -/
@[expose] def NPCompleteViaQPLI (A : Set (List Bool)) : Prop :=
  A ∈ NP encBits ∧ ∀ B ∈ NP encBits, QPLIReducible B A

/-! ### 2-Approximable languages and AND-tuple compression (Section 2) -/

/-- `f` 2-approximates `A` on length `n`: for all `x, y ∈ {0,1}^n`, `f(x, y) ≠ (A(x), A(y))`. -/
@[expose] def TwoApproximatesAt (A : Set (List Bool))
    (f : List Bool × List Bool → Bool × Bool) (n : ℕ) : Prop :=
  ∀ x y : List Bool, x.length = n → y.length = n →
    ¬ (((f (x, y)).1 = true ↔ x ∈ A) ∧ ((f (x, y)).2 = true ↔ y ∈ A))

/-- `A` is `t(n)`-time 2-approximable if a function `f` computable in time `O(t(max |x| |y|))`
satisfies `f(x, y) ≠ (A(x), A(y))` for all `x, y` (Section 2, Definition 1). -/
@[expose] def IsTwoApproximable (t : ℕ → ℕ) (A : Set (List Bool)) : Prop :=
  ∃ f : List Bool × List Bool → Bool × Bool,
    (∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
      ComputableInTimeAndSpace f (encPair encBits encBits) (encPair encBool encBool)
        (fun p => c₁ * t (max p.1.length p.2.length) + c₂)
        (fun p => s (max p.1.length p.2.length))) ∧
    ∀ x y : List Bool, ¬ (((f (x, y)).1 = true ↔ x ∈ A) ∧ ((f (x, y)).2 = true ↔ y ∈ A))

/-- `A` is io-lengthwise `t(n)`-time 2-approximable if some function `f` computable in time
`O(t(max |x| |y|))` 2-approximates `A` on infinitely many lengths `n` (Section 2, Definition 1). -/
@[expose] def IsIOLengthwiseTwoApproximable (t : ℕ → ℕ) (A : Set (List Bool)) : Prop :=
  ∃ f : List Bool × List Bool → Bool × Bool,
    (∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
      ComputableInTimeAndSpace f (encPair encBits encBits) (encPair encBool encBool)
        (fun p => c₁ * t (max p.1.length p.2.length) + c₂)
        (fun p => s (max p.1.length p.2.length))) ∧
    ∃ᶠ n in atTop, TwoApproximatesAt A f n

/-- The fixed-length AND-tuple language `H` of a language `H'`: strings of length `n ^ 2` whose
`n` consecutive `n`-bit blocks all belong to `H'` (Section 2, before Theorem `fs-bh`). -/
@[expose] def andTupleLang (H' : Set (List Bool)) : Set (List Bool) :=
  {x | ∃ n : ℕ, x.length = n * n ∧ ∀ i < n, (x.drop (i * n)).take n ∈ H'}

/-- Membership characterization for `andTupleLang`. -/
theorem mem_andTupleLang {H' : Set (List Bool)} {x : List Bool} :
    x ∈ andTupleLang H' ↔ ∃ n : ℕ, x.length = n * n ∧ ∀ i < n, (x.drop (i * n)).take n ∈ H' :=
  Iff.rfl

/-! ### Circuit security, one-way permutations, PRGs, and sparse reductions (Sections 2 & 4) -/

/-- A finite function `f : {0,1}^n → {0,1}^m` is `s`-secure if for every `0 < δ < 1`, every
positive size bound `1 ≤ t ≤ δ s`, and every De Morgan circuit `C` of size at most `t`,
`Pr[C(x) = f(x)] ≤ 2 ^ (-m) + δ` (Section 2). -/
@[expose] def IsCircuitSecureAt (n m : ℕ) (s : ℝ) (f : BitString n → BitString m) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ t : ℕ, 1 ≤ t → (t : ℝ) ≤ δ * s →
    ∀ C : Circuit signature n m, C.size ≤ t →
      (#(univ.filter fun x : BitString n => C.eval interpretation x = f x) : ℝ) / 2 ^ n ≤
        (2 : ℝ)⁻¹ ^ m + δ

/-- A string function `f` with output length `m(|x|)` is `s(n)`-secure if its length-`n` slice is
`s(n)`-secure for all sufficiently large `n` (Section 2). -/
@[expose] def IsCircuitSecure (m : ℕ → ℕ) (s : ℕ → ℝ) (f : List Bool → List Bool) : Prop :=
  (∀ x : List Bool, (f x).length = m x.length) ∧
    ∀ᶠ n in atTop,
      IsCircuitSecureAt n (m n) (s n)
        (fun x : BitString n => BitString.ofList (m n) (f (List.ofFn x)))

/-- An `s(n)`-secure one-way permutation: a polynomial-time computable, length-preserving bijection
`π : {0,1}* → {0,1}*` whose inverse `π⁻¹` is `s(n)`-secure (Section 2). -/
@[expose] def IsSecureOneWayPermutation (s : ℕ → ℝ) (π : List Bool → List Bool) : Prop :=
  ComputableInPolyTime π encBits encBits ∧
    Function.Bijective π ∧
    (∀ x : List Bool, (π x).length = x.length) ∧
    IsCircuitSecure id s (Function.invFun π)

/-- A pseudorandom generator family `G = {G_n : {0,1}^{m(n)} → {0,1}^n}` uniformly computable in
time `2 ^ O(m(n))` fooling every circuit of size at most `n` within `1 / n` (Section 2). -/
@[expose] def IsPRGFamily (m : ℕ → ℕ) (G : ℕ → List Bool → List Bool) : Prop :=
  (∀ n (y : List Bool), y.length = m n → (G n y).length = n) ∧
    (∃ (c : ℕ) (tFn sFn : ℕ × List Bool → ℕ),
      ComputableInTimeAndSpace (fun p : ℕ × List Bool => G p.1 p.2)
        (encPair encNat encBits) encBits tFn sFn ∧
      ∀ n (y : List Bool), y.length = m n →
        tFn (n, y) ≤ 2 ^ (c * (m n + 1)) ∧ sFn (n, y) ≤ 2 ^ (c * (m n + 1))) ∧
    ∀ n (C : Circuit signature n 1), C.size ≤ n →
      |(#(univ.filter fun x : BitString n => C.eval interpretation x 0 = true) : ℝ) / 2 ^ n -
        (#(univ.filter fun y : BitString (m n) =>
          C.eval interpretation (BitString.ofList n (G n (List.ofFn y))) 0 = true) : ℝ) /
          2 ^ (m n)| ≤ 1 / (n : ℝ)

/-- `g` is `γ`-sparsely many-one on `{0,1}^n` if every fiber of `g` inside `{0,1}^n` has size at
most `2 ^ n / 2 ^ (n ^ γ)` (Section 4, Agrawal). -/
@[expose] def IsSparselyManyOne (γ : ℝ) (g : List Bool → List Bool) (n : ℕ) : Prop :=
  ∀ x : List Bool, x.length = n →
    (#(univ.filter fun y : BitString n => g (List.ofFn y) = g x) : ℝ) ≤
      (2 : ℝ) ^ n / (2 : ℝ) ^ ((n : ℝ) ^ γ)

/-! ### Hypotheses of Section 3 -/

/-- Hypothesis 1 (Section 3): there exist `L ∈ NP` and `ε > 0` with `L ∉ io-DTIME(2 ^ (n ^ ε))`. -/
@[expose] def Hypothesis1 : Prop :=
  ∃ L ∈ NP encBits, ∃ ε : ℝ, 0 < ε ∧
    L ∉ InfinitelyOften (DTIME encBits (fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊))

/-- Hypothesis 2 (Section 3): there exists `L ∈ coNP` with `L ∉ io-NP/poly`. -/
@[expose] def Hypothesis2 : Prop :=
  ∃ L ∈ coNP encBits, L ∉ InfinitelyOften (NPPoly encBits)

/-- Hypothesis 3 (Section 3): there exist `L ∈ NP` and `ε > 0` such that `CC(L_n) > 2 ^ (n ^ ε)`
for all sufficiently large `n`. -/
@[expose] def Hypothesis3 : Prop :=
  ∃ L : Language Bool, (L : Set (List Bool)) ∈ NP encBits ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) ^ ε) < (circuitComplexity L n : ℝ)

/-! ### Triple-exponential time classes (Sections 2 & 4) -/

/-- Deterministic triple-exponential time `EEE = DTIME(2 ^ (2 ^ (2 ^ O(n))))`. -/
@[expose] def EEE : Set (Set (List Bool)) :=
  ⋃ c : ℕ, DTIME encBits (fun n => 2 ^ (2 ^ (2 ^ (c * n))))

/-- Nondeterministic triple-exponential time `NEEE = NTIME(2 ^ (2 ^ (2 ^ O(n))))`. -/
@[expose] def NEEE : Set (Set (List Bool)) :=
  ⋃ c : ℕ, NTIME encBits (fun n => 2 ^ (2 ^ (2 ^ (c * n))))

/-- Complement of `NEEE`. -/
@[expose] def coNEEE : Set (Set (List Bool)) :=
  {A | Aᶜ ∈ NEEE}

/-- An advice family has logarithmic length `O(log n)`. -/
@[expose] def IsLogAdvice (adv : ℕ → List Bool) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, (adv n).length ≤ c * Nat.log 2 (n + 2) + c

/-- A Boolean predicate on `(advice, input)` pairs is computable in `EEE` time. -/
@[expose] def IsEEEComputablePair (g : List Bool × List Bool → Bool) : Prop :=
  ∃ c : ℕ, {p : List Bool × List Bool | g p = true} ∈
    DTIME (encPair encBits encBits) (fun N => 2 ^ (2 ^ (2 ^ (c * N))))

/-- Triple-exponential time with `O(log n)` bits of advice (`EEE/log`, Section 4). -/
@[expose] def EEELog : Set (Set (List Bool)) :=
  {A | ∃ (adv : ℕ → List Bool) (g : List Bool × List Bool → Bool),
    IsLogAdvice adv ∧ IsEEEComputablePair g ∧
    ∀ x : List Bool, x ∈ A ↔ g (adv x.length, x) = true}

/-! ### Tally encoding and rank bijection (Section 4) -/

/-- The doubly exponential length sequence `t_0 = 2`, `t_{i+1} = t_i ^ 2` (`t_i = 2 ^ (2 ^ i)`). -/
@[expose] def towerTwo : ℕ → ℕ
  | 0 => 2
  | i + 1 => towerTwo i * towerTwo i

/-- Base case `towerTwo 0 = 2`. -/
@[simp] theorem towerTwo_zero : towerTwo 0 = 2 := rfl

/-- Squaring recurrence `towerTwo (i + 1) = towerTwo i * towerTwo i`. -/
theorem towerTwo_succ (i : ℕ) : towerTwo (i + 1) = towerTwo i * towerTwo i := rfl

/-- Closed form `towerTwo i = 2 ^ (2 ^ i)`. -/
theorem towerTwo_eq (i : ℕ) : towerTwo i = 2 ^ (2 ^ i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [towerTwo, ih, ← pow_add, ← two_mul, pow_succ']

/-- `towerTwo` is strictly increasing. -/
theorem towerTwo_strictMono : StrictMono towerTwo := by
  intro i j hij
  rw [towerTwo_eq, towerTwo_eq]
  exact Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) hij)

/-- `towerTwo` is injective. -/
theorem towerTwo_injective : Function.Injective towerTwo :=
  towerTwo_strictMono.injective

/-- Little-endian binary value of a bit list (within `{0, ..., 2 ^ |x| - 1}`). -/
@[expose] def lexVal : List Bool → ℕ
  | [] => 0
  | b :: xs => (if b then 1 else 0) + 2 * lexVal xs

/-- `lexVal` of the empty list is `0`. -/
@[simp] theorem lexVal_nil : lexVal [] = 0 := rfl

/-- Recursive step for `lexVal` on a non-empty bit list. -/
@[simp] theorem lexVal_cons (b : Bool) (xs : List Bool) :
    lexVal (b :: xs) = (if b then 1 else 0) + 2 * lexVal xs := rfl

/-- `lexVal x < 2 ^ x.length`. -/
theorem lexVal_lt (x : List Bool) : lexVal x < 2 ^ x.length := by
  induction x with
  | nil => simp
  | cons b xs ih =>
    simp only [lexVal_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

/-- Inverse of `lexVal` at fixed bit width `l`. -/
@[expose] def bitsOfLexVal : ℕ → ℕ → List Bool
  | 0, _ => []
  | l + 1, v => decide (v % 2 = 1) :: bitsOfLexVal l (v / 2)

/-- `bitsOfLexVal` at width `0` is the empty list. -/
@[simp] theorem bitsOfLexVal_zero (v : ℕ) : bitsOfLexVal 0 v = [] := rfl

/-- Recursive step for `bitsOfLexVal` at width `l + 1`. -/
@[simp] theorem bitsOfLexVal_succ (l v : ℕ) :
    bitsOfLexVal (l + 1) v = decide (v % 2 = 1) :: bitsOfLexVal l (v / 2) := rfl

/-- Length of `bitsOfLexVal l v` is `l`. -/
@[simp] theorem length_bitsOfLexVal (l v : ℕ) : (bitsOfLexVal l v).length = l := by
  induction l generalizing v with
  | zero => rfl
  | succ l ih => simp [ih]

/-- `bitsOfLexVal` is a left inverse to `lexVal`. -/
theorem bitsOfLexVal_lexVal (x : List Bool) : bitsOfLexVal x.length (lexVal x) = x := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    cases b <;> simp [Nat.add_mul_div_left, ih]

/-- `lexVal` is a left inverse to `bitsOfLexVal l` on `{0, ..., 2 ^ l - 1}`. -/
theorem lexVal_bitsOfLexVal {l v : ℕ} (hv : v < 2 ^ l) : lexVal (bitsOfLexVal l v) = v := by
  induction l generalizing v with
  | zero => simp; omega
  | succ l ih =>
    have hdiv : v / 2 < 2 ^ l := by rw [pow_succ] at hv; omega
    simp only [bitsOfLexVal_succ, lexVal_cons, ih hdiv]
    rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h] <;> omega

/-- Rank `r_x` of a binary string `x` in standard length-lexicographic enumeration of `{0,1}*`
(Section 4, Eq. `eq:one`). -/
@[expose] def rankOfBits (x : List Bool) : ℕ :=
  (2 ^ x.length - 1) + lexVal x

/-- For every `x` of length `l`, `2 ^ l - 1 ≤ rankOfBits x ≤ 2 ^ (l + 1) - 2`. -/
theorem rankOfBits_bounds (x : List Bool) :
    2 ^ x.length - 1 ≤ rankOfBits x ∧ rankOfBits x ≤ 2 ^ (x.length + 1) - 2 := by
  have h1 : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
  have h2 := lexVal_lt x
  rw [rankOfBits, pow_succ]
  omega

/-- Inverse of `rankOfBits`: given rank `r`, recover the unique bit string of rank `r`. -/
@[expose] def bitsOfRank (r : ℕ) : List Bool :=
  let l := Nat.log 2 (r + 1)
  bitsOfLexVal l (r - (2 ^ l - 1))

/-- The bit length of `bitsOfRank r` is `Nat.log 2 (r + 1)`. -/
@[simp] theorem length_bitsOfRank (r : ℕ) : (bitsOfRank r).length = Nat.log 2 (r + 1) :=
  length_bitsOfLexVal _ _

/-- Computing `bitsOfRank r` from any `l = Nat.log 2 (r + 1)` and `p = 2 ^ l`. -/
theorem bitsOfRank_eq_bitsOfLexVal {r l p : ℕ} (hl : l = Nat.log 2 (r + 1)) (hp : p = 2 ^ l) :
    bitsOfRank r = bitsOfLexVal l (r - (p - 1)) := by
  subst hl; subst hp; rfl

/-- `bitsOfRank (rankOfBits x) = x`. -/
theorem bitsOfRank_rankOfBits (x : List Bool) : bitsOfRank (rankOfBits x) = x := by
  have hpos : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
  have hlt := lexVal_lt x
  have hlo : 2 ^ x.length ≤ rankOfBits x + 1 := by unfold rankOfBits; omega
  have hhi : rankOfBits x + 1 < 2 ^ (x.length + 1) := by
    unfold rankOfBits; rw [pow_succ]; omega
  have hlog : Nat.log 2 (rankOfBits x + 1) = x.length :=
    Nat.log_eq_iff (by norm_num) |>.mpr ⟨hlo, hhi⟩
  dsimp only [bitsOfRank]
  rw [hlog, rankOfBits, Nat.add_sub_cancel_left]
  exact bitsOfLexVal_lexVal x

/-- `rankOfBits (bitsOfRank r) = r`. -/
theorem rankOfBits_bitsOfRank (r : ℕ) : rankOfBits (bitsOfRank r) = r := by
  set l := Nat.log 2 (r + 1) with hl
  have hlo : 2 ^ l ≤ r + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero r)
  have hhi : r + 1 < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num) (r + 1)
  have hpos : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hv : r - (2 ^ l - 1) < 2 ^ l := by rw [pow_succ] at hhi; omega
  dsimp only [bitsOfRank, rankOfBits]
  rw [← hl, length_bitsOfLexVal, lexVal_bitsOfLexVal hv]
  omega

/-- `rankOfBits` is bijective. -/
theorem rankOfBits_bijective : Function.Bijective rankOfBits :=
  Function.bijective_iff_has_inverse.mpr ⟨bitsOfRank, bitsOfRank_rankOfBits, rankOfBits_bitsOfRank⟩

/-- The tally universe `T = {0 ^ (t_i) | i ∈ ℕ}` (Section 4). -/
@[expose] def tallySet : Set (List Bool) :=
  {w | ∃ i : ℕ, w = List.replicate (towerTwo i) false}

/-- The `l`-th tally block `T_l = {0 ^ (t_i) | 2 ^ l - 1 ≤ i ≤ 2 ^ (l + 1) - 2}` (Section 4). -/
@[expose] def tallyBlock (l : ℕ) : Set (List Bool) :=
  {w | ∃ i : ℕ, 2 ^ l - 1 ≤ i ∧ i ≤ 2 ^ (l + 1) - 2 ∧ w = List.replicate (towerTwo i) false}

/-- The doubly exponential tally encoding `T_A = {0 ^ (t_{r_x}) | x ∈ A}` of a language `A`
(Section 4). -/
@[expose] def tallyEncode (A : Set (List Bool)) : Set (List Bool) :=
  {w | ∃ x ∈ A, w = List.replicate (towerTwo (rankOfBits x)) false}

/-- Equation `(1)` (`\label{eq:one}`, Section 4): for all `l` and `x`, `x ∈ A ∩ {0,1}^l` iff
`0 ^ (t_{r_x}) ∈ T_A ∩ T_l`. -/
theorem eq_one (A : Set (List Bool)) (l : ℕ) (x : List Bool) :
    (x ∈ A ∧ x.length = l) ↔
      List.replicate (towerTwo (rankOfBits x)) false ∈ tallyEncode A ∩ tallyBlock l := by
  constructor
  · rintro ⟨hxA, rfl⟩
    have hb := rankOfBits_bounds x
    exact ⟨⟨x, hxA, rfl⟩, ⟨rankOfBits x, hb.1, hb.2, rfl⟩⟩
  · rintro ⟨⟨y, hyA, hxy⟩, ⟨i, hi_lo, hi_hi, hxi⟩⟩
    have hlen_xy : towerTwo (rankOfBits x) = towerTwo (rankOfBits y) := by
      simpa using congrArg List.length hxy
    have hxy_eq : x = y :=
      rankOfBits_bijective.1 (towerTwo_injective hlen_xy)
    have hlen_xi : towerTwo (rankOfBits x) = towerTwo i := by
      simpa using congrArg List.length hxi
    have hr_eq : rankOfBits x = i := towerTwo_injective hlen_xi
    have hpos : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    have hlog : Nat.log 2 (rankOfBits x + 1) = l := by
      refine (Nat.log_eq_iff (by norm_num)).mpr ⟨?_, ?_⟩
      · omega
      · rw [pow_succ]; omega
    have hxlen : x.length = l := by
      have hbr := bitsOfRank_rankOfBits x
      rw [← hbr]
      simp [bitsOfRank, hlog]
    exact ⟨hxy_eq ▸ hyA, hxlen⟩

/-- The threshold index `τ(n) = max {i | t_i ≤ n}` for `n ≥ 2` (and `0` for `n < 2`), computed as
`⌊log₂ ⌊log₂ n⌋⌋` (Section 4). -/
@[expose] def tauIndex (n : ℕ) : ℕ :=
  Nat.log 2 (Nat.log 2 n)

/-- For `n ≥ 2`, `towerTwo i ≤ n ↔ i ≤ tauIndex n`. -/
theorem towerTwo_le_iff_le_tauIndex {n : ℕ} (hn : 2 ≤ n) (i : ℕ) :
    towerTwo i ≤ n ↔ i ≤ tauIndex n := by
  rw [towerTwo_eq, tauIndex]
  have hlog1 : 1 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by simpa)
  have h1 : 2 ^ 2 ^ i ≤ n ↔ 2 ^ i ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).symm
  have h2 : 2 ^ i ≤ Nat.log 2 n ↔ i ≤ Nat.log 2 (Nat.log 2 n) :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).symm
  exact h1.trans h2

/-- For every `i`, `tauIndex (towerTwo i) = i`. -/
@[simp] theorem tauIndex_towerTwo (i : ℕ) : tauIndex (towerTwo i) = i := by
  rw [tauIndex, towerTwo_eq, Nat.log_pow (by norm_num), Nat.log_pow (by norm_num)]

/-- For `n < 2`, `tauIndex n = 0`. -/
theorem tauIndex_eq_zero_of_lt_two {n : ℕ} (hn : n < 2) : tauIndex n = 0 := by
  have hlog : Nat.log 2 n = 0 := Nat.log_eq_zero_iff.2 (Or.inl hn)
  simp [tauIndex, hlog]

end Papers.arxiv_1001_0117
