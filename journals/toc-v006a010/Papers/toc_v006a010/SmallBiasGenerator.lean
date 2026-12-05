module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Gavinsky Alexander A. Sherstov, "A
   Separation of NP and coNP in Multiparty Communication Complexity", toc-v006a010, DOI:
   https://doi.org/10.4086/toc.2010.v006a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.NOF.Discrepancy
public import CslibFrontier.Computability.PolyTime.BitString.SmallBias
public import CslibFrontier.Probability.StatisticalDistance
public import Papers.toc_v006a010.Defs
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.SmallBias
import CslibFrontier.Probability.SmallBias.AlmostIndependent
import CslibFrontier.Probability.SmallBias.Powering
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Computable Small-Bias Generator and Block-Disjoint Coordinates

This module constructs the explicit computable `r`-wise small-bias generator used for the
David–Pitassi–Viola derandomization in Theorem 1.1 of Gavinsky and Sherstov (2010), proves its
statistical-distance closeness to uniform via Vandermonde linear independence over `GF(2^q)` and
the AGHP powering construction (`Cslib.BitString.poweringWord`), establishes the co-nondeterministic
upper bound `N(-explicitSepFn) ≤ Nat.clog 2 n + 2`, and proves the union-size tail bound for
independent uniform block-disjoint coordinate tuples.

## Main definitions

* `Papers.«toc-v006a010».genFieldDeg`, `Papers.«toc-v006a010».encIndex`,
  `Papers.«toc-v006a010».vandBit`, `Papers.«toc-v006a010».seedPowering`,
  `Papers.«toc-v006a010».explicitBlockBits`: computable `r`-wise small-bias generator.
* `Papers.«toc-v006a010».blockCoord`, `Papers.«toc-v006a010».blockCoordEmb`,
  `Papers.«toc-v006a010».explicitCoord`: block-disjoint coordinate selection in `[n]`.
* `Papers.«toc-v006a010».explicitSepPos`, `Papers.«toc-v006a010».explicitSepFn`,
  `Papers.«toc-v006a010».explicitM`, `Papers.«toc-v006a010».explicitEll`,
  `Papers.«toc-v006a010».explicitSepFamily`: the explicit computable separating function and family.

## Main results

* `Papers.«toc-v006a010».coNondetComplexity_explicitSepFn_le`:
  `coNondetComplexity (explicitSepFn ...) ≤ Nat.clog 2 n + 2`.
* `Papers.«toc-v006a010».dist_explicitBlockBits_le`: statistical-distance bound for the joint
  output of `explicitBlockBits` on distinct `y`-tuples.
* `Papers.«toc-v006a010».dist_prod_self_le`: `dist (p × p) (q × q) ≤ 2 * dist p q`.
* `Papers.«toc-v006a010».prob_blockUnion_eq_le`: union-size tail bound for independent uniform
  block-disjoint coordinate tuples.
-/

public section

namespace Papers.toc_v006a010

open Finset Function Cslib Cslib.BitString Cslib.BinaryField Cslib.Communication Cslib.Probability
open scoped BigOperators Cslib.Probability.PMF

/-! ### Explicit computable `r`-wise small-bias generator -/

/-- Parameter `q = k₀ * n + Nat.clog 2 (m * ℓ + 1) + 1`, the binary-field extension degree used to
encode `(y, j) ∈ ({0, 1}^n)^{k₀} × Fin (m * ℓ)` injectively into `BitString q`. -/
@[expose] def genFieldDeg (k₀ m ℓ n : ℕ) : ℕ :=
  k₀ * n + Nat.clog 2 (m * ℓ + 1) + 1

theorem genFieldDeg_eq (k₀ m ℓ n : ℕ) :
    genFieldDeg k₀ m ℓ n = k₀ * n + Nat.clog 2 (m * ℓ + 1) + 1 := rfl

/-- Computable injective encoding of `(y, j) ∈ ({0, 1}^n)^{k₀} × Fin (m * ℓ)` as a `q`-bit string
where `q = genFieldDeg k₀ m ℓ n`. -/
@[expose] def encIndex (k₀ m ℓ n : ℕ) (y : Fin k₀ → BitString n) (j : Fin (m * ℓ)) :
    BitString (genFieldDeg k₀ m ℓ n) :=
  fun t =>
    if h1 : t.val < k₀ * n then
      if hn : 0 < n then
        y ⟨t.val / n, Nat.div_lt_of_lt_mul (by rwa [mul_comm] at h1)⟩
          ⟨t.val % n, Nat.mod_lt _ hn⟩
      else false
    else
      Nat.testBit j.val (t.val - k₀ * n)

/-- Computable Vandermonde row vector `(e^0, e^1, ..., e^(r-1))` in `GF(2^q)` represented as a bit
string of length `r * q`. -/
@[expose] def vandBit (q r : ℕ) (e : BitString q) : BitString (r * q) :=
  fun idx =>
    if _hq : 0 < q then
      (powerWord (fieldTable q) (List.ofFn e) (idx.val / q)).getD (idx.val % q) false
    else false

/-- Extract the first `n / 2` and next `n / 2` bits of `s : BitString n` and evaluate the
computable AGHP powering small-bias generator of length `N`. -/
@[expose] def seedPowering (n N : ℕ) (s : BitString n) : BitString N :=
  let w := n / 2
  let s₁ : BitString w := fun i => if h : i.val < n then s ⟨i.val, h⟩ else false
  let s₂ : BitString w := fun i => if h : w + i.val < n then s ⟨w + i.val, h⟩ else false
  ofList N (poweringWord (fieldTable w) N (List.ofFn s₁) (List.ofFn s₂))

/-- Computable `r`-wise small-bias generator producing `m * ℓ` bits from seed `s : BitString n`
and tuple `y : Fin k₀ → BitString n`, with `r = 2 ^ k₀ * (m * ℓ)`. -/
@[expose] def explicitBlockBits (k₀ m ℓ n : ℕ) (s : BitString n) (y : Fin k₀ → BitString n) :
    BitString (m * ℓ) :=
  let r := 2 ^ k₀ * (m * ℓ)
  let q := genFieldDeg k₀ m ℓ n
  let sb := seedPowering n (r * q) s
  fun j => vandBit q r (encIndex k₀ m ℓ n y j) ⬝ᵥ sb

/-- Interpret `m * ℓ` bits as `m` block-disjoint coordinates in `[n]` (when `m * 2 ^ ℓ ≤ n`),
choosing offset `v_r ∈ Fin (2 ^ ℓ)` in block `r : Fin m`. -/
@[expose] def blockCoord (m ℓ : ℕ) (bits : BitString (m * ℓ)) (r : Fin m) : ℕ :=
  let v : BitString ℓ := fun t =>
    if h : r.val * ℓ + t.val < m * ℓ then bits ⟨r.val * ℓ + t.val, h⟩ else false
  r.val * 2 ^ ℓ + (BitString.equivFin ℓ v).val

theorem blockCoord_eq (m ℓ : ℕ) (bits : BitString (m * ℓ)) (r : Fin m) :
    blockCoord m ℓ bits r = r.val * 2 ^ ℓ +
      (BitString.equivFin ℓ (fun t =>
        if h : r.val * ℓ + t.val < m * ℓ then bits ⟨r.val * ℓ + t.val, h⟩ else false)).val := rfl

/-- The explicit computable coordinate selection in `Fin n` (when `0 < n`), mapping
`(s, y)` to `m` coordinates via `explicitBlockBits` and `blockCoord`. -/
@[expose] def explicitCoord (k₀ m ℓ n : ℕ) (s : BitString n) (y : Fin k₀ →
  BitString n) (r : Fin m) : ℕ :=
  blockCoord m ℓ (explicitBlockBits k₀ m ℓ n s y) r

theorem explicitCoord_eq (k₀ m ℓ n : ℕ) (s : BitString n) (y : Fin k₀ → BitString n) (r : Fin m) :
    explicitCoord k₀ m ℓ n s y r = blockCoord m ℓ (explicitBlockBits k₀ m ℓ n s y) r := rfl

/-- The explicit `(k₀ + 2)`-party positive OR function: player `0` holds `x`, player `1` holds
seed `s`, and players `2, ..., k₀ + 1` hold `y₁, ..., y_{k₀}`. -/
@[expose] def explicitSepPos (k₀ m ℓ n : ℕ) (input : Fin (k₀ + 2) → BitString n) : Bool :=
  let x := input 0
  let s := input ⟨1, by omega⟩
  let y : Fin k₀ → BitString n := fun j => input ⟨j.val + 2, by omega⟩
  orFun m fun r =>
    let idx := explicitCoord k₀ m ℓ n s y r
    if h : idx < n then x ⟨idx, h⟩ else false

theorem explicitSepPos_apply (k₀ m ℓ n : ℕ) (input : Fin (k₀ + 2) → BitString n) :
    explicitSepPos k₀ m ℓ n input =
      orFun m (fun r =>
        let idx := explicitCoord k₀ m ℓ n (input ⟨1, by omega⟩)
          (fun j => input ⟨j.val + 2, by omega⟩) r
        if h : idx < n then input 0 ⟨idx, h⟩ else false) := rfl

/-- The explicit computable `(k₀ + 2)`-party separating function `F = !explicitSepPos` for
Theorem 1.1 (`N(-F) ≤ Nat.clog 2 n + 2`, `MA(F) = n ^ Ω(1)`). -/
@[expose] def explicitSepFn (k₀ m ℓ n : ℕ) (input : Fin (k₀ + 2) → BitString n) : Bool :=
  !explicitSepPos k₀ m ℓ n input

/-- Computable block count `m(n) = 2 ^ (Nat.log 2 n / a)` used in the explicit family. -/
@[expose] def explicitM (a n : ℕ) : ℕ :=
  2 ^ (Nat.log 2 n / a)

theorem explicitM_eq (a n : ℕ) : explicitM a n = 2 ^ (Nat.log 2 n / a) := rfl

/-- Computable block-width exponent `ℓ(n) = Nat.log 2 (n / explicitM a n)`. -/
@[expose] def explicitEll (a n : ℕ) : ℕ :=
  Nat.log 2 (n / explicitM a n)

/-- Explicit computable `k(n)`-party Boolean function family parameterized by an integer inverse
exponent `a ≥ 8` (`m(n) = 2 ^ (Nat.log 2 n / a)`). -/
@[expose] def explicitSepFamily (a : ℕ) (k : ℕ → ℕ) : CommFamily k :=
  fun n input =>
    if hk : 2 ≤ k n then
      explicitSepFn (k n - 2) (explicitM a n) (explicitEll a n) n
        (fun i => input ⟨i.val, by omega⟩)
    else false

theorem explicitSepFamily_apply_of_ge {a : ℕ} {k : ℕ → ℕ} {n : ℕ} (hk : 2 ≤ k n)
    (input : Fin (k n) → BitString n) :
    explicitSepFamily a k n input =
      explicitSepFn (k n - 2) (explicitM a n) (explicitEll a n) n
        (fun i => input ⟨i.val, by omega⟩) := by
  simp [explicitSepFamily, hk]

/-! ### Block-disjoint coordinate injectivity and `coN` upper bound -/

theorem blockCoord_lt {m ℓ n : ℕ} (hfit : m * 2 ^ ℓ ≤ n) (bits : BitString (m * ℓ)) (r : Fin m) :
    blockCoord m ℓ bits r < n := by
  unfold blockCoord
  let v : BitString ℓ := fun t =>
    if h : r.val * ℓ + t.val < m * ℓ then bits ⟨r.val * ℓ + t.val, h⟩ else false
  have hlt : (BitString.equivFin ℓ v).val < 2 ^ ℓ := (BitString.equivFin ℓ v).isLt
  have h1 : (r.val + 1) * 2 ^ ℓ ≤ m * 2 ^ ℓ := Nat.mul_le_mul_right (2 ^ ℓ) r.isLt
  have h2 : r.val * 2 ^ ℓ + 2 ^ ℓ = (r.val + 1) * 2 ^ ℓ := by ring
  change r.val * 2 ^ ℓ + (BitString.equivFin ℓ v).val < n
  omega

/-- Embedding `Fin m ↪ Fin n` induced by `blockCoord` whenever `m * 2 ^ ℓ ≤ n`. -/
@[expose] def blockCoordEmb {m ℓ n : ℕ} (hfit : m * 2 ^ ℓ ≤ n) (bits : BitString (m * ℓ)) :
    Fin m ↪ Fin n where
  toFun r := ⟨blockCoord m ℓ bits r, blockCoord_lt hfit bits r⟩
  inj' r₁ r₂ h := by
    have hval := congrArg Fin.val h
    simp only [blockCoord] at hval
    let v₁ : BitString ℓ := fun t =>
      if h : r₁.val * ℓ + t.val < m * ℓ then bits ⟨r₁.val * ℓ + t.val, h⟩ else false
    let v₂ : BitString ℓ := fun t =>
      if h : r₂.val * ℓ + t.val < m * ℓ then bits ⟨r₂.val * ℓ + t.val, h⟩ else false
    have hlt1 : (BitString.equivFin ℓ v₁).val < 2 ^ ℓ := (BitString.equivFin ℓ v₁).isLt
    have hlt2 : (BitString.equivFin ℓ v₂).val < 2 ^ ℓ := (BitString.equivFin ℓ v₂).isLt
    have hdiv1 : (r₁.val * 2 ^ ℓ + (BitString.equivFin ℓ v₁).val) / 2 ^ ℓ = r₁.val := by
      rw [mul_comm r₁.val, Nat.mul_add_div (Nat.two_pow_pos ℓ), Nat.div_eq_of_lt hlt1, add_zero]
    have hdiv2 : (r₂.val * 2 ^ ℓ + (BitString.equivFin ℓ v₂).val) / 2 ^ ℓ = r₂.val := by
      rw [mul_comm r₂.val, Nat.mul_add_div (Nat.two_pow_pos ℓ), Nat.div_eq_of_lt hlt2, add_zero]
    exact Fin.ext (by rw [← hdiv1, hval, hdiv2])

theorem blockCoordEmb_val {m ℓ n : ℕ} (hfit : m * 2 ^ ℓ ≤ n) (bits : BitString (m * ℓ))
    (r : Fin m) : (blockCoordEmb hfit bits r).val = blockCoord m ℓ bits r := rfl

/-- Efficient co-nondeterministic NOF protocol for `explicitSepFn`:
`N(-explicitSepFn) ≤ ⌈log₂ n⌉ + 2`. -/
theorem coNondetComplexity_explicitSepFn_le (k₀ m ℓ n : ℕ) :
    coNondetComplexity (explicitSepFn k₀ m ℓ n) ≤ Nat.clog 2 n + 2 := by
  have hneg : (fun x => !explicitSepFn k₀ m ℓ n x) = explicitSepPos k₀ m ℓ n := by
    funext x; simp [explicitSepFn]
  rw [coNondetComplexity_eq, hneg]
  let g := Nat.clog 2 n
  let dec (w : BitString g) : ℕ := (BitString.equivFin g w).val
  have hlt : n ≤ 2 ^ g := Nat.le_pow_clog one_lt_two n
  let p0 : Fin (k₀ + 2) := 0
  let p1 : Fin (k₀ + 2) := ⟨1, by omega⟩
  have hp01 : p1 ≠ p0 := by intro h; exact absurd (congrArg Fin.val h) (by simp [p0, p1])
  let check0 (w : BitString g) (v : NOF.View (fun _ : Fin (k₀ + 2) => BitString n) p0) : Bool :=
    let s := v ⟨p1, hp01⟩
    let y : Fin k₀ → BitString n := fun j =>
      v ⟨⟨j.val + 2, by omega⟩, by intro h; exact absurd (congrArg Fin.val h) (by simp [p0])⟩
    decide (dec w < n ∧ ∃ r : Fin m, explicitCoord k₀ m ℓ n s y r = dec w)
  let check1 (w : BitString g) (v : NOF.View (fun _ : Fin (k₀ + 2) => BitString n) p1) : Bool :=
    if h : dec w < n then v ⟨p0, hp01.symm⟩ ⟨dec w, h⟩ else false
  let Q : NondetProtocol (fun _ : Fin (k₀ + 2) => BitString n) :=
    { guessBits := g
      commBits := 2
      proto := fun w =>
        NOF.Protocol.speak p0 (check0 w) (.output false)
          (NOF.Protocol.speak p1 (check1 w) (.output false) (.output true))
      depth_le := fun _ => by simp }
  have hp1_eq : p1 = 1 := Fin.ext (by simp [p1, Nat.mod_eq_of_lt (show 1 < k₀ + 2 by omega)])
  have hQ : Q.Solves (explicitSepPos k₀ m ℓ n) := by
    refine ⟨fun input htrue => ?_, fun input hfalse w => ?_⟩
    · simp only [explicitSepPos, orFun_eq_true_iff] at htrue
      obtain ⟨r, hr⟩ := htrue
      set idx := explicitCoord k₀ m ℓ n (input 1)
        (fun j => input ⟨j.val + 2, by omega⟩) r
      have hidx_lt : idx < n := by
        split_ifs at hr with hlt'
        exact hlt'
      let w : BitString g := (BitString.equivFin g).symm ⟨idx, lt_of_lt_of_le hidx_lt hlt⟩
      refine ⟨w, ?_⟩
      have hdec : dec w = idx := by simp [dec, w]
      have h0 : check0 w (NOF.view p0 input) = true := by
        simp only [check0, NOF.view, hdec, decide_eq_true_eq]
        exact ⟨hidx_lt, r, by rw [hp1_eq]⟩
      have h1 : check1 w (NOF.view p1 input) = true := by
        have hr' : input 0 ⟨idx, hidx_lt⟩ = true := by
          split_ifs at hr with h'
          exact hr
        simpa [check1, NOF.view, hdec, hidx_lt, p0] using hr'
      simp [Q, h0, h1]
    · have hzero := orFun_eq_false_iff.mp hfalse
      simp only [Q, NOF.Protocol.run_speak, NOF.Protocol.run_output]
      cases h0 : check0 w (NOF.view p0 input)
      · rfl
      · simp only [Bool.cond_true]
        obtain ⟨hltw, r, hr⟩ := of_decide_eq_true h0
        dsimp only [NOF.view] at hr
        rw [hp1_eq] at hr
        have hbit : input 0 ⟨dec w, hltw⟩ = false := by
          have := congrFun hzero r
          simp only [Pi.zero_apply, Bool.zero_eq_false] at this
          have h1eq : (⟨1, by omega⟩ : Fin (k₀ + 2)) = 1 := hp1_eq
          rw [h1eq, hr] at this
          split_ifs at this
          exact this
        have h1 : check1 w (NOF.view p1 input) = false := by
          simpa [check1, NOF.view, hltw, p0] using hbit
        simp [h1]
  exact (nondetComplexity_le_cost hQ).trans (by simp [Q, NondetProtocol.cost_eq_add, g])

/-! ### Correctness and almost-`r`-wise independence of `explicitBlockBits` -/

private theorem encIndex_injective {k₀ m ℓ n : ℕ} (hn : 0 < n) :
    Function.Injective (fun u : (Fin k₀ → BitString n) × Fin (m * ℓ) =>
      encIndex k₀ m ℓ n u.1 u.2) := by
  rintro ⟨y₁, j₁⟩ ⟨y₂, j₂⟩ h
  have hy : y₁ = y₂ := by
    funext a b
    have ht : a.val * n + b.val < k₀ * n := by
      have : (a.val + 1) * n ≤ k₀ * n := Nat.mul_le_mul_right n a.isLt
      have : a.val * n + n = (a.val + 1) * n := by ring
      omega
    have hq : a.val * n + b.val < genFieldDeg k₀ m ℓ n := by
      unfold genFieldDeg; omega
    have heq := congrFun h ⟨a.val * n + b.val, hq⟩
    simp only [encIndex, ht, hn, ↓reduceDIte] at heq
    have hdiv : (a.val * n + b.val) / n = a.val := by
      rw [mul_comm a.val, Nat.mul_add_div hn, Nat.div_eq_of_lt b.isLt, add_zero]
    have hmod : (a.val * n + b.val) % n = b.val := by
      rw [mul_comm a.val, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    simpa [hdiv, hmod] using heq
  have hj : j₁ = j₂ := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro d
    by_cases hd : d < Nat.clog 2 (m * ℓ + 1)
    · have hq : k₀ * n + d < genFieldDeg k₀ m ℓ n := by unfold genFieldDeg; omega
      have hnot : ¬(k₀ * n + d < k₀ * n) := by omega
      have heq := congrFun h ⟨k₀ * n + d, hq⟩
      simp only [encIndex, hnot, ↓reduceDIte, Nat.add_sub_cancel_left] at heq
      exact heq
    · have hpow : m * ℓ + 1 ≤ 2 ^ d := by
        calc m * ℓ + 1 ≤ 2 ^ Nat.clog 2 (m * ℓ + 1) := Nat.le_pow_clog one_lt_two _
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.lt_succ_of_lt j₁.isLt) hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.lt_succ_of_lt j₂.isLt) hpow)]
  exact Prod.ext hy hj

private theorem fieldOfBits_powerWord' {q : ℕ} (hq : q ≠ 0) (x : List Bool) (i : ℕ) :
    fieldOfBits (BinaryField.basis hq) (powerWord (fieldTable q) x i) =
      fieldOfBits (BinaryField.basis hq) x ^ i := by
  induction i with
  | zero => simp [powerWord, fieldOfBits_one hq]
  | succ i ih =>
    rw [powerWord, Function.iterate_succ_apply', ← powerWord,
      fieldOfBits_fieldMul (isMulTable_fieldTable hq), ih, pow_succ]

private theorem vandBit_eq_equivBits_pow {q r : ℕ} (hq : q ≠ 0) (e : BitString q)
    (d : Fin r) (b : Fin q) :
    vandBit q r e ⟨d.val * q + b.val, by
      have : (d.val + 1) * q ≤ r * q := Nat.mul_le_mul_right q d.isLt
      have : d.val * q + q = (d.val + 1) * q := by ring
      omega⟩ =
      BinaryField.equivBits hq (((BinaryField.equivBits hq).symm e) ^ d.val) b := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
  have hdiv : (d.val * q + b.val) / q = d.val := by
    rw [mul_comm d.val, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt b.isLt, add_zero]
  have hmod : (d.val * q + b.val) % q = b.val := by
    rw [mul_comm d.val, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  simp only [vandBit, hq_pos, ↓reduceDIte, hdiv, hmod]
  have h1 := BinaryField.equivBits_fieldOfBits hq
    (powerWord (fieldTable q) (List.ofFn e) d.val) b
  rw [fieldOfBits_powerWord' hq, BinaryField.fieldOfBits_ofFn hq] at h1
  exact h1.symm

/-- Vandermonde rows over `GF(2^q)` are `r`-wise linearly independent over `GF(2)` (via Lagrange
interpolation polynomials). -/
private theorem vandBit_kWise_indep {κ : Type*} {q r : ℕ} (hq : q ≠ 0)
    (enc : κ → BitString q) (henc : Function.Injective enc)
    (T : Finset κ) (hT : T.Nonempty) (hTr : #T ≤ r) :
    ∑ u ∈ T, vandBit q r (enc u) ≠ 0 := by
  classical
  intro hsum0
  let a : κ → BinaryField q := fun u => (BinaryField.equivBits hq).symm (enc u)
  have ha_inj : Function.Injective a := (BinaryField.equivBits hq).symm.injective.comp henc
  have hpow_zero (d : ℕ) (hd : d < r) : ∑ u ∈ T, a u ^ d = 0 := by
    apply (BinaryField.equivBits hq).injective
    rw [map_sum, map_zero]
    funext b
    have hidx : d * q + b.val < r * q := by
      have : (d + 1) * q ≤ r * q := Nat.mul_le_mul_right q hd
      have : d * q + q = (d + 1) * q := by ring
      omega
    have hcoord := congrFun hsum0 ⟨d * q + b.val, hidx⟩
    simp only [Finset.sum_apply, Pi.zero_apply] at hcoord ⊢
    rw [← hcoord]
    refine sum_congr rfl fun u _ => ?_
    exact (vandBit_eq_equivBits_pow hq (enc u) ⟨d, hd⟩ b).symm
  obtain ⟨u₀, hu₀⟩ := hT
  let P : Polynomial (BinaryField q) := ∏ u ∈ T.erase u₀, (Polynomial.X - Polynomial.C (a u))
  have hP_deg : P.natDegree < r := by
    have h1 : P.natDegree ≤ ∑ u ∈ T.erase u₀, (Polynomial.X - Polynomial.C (a u)).natDegree :=
      Polynomial.natDegree_prod_le _ _
    have h2 : ∀ u ∈ T.erase u₀, (Polynomial.X - Polynomial.C (a u)).natDegree ≤ 1 := fun u _ =>
      Polynomial.natDegree_X_sub_C (a u) ▸ le_rfl
    have h3 : P.natDegree ≤ #(T.erase u₀) := by
      calc P.natDegree ≤ ∑ _u ∈ T.erase u₀, 1 := h1.trans (sum_le_sum h2)
        _ = #(T.erase u₀) := by simp
    have hcard : #(T.erase u₀) = #T - 1 := card_erase_of_mem hu₀
    have hTpos : 1 ≤ #T := Finset.one_le_card.mpr ⟨u₀, hu₀⟩
    omega
  have hsum_eval_zero : ∑ u ∈ T, P.eval (a u) = 0 := by
    have heval (x : BinaryField q) :
        P.eval x = ∑ d ∈ range r, P.coeff d * x ^ d := by
      rw [Polynomial.eval_eq_sum_range' hP_deg]
    simp_rw [heval]
    rw [sum_comm]
    refine sum_eq_zero fun d hd => ?_
    rw [← Finset.mul_sum, hpow_zero d (mem_range.mp hd), mul_zero]
  have hsum_eval_eq : ∑ u ∈ T, P.eval (a u) = P.eval (a u₀) := by
    refine sum_eq_single u₀ (fun u hu hne => ?_) (fun h => absurd hu₀ h)
    simp only [P, Polynomial.eval_prod]
    refine prod_eq_zero (mem_erase.mpr ⟨hne, hu⟩) ?_
    simp
  have hne0 : P.eval (a u₀) ≠ 0 := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    refine Finset.prod_ne_zero_iff.mpr fun u hu => ?_
    have hne : u ≠ u₀ := (mem_erase.mp hu).1
    exact sub_ne_zero.mpr (fun heq => hne (ha_inj heq.symm))
  exact hne0 (hsum_eval_eq.symm.trans hsum_eval_zero)

private theorem isSmallBias_seedPowering {n N : ℕ} (hn : 2 ≤ n) :
    IsSmallBias ((N : ℝ) / (2 : ℝ) ^ (n / 2))
      ((PMF.uniformOfFintype (BitString n)).map (seedPowering n N)) := by
  set w := n / 2
  have hw : w ≠ 0 := by omega
  have h2w : 2 * w ≤ n := by omega
  have hhb := isSmallBias_powering (BinaryField.equivBits hw) (n := N)
  have hmono : ((N - 1 : ℕ) / Fintype.card (BinaryField w) : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ w := by
    rw [BinaryField.card hw]
    push_cast
    gcongr
    exact_mod_cast Nat.sub_le N 1
  have hsb := hhb.mono hmono
  -- Relate uniform `s : BitString n` to uniform `(s₁, s₂) : BitString w × BitString w`.
  let split : BitString n → BitString w × BitString w := fun s =>
    (fun i => if h : i.val < n then s ⟨i.val, h⟩ else false,
     fun i => if h : w + i.val < n then s ⟨w + i.val, h⟩ else false)
  let eval : BitString w × BitString w → BitString N := fun p =>
    ofList N (poweringWord (fieldTable w) N (List.ofFn p.1) (List.ofFn p.2))
  have hcomp : seedPowering n N = eval ∘ split := rfl
  -- Show `(uniformOfFintype (BitString n)).map split = uniformOfFintype (BitString w × BitString
  -- w)`.
  let emb : (Fin w ⊕ Fin w) ↪ Fin n :=
    { toFun := Sum.elim (fun i => ⟨i.val, by omega⟩) (fun i => ⟨w + i.val, by omega⟩)
      inj' := by
        rintro (i | i) (j | j) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h
        · exact congrArg Sum.inl (Fin.ext h)
        · omega
        · omega
        · exact congrArg Sum.inr (Fin.ext (by omega)) }
  let eqvProd : ((Fin w ⊕ Fin w) → Bool) ≃ BitString w × BitString w :=
    Equiv.sumArrowEquivProdArrow (Fin w) (Fin w) Bool
  have hsplit_eq (s : BitString n) : split s = eqvProd (fun a => s (emb a)) := by
    ext i
    · have hi : i.val < n := by omega
      simp [split, eqvProd, emb, hi]
      rfl
    · have hi : w + i.val < n := by omega
      simp [split, eqvProd, emb, hi]
      rfl
  intro S hS
  have hbias_eq : bias ((PMF.uniformOfFintype (BitString n)).map (seedPowering n N)) S =
      bias ((PMF.uniformOfFintype (BinaryField w × BinaryField w)).map
        (powering (BinaryField.equivBits hw) N)) S := by
    rw [bias_uniformOfFintype_map, bias_uniformOfFintype_map]
    have hsum1 : ∑ s : BitString n, chi ℝ S (seedPowering n N s) =
        2 ^ (n - 2 * w) * ∑ p : BitString w × BitString w, chi ℝ S (eval p) := by
      have h1 := sum_comp_emb emb (fun f => chi ℝ S (eval (eqvProd f)))
      have hcard_sum : Fintype.card (Fin w ⊕ Fin w) = 2 * w := by
        simp [Fintype.card_sum, Fintype.card_fin]; ring
      rw [Fintype.card_fin, hcard_sum] at h1
      calc ∑ s : BitString n, chi ℝ S (seedPowering n N s)
          = ∑ s : BitString n, chi ℝ S (eval (eqvProd (fun a => s (emb a)))) :=
            sum_congr rfl fun s _ => by rw [hcomp, Function.comp_apply, hsplit_eq]
        _ = 2 ^ (n - 2 * w) * ∑ f : (Fin w ⊕ Fin w) → Bool, chi ℝ S (eval (eqvProd f)) := h1
        _ = 2 ^ (n - 2 * w) * ∑ p : BitString w × BitString w, chi ℝ S (eval p) := by
            congr 1
            exact Fintype.sum_equiv eqvProd _ _ (fun _ => rfl)
    rw [Fintype.expect_eq_sum_div_card, hsum1, Fintype.expect_eq_sum_div_card]
    let eF : BinaryField w × BinaryField w ≃ BitString w × BitString w :=
      Equiv.prodCongr (BinaryField.equivBits hw).toEquiv (BinaryField.equivBits hw).toEquiv
    have hsum2 : ∑ p : BitString w × BitString w, chi ℝ S (eval p) =
        ∑ q : BinaryField w × BinaryField w,
          chi ℝ S (powering (BinaryField.equivBits hw) N q) := by
      symm
      refine Fintype.sum_equiv eF _ _ fun ⟨a, b⟩ => ?_
      simp [eval, eF, poweringWord_eq hw]
    rw [hsum2, card_bitString, Fintype.card_prod, BinaryField.card hw]
    push_cast
    have hpow_split : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 2 * w) * ((2 : ℝ) ^ w * (2 : ℝ) ^ w) := by
      rw [← pow_add, ← pow_add]
      congr 1; omega
    rw [hpow_split, mul_div_mul_left _ _ (by positivity)]
  rw [hbias_eq]
  exact hsb S hS

/-- Statistical distance of the joint output `z ↦ explicitBlockBits k₀ m ℓ n s (y^z)` (under
uniform seed `s`) from uniform on `BitString k₀ → BitString (m * ℓ)` for any injective family
`yFam : BitString k₀ → Fin k₀ → BitString n`. -/
theorem dist_explicitBlockBits_le {k₀ m ℓ n : ℕ} (hn : 2 ≤ n)
    (yFam : BitString k₀ → Fin k₀ → BitString n) (hy_inj : Function.Injective yFam) :
    let r := 2 ^ k₀ * (m * ℓ)
    let q := genFieldDeg k₀ m ℓ n
    dist ((PMF.uniformOfFintype (BitString n)).map
        fun s z => explicitBlockBits k₀ m ℓ n s (yFam z))
      (PMF.uniformOfFintype (BitString k₀ → BitString (m * ℓ))) ≤
      Real.sqrt ((2 : ℝ) ^ r) * ((r * q : ℝ) / (2 : ℝ) ^ (n / 2)) / 2 := by
  classical
  dsimp only
  set r := 2 ^ k₀ * (m * ℓ)
  set q := genFieldDeg k₀ m ℓ n
  have hq : q ≠ 0 := by simp [q, genFieldDeg]
  have hn_pos : 0 < n := by omega
  let κ := (Fin k₀ → BitString n) × Fin (m * ℓ)
  let c : κ → BitString (r * q) := fun u => vandBit q r (encIndex k₀ m ℓ n u.1 u.2)
  have hsb_raw := isSmallBias_seedPowering (n := n) (N := r * q) hn
  have hkwise : IsKWiseSmallBias r (((r * q : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2))
      (((PMF.uniformOfFintype (BitString n)).map (seedPowering n (r * q))).map
        fun sb u => c u ⬝ᵥ sb) :=
    hsb_raw.isKWiseSmallBias_map_dotProduct fun T hT hTr =>
      vandBit_kWise_indep hq _ (encIndex_injective hn_pos) T hT hTr
  -- Map `BitString k₀ × Fin (m * ℓ)` injectively into `κ`.
  let embT : (BitString k₀ × Fin (m * ℓ)) ↪ κ :=
    { toFun := fun p => (yFam p.1, p.2)
      inj' := by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
        have ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext (hy_inj h1) h2 }
  let T : Finset κ := univ.map embT
  have hT_card : #T = r := by
    simp [T, r, Fintype.card_prod, Fintype.card_fin]
  have hdist_T := hkwise.dist_map_restrict_le (T := T) hT_card.le
  rw [hT_card] at hdist_T
  -- Identify `(T → Bool)` with `BitString k₀ → BitString (m * ℓ)` via `Equiv`.
  let eT : (BitString k₀ × Fin (m * ℓ)) ≃ T :=
    Equiv.ofBijective (fun p => ⟨embT p, mem_map_of_mem embT (mem_univ p)⟩)
      ⟨fun p₁ p₂ h => embT.injective (congrArg Subtype.val h), fun ⟨u, hu⟩ => by
        obtain ⟨p, -, rfl⟩ := mem_map.mp hu; exact ⟨p, rfl⟩⟩
  let eOut : (T → Bool) ≃ (BitString k₀ → BitString (m * ℓ)) :=
    (Equiv.arrowCongr eT.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)
  have hmap_gen :
      (((PMF.uniformOfFintype (BitString n)).map (seedPowering n (r * q))).map
          (fun sb u => c u ⬝ᵥ sb) |>.map T.restrict).map eOut =
        (PMF.uniformOfFintype (BitString n)).map
          (fun s z => explicitBlockBits k₀ m ℓ n s (yFam z)) := by
    rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
    congr 1
  have hmap_unif :
      (PMF.uniformOfFintype (T → Bool)).map eOut =
        PMF.uniformOfFintype (BitString k₀ → BitString (m * ℓ)) := by
    ext f
    rw [PMF.map_apply, PMF.uniformOfFintype_apply,
      tsum_eq_single (eOut.symm f) (fun g hg => by
        have : f ≠ eOut g := fun h => hg (by rw [h, eOut.symm_apply_apply])
        simp [this])]
    simp [PMF.uniformOfFintype_apply, Fintype.card_congr eOut]
  have hdist_eq :
      dist ((PMF.uniformOfFintype (BitString n)).map
          fun s z => explicitBlockBits k₀ m ℓ n s (yFam z))
        (PMF.uniformOfFintype (BitString k₀ → BitString (m * ℓ))) ≤
      dist (((PMF.uniformOfFintype (BitString n)).map (seedPowering n (r * q))).map
          (fun sb u => c u ⬝ᵥ sb) |>.map T.restrict)
        (PMF.uniformOfFintype (T → Bool)) := by
    rw [← hmap_gen, ← hmap_unif]
    exact Cslib.Probability.PMF.dist_map_le _ _ eOut
  have hsqrt_le : Real.sqrt ((2 : ℝ) ^ r - 1) ≤ Real.sqrt ((2 : ℝ) ^ r) :=
    Real.sqrt_le_sqrt (by linarith)
  refine hdist_eq.trans (hdist_T.trans ?_)
  push_cast
  gcongr

/-- Product-distribution statistical distance bound: `dist (p × p) (q × q) ≤ 2 * dist p q`. -/
theorem dist_prod_self_le {α : Type*} [Fintype α] (p q : PMF α) :
    dist (p.bind fun a => p.map fun b => (a, b)) (q.bind fun a => q.map fun b => (a, b)) ≤
      2 * dist p q := by
  have happ (r : PMF α) (x : α × α) :
      ((r.bind fun a => r.map fun b => (a, b)) x).toReal = (r x.1).toReal * (r x.2).toReal := by
    rw [PMF.bind_apply, tsum_fintype, sum_eq_single x.1]
    · rw [PMF.map_apply, tsum_fintype, sum_eq_single x.2]
      · simp [ENNReal.toReal_mul]
      · intro b _ hb
        have : x ≠ (x.1, b) := fun h => hb (congrArg Prod.snd h).symm
        simp [this]
      · intro h; exact absurd (mem_univ x.2) h
    · intro a _ ha
      have h0 : (r.map fun b => (a, b)) x = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine sum_eq_zero fun b _ => ?_
        have : x ≠ (a, b) := fun h => ha (congrArg Prod.fst h).symm
        simp [this]
      rw [h0, mul_zero]
    · intro h; exact absurd (mem_univ x.1) h
  rw [Cslib.Probability.PMF.dist_eq, Cslib.Probability.PMF.dist_eq, Fintype.sum_prod_type]
  have hterm (a b : α) :
      |(p a).toReal * (p b).toReal - (q a).toReal * (q b).toReal| ≤
        |(p a).toReal - (q a).toReal| * (p b).toReal +
          (q a).toReal * |(p b).toReal - (q b).toReal| := by
    have hsplit : (p a).toReal * (p b).toReal - (q a).toReal * (q b).toReal =
        ((p a).toReal - (q a).toReal) * (p b).toReal +
          (q a).toReal * ((p b).toReal - (q b).toReal) := by ring
    rw [hsplit]
    calc _ ≤ |((p a).toReal - (q a).toReal) * (p b).toReal| +
            |(q a).toReal * ((p b).toReal - (q b).toReal)| := abs_add_le _ _
      _ = |(p a).toReal - (q a).toReal| * (p b).toReal +
            (q a).toReal * |(p b).toReal - (q b).toReal| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
            abs_of_nonneg ENNReal.toReal_nonneg]
  calc (∑ a, ∑ b, |((p.bind fun a => p.map fun b => (a, b)) (a, b)).toReal -
          ((q.bind fun a => q.map fun b => (a, b)) (a, b)).toReal|) / 2
      = (∑ a, ∑ b, |(p a).toReal * (p b).toReal - (q a).toReal * (q b).toReal|) / 2 := by
        simp_rw [happ]
    _ ≤ (∑ a, ∑ b, (|(p a).toReal - (q a).toReal| * (p b).toReal +
          (q a).toReal * |(p b).toReal - (q b).toReal|)) / 2 := by
        gcongr with a _ b _
        exact hterm a b
    _ = 2 * ((∑ a, |(p a).toReal - (q a).toReal|) / 2) := by
        simp_rw [sum_add_distrib, ← Finset.mul_sum, Cslib.Probability.PMF.sum_toReal, mul_one]
        rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
        ring

/-! ### Block-disjoint uniform union-size tail bound -/

/-- Collision set `{ (u, r) | ∃ u' < u, v u' r = v u r }` for `K` block-disjoint tuples. -/
@[expose] def blockColl {K m b : ℕ} (v : Fin K → Fin m → Fin b) : Finset (Fin K × Fin m) :=
  univ.filter fun p => ∃ u' : Fin K, u' < p.1 ∧ v u' p.2 = v p.1 p.2

/-- Exact union-plus-collision identity for `K` block-disjoint `m`-tuples:
`|⋃ u, {(r, v u r)}| + |blockColl v| = m * K`. -/
theorem card_blockUnion_add_card_blockColl {K m b : ℕ} (v : Fin K → Fin m → Fin b) :
    #(univ.biUnion fun u : Fin K => univ.image fun r : Fin m => (r, v u r)) + #(blockColl v) =
      m * K := by
  classical
  -- Decompose both terms per block `r : Fin m`.
  have hper_block (r : Fin m) :
      #(univ.image fun u : Fin K => v u r) + #{u : Fin K | ∃ u' : Fin K, u' < u ∧ v u' r = v u r} =
        K := by
    induction K with
    | zero => simp
    | succ K ih =>
      let vPrev : Fin K → Fin b := fun u => v u.castSucc r
      let x := v (Fin.last K) r
      set U : Finset (Fin b) := univ.image vPrev
      have hU_eq : (univ.image fun u : Fin (K + 1) => v u r) = insert x U := by
        ext a
        simp only [mem_image, mem_univ, true_and, mem_insert, U, vPrev, x]
        constructor
        · rintro ⟨u, rfl⟩
          refine Fin.lastCases (Or.inl rfl) (fun u' => Or.inr ⟨u', rfl⟩) u
        · rintro (rfl | ⟨u', rfl⟩)
          · exact ⟨Fin.last K, rfl⟩
          · exact ⟨u'.castSucc, rfl⟩
      let oldC := (univ.filter fun u : Fin (K + 1) => ∃ u' < u, v u' r = v u r).filter
        fun u => u ≠ Fin.last K
      let newC := (univ.filter fun u : Fin (K + 1) => ∃ u' < u, v u' r = v u r).filter
        fun u => u = Fin.last K
      have hsplit : #{u : Fin (K + 1) | ∃ u' < u, v u' r = v u r} = #oldC + #newC :=
        (card_filter_add_card_filter_not
          (s := univ.filter fun u : Fin (K + 1) => ∃ u' < u, v u' r = v u r)
          (fun u => u ≠ Fin.last K)).symm.trans (by simp [oldC, newC])
      have hold : #oldC = #{u : Fin K | ∃ u' : Fin K, u' < u ∧ vPrev u' = vPrev u} := by
        symm
        refine Finset.card_nbij Fin.castSucc ?_ ?_ ?_
        · intro u hu
          obtain ⟨u', hu'lt, hu'eq⟩ := (mem_filter.mp hu).2
          exact mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
            ⟨u'.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hu'lt, hu'eq⟩⟩,
            Fin.castSucc_ne_last u⟩)
        · intro _ _ _ _ h; exact Fin.castSucc_injective K h
        · intro u hu
          obtain ⟨huC, hne⟩ := mem_filter.mp (mem_coe.mp hu)
          obtain ⟨u', hu'lt, hu'eq⟩ := (mem_filter.mp huC).2
          have hu'ne : u' ≠ Fin.last K := ne_of_lt (lt_of_lt_of_le hu'lt (Fin.le_last _))
          refine ⟨u.castPred hne, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,
            ⟨u'.castPred hu'ne, Fin.castSucc_lt_castSucc_iff.mp
              (by simpa [Fin.castSucc_castPred] using hu'lt),
              by simpa [vPrev, Fin.castSucc_castPred] using hu'eq⟩⟩),
            Fin.castSucc_castPred u hne⟩
      have hnew_iff : x ∈ U ↔ Fin.last K ∈ newC := by
        simp only [newC, U, vPrev, x, mem_image, mem_univ, true_and, mem_filter, and_true]
        constructor
        · rintro ⟨u', hu'⟩; exact ⟨u'.castSucc, Fin.castSucc_lt_last u', hu'⟩
        · rintro ⟨u', hu'lt, hu'eq⟩
          have hu'ne : u' ≠ Fin.last K := ne_of_lt hu'lt
          exact ⟨u'.castPred hu'ne, by simpa [Fin.castSucc_castPred] using hu'eq⟩
      have hnew_card : #newC = if x ∈ U then 1 else 0 := by
        by_cases hx : x ∈ U
        · simp only [hx, ↓reduceIte]
          have hEq : newC = {Fin.last K} := by
            ext u; simp only [mem_singleton]
            exact ⟨fun h => (mem_filter.mp h).2, fun h => h ▸ hnew_iff.mp hx⟩
          rw [hEq, card_singleton]
        · simp only [hx, ↓reduceIte]
          have hEq : newC = ∅ := by
            ext u; simp only [notMem_empty, iff_false]
            intro hu
            have huLast : u = Fin.last K := (mem_filter.mp hu).2
            exact hx (hnew_iff.mpr (huLast ▸ hu))
          rw [hEq, card_empty]
      have hih : #U + #{u : Fin K | ∃ u' : Fin K, u' < u ∧ vPrev u' = vPrev u} = K :=
        ih (fun u r' => v u.castSucc r')
      rw [hU_eq, hsplit, hold, hnew_card]
      by_cases hx : x ∈ U
      · rw [insert_eq_of_mem hx]; simp only [hx, ↓reduceIte]; omega
      · rw [card_insert_of_notMem hx]; simp only [hx, ↓reduceIte]; omega
  have hunion_sum :
      #(univ.biUnion fun u : Fin K => univ.image fun r : Fin m => (r, v u r)) =
        ∑ r : Fin m, #(univ.image fun u : Fin K => v u r) := by
    have hEq : (univ.biUnion fun u : Fin K => univ.image fun r : Fin m => (r, v u r)) =
        univ.biUnion fun r : Fin m => (univ.image fun u : Fin K => v u r).image (r, ·) := by
      ext ⟨r, y⟩
      simp only [mem_biUnion, mem_univ, true_and, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨u, r', rfl, rfl⟩; exact ⟨r', v u r', ⟨u, rfl⟩, rfl, rfl⟩
      · rintro ⟨r', y', ⟨u, rfl⟩, rfl, rfl⟩; exact ⟨u, r', rfl, rfl⟩
    rw [hEq, card_biUnion]
    · refine sum_congr rfl fun r _ => card_image_of_injective _ fun _ _ h => congrArg Prod.snd h
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := mem_image.mp hp₁
      obtain ⟨_, _, hEq⟩ := mem_image.mp hp₂
      exact hne (congrArg Prod.fst hEq).symm
  have hcoll_sum :
      #(blockColl v) = ∑ r : Fin m, #{u : Fin K | ∃ u' : Fin K, u' < u ∧ v u' r = v u r} := by
    have hEq : blockColl v =
        univ.biUnion fun r : Fin m =>
          (univ.filter fun u : Fin K => ∃ u' < u, v u' r = v u r).image (·, r) := by
      ext ⟨u, r⟩
      simp [blockColl]
    rw [hEq, card_biUnion]
    · refine sum_congr rfl fun r _ => card_image_of_injective _ fun _ _ h => congrArg Prod.fst h
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := mem_image.mp hp₁
      obtain ⟨_, _, hEq⟩ := mem_image.mp hp₂
      exact hne (congrArg Prod.snd hEq).symm
  rw [hunion_sum, hcoll_sum, ← sum_add_distrib]
  simp_rw [hper_block]
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- Union-size tail bound for `K` independent uniform block-disjoint tuples
`v : Fin K → Fin m → Fin b` (`0 < b`):
`Pr[|⋃ u, {(r, v u r)}| = m * K - i] ≤ choose (m * K) i * (K / b) ^ i`. -/
theorem prob_blockUnion_eq_le {K m b i : ℕ} (hb : 0 < b) (hi : i ≤ m * K) :
    (#{v : Fin K → Fin m → Fin b |
        #(univ.biUnion fun u : Fin K => univ.image fun r : Fin m => (r, v u r)) = m * K - i} : ℝ) /
      (Fintype.card (Fin K → Fin m → Fin b) : ℝ) ≤
      ((m * K).choose i : ℝ) * ((K : ℝ) / (b : ℝ)) ^ i := by
  classical
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  -- Step 1: Bound `Pr[I ⊆ blockColl v] ≤ (K / b) ^ #I` by induction on `K`.
  have hfixed_I : ∀ (K' : ℕ) (I : Finset (Fin K' × Fin m)),
      (#{v : Fin K' → Fin m → Fin b | I ⊆ blockColl v} : ℝ) / ((b : ℝ) ^ m) ^ K' ≤
        ((K' : ℝ) / (b : ℝ)) ^ #I := by
    intro K'
    induction K' with
    | zero =>
      intro I
      have hI : I = ∅ := Finset.eq_empty_of_isEmpty I
      subst hI
      simp
    | succ K' ih =>
      intro I
      let IPrev : Finset (Fin K' × Fin m) := univ.filter fun p => (p.1.castSucc, p.2) ∈ I
      let J : Finset (Fin m) := univ.filter fun r => (Fin.last K', r) ∈ I
      have hI_card : #I = #IPrev + #J := by
        have hsplit := (card_filter_add_card_filter_not (s := I) (fun p => p.1 ≠ Fin.last K')).symm
        have h1 : #(I.filter fun p => p.1 ≠ Fin.last K') = #IPrev := by
          symm
          refine Finset.card_nbij (fun p : Fin K' × Fin m => (p.1.castSucc, p.2)) ?_ ?_ ?_
          · intro p hp
            exact mem_coe.mpr (mem_filter.mpr ⟨(mem_filter.mp hp).2, Fin.castSucc_ne_last p.1⟩)
          · intro p₁ _ p₂ _ h
            cases p₁; cases p₂
            simp only [Prod.mk.injEq] at h
            exact Prod.ext (Fin.castSucc_injective K' h.1) h.2
          · intro q hq
            obtain ⟨hqI, hne⟩ := mem_filter.mp (mem_coe.mp hq)
            refine ⟨(q.1.castPred hne, q.2), mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩),
              Prod.ext (Fin.castSucc_castPred q.1 hne) rfl⟩
            simpa [Fin.castSucc_castPred] using hqI
        have h2 : #(I.filter fun p => ¬p.1 ≠ Fin.last K') = #J := by
          symm
          refine Finset.card_nbij (fun r : Fin m => (Fin.last K', r)) ?_ ?_ ?_
          · intro r hr
            exact mem_coe.mpr (mem_filter.mpr ⟨(mem_filter.mp hr).2, not_not.mpr rfl⟩)
          · intro _ _ _ _ h; exact congrArg Prod.snd h
          · intro q hq
            obtain ⟨hqI, heq⟩ := mem_filter.mp (mem_coe.mp hq)
            rw [not_not] at heq
            exact ⟨q.2, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, heq ▸ hqI⟩),
              Prod.ext heq.symm rfl⟩
        rw [hsplit, h1, h2]
      let eqv : (Fin (K' + 1) → Fin m → Fin b) ≃ (Fin K' → Fin m → Fin b) × (Fin m → Fin b) :=
        { toFun := fun v => (fun u => v u.castSucc, v (Fin.last K'))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun v => by
            funext u
            refine Fin.lastCases ?_ ?_ u
            · simp
            · intro u'; simp
          right_inv := fun p => by ext <;> simp }
      have hcard_split :
          #{v : Fin (K' + 1) → Fin m → Fin b | I ⊆ blockColl v} ≤
            #{vPrev : Fin K' → Fin m → Fin b | IPrev ⊆ blockColl vPrev} *
              (K' ^ #J * b ^ (m - #J)) := by
        have hsub :
            (univ.filter fun v : Fin (K' + 1) → Fin m → Fin b => I ⊆ blockColl v).image eqv ⊆
              (univ.filter fun vPrev : Fin K' → Fin m → Fin b => IPrev ⊆ blockColl vPrev).biUnion
                fun vPrev =>
                  (univ.filter fun vLast : Fin m → Fin b =>
                    ∀ r ∈ J, vLast r ∈ univ.image fun u : Fin K' => vPrev u r).image
                      (vPrev, ·) := by
          intro p hp
          obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
          have hIsub := (mem_filter.mp hv).2
          refine mem_biUnion.mpr ⟨(eqv v).1, mem_filter.mpr ⟨mem_univ _, ?_⟩,
            mem_image.mpr ⟨(eqv v).2, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩⟩
          · intro q hq
            have hmem := hIsub (mem_filter.mp hq).2
            obtain ⟨u', hu'lt, hu'eq⟩ := (mem_filter.mp hmem).2
            have hu'ne : u' ≠ Fin.last K' :=
              ne_of_lt (lt_of_lt_of_le hu'lt (Fin.le_last _))
            exact mem_filter.mpr ⟨mem_univ _, ⟨u'.castPred hu'ne,
              Fin.castSucc_lt_castSucc_iff.mp (by simpa [Fin.castSucc_castPred] using hu'lt),
              by simpa [eqv, Fin.castSucc_castPred] using hu'eq⟩⟩
          · intro r hr
            have hmem := hIsub (mem_filter.mp hr).2
            obtain ⟨u', hu'lt, hu'eq⟩ := (mem_filter.mp hmem).2
            have hu'ne : u' ≠ Fin.last K' := ne_of_lt hu'lt
            exact mem_image.mpr ⟨u'.castPred hu'ne, mem_univ _,
              by simpa [eqv, Fin.castSucc_castPred] using hu'eq⟩
        have hfiber (vPrev : Fin K' → Fin m → Fin b) :
            #{vLast : Fin m → Fin b |
                ∀ r ∈ J, vLast r ∈ univ.image fun u : Fin K' => vPrev u r} ≤
              K' ^ #J * b ^ (m - #J) := by
          have hpi :
              (univ.filter fun vLast : Fin m → Fin b =>
                ∀ r ∈ J, vLast r ∈ univ.image fun u : Fin K' => vPrev u r) =
              Fintype.piFinset fun r : Fin m =>
                if r ∈ J then univ.image fun u : Fin K' => vPrev u r else univ := by
            ext vLast
            simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
            refine ⟨fun h r => ?_, fun h r hr => ?_⟩
            · split_ifs with hr
              · exact h r hr
              · exact mem_univ _
            · have hr' := h r; simpa [hr] using hr'
          rw [hpi, Fintype.card_piFinset]
          have hle_prod :
              ∏ r : Fin m, #(if r ∈ J then univ.image fun u : Fin K' => vPrev u r else univ) ≤
                ∏ r : Fin m, (if r ∈ J then K' else b) := by
            refine Finset.prod_le_prod fun r _ => ?_
            split_ifs
            · exact card_image_le.trans (by simp)
            · simp
          refine hle_prod.trans_eq ?_
          rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter]
          have hcompl : #(univ.filter fun r : Fin m => r ∉ J) = m - #J := by
            have hadd := card_filter_add_card_filter_not (s :=
              (univ : Finset (Fin m))) (fun r => r ∈ J)
            rw [filter_mem_eq_inter, univ_inter, card_univ, Fintype.card_fin] at hadd
            omega
          rw [hcompl]
        calc #{v : Fin (K' + 1) → Fin m → Fin b | I ⊆ blockColl v}
            = #((univ.filter fun v : Fin (K' + 1) → Fin m → Fin b => I ⊆ blockColl v).image eqv) :=
              (card_image_of_injective _ eqv.injective).symm
          _ ≤ ∑ vPrev ∈ univ.filter (fun vPrev : Fin K' → Fin m → Fin b => IPrev ⊆ blockColl vPrev),
                #((univ.filter fun vLast : Fin m → Fin b =>
                    ∀ r ∈ J, vLast r ∈ univ.image fun u : Fin K' => vPrev u r).image (vPrev, ·)) :=
              (card_le_card hsub).trans card_biUnion_le
          _ ≤ ∑ _vPrev ∈ univ.filter (fun vPrev : Fin K' → Fin m →
            Fin b => IPrev ⊆ blockColl vPrev),
                (K' ^ #J * b ^ (m - #J)) :=
              sum_le_sum fun vPrev _ => by
                rw [card_image_of_injective _ fun _ _ h => congrArg Prod.snd h]
                exact hfiber vPrev
          _ = #{vPrev : Fin K' → Fin m → Fin b | IPrev ⊆ blockColl vPrev} *
                (K' ^ #J * b ^ (m - #J)) := by rw [sum_const, smul_eq_mul]
      have hJ_le : #J ≤ m := (card_le_univ J).trans_eq (Fintype.card_fin m)
      have hratio_J : ((K' : ℝ) ^ #J * (b : ℝ) ^ (m - #J)) / (b : ℝ) ^ m =
          ((K' : ℝ) / (b : ℝ)) ^ #J := by
        have hbm : (b : ℝ) ^ m = (b : ℝ) ^ #J * (b : ℝ) ^ (m - #J) := by
          rw [← pow_add, Nat.add_sub_of_le hJ_le]
        rw [hbm, mul_div_mul_right _ _ (pow_pos hb_pos _).ne', div_pow]
      have hmono_K : ((K' : ℝ) / (b : ℝ)) ≤ (((K' + 1 : ℕ) : ℝ) / (b : ℝ)) := by
        gcongr; exact_mod_cast Nat.le_succ K'
      calc (#{v : Fin (K' + 1) → Fin m → Fin b | I ⊆ blockColl v} : ℝ) /
              ((b : ℝ) ^ m) ^ (K' + 1)
          ≤ ((#{vPrev : Fin K' → Fin m → Fin b | IPrev ⊆ blockColl vPrev} : ℝ) *
              ((K' : ℝ) ^ #J * (b : ℝ) ^ (m - #J))) / (((b : ℝ) ^ m) ^ K' * (b : ℝ) ^ m) := by
            rw [pow_succ]
            gcongr
            exact_mod_cast hcard_split
        _ = ((#{vPrev : Fin K' → Fin m → Fin b | IPrev ⊆ blockColl vPrev} : ℝ) /
              ((b : ℝ) ^ m) ^ K') * (((K' : ℝ) ^ #J * (b : ℝ) ^ (m - #J)) / (b : ℝ) ^ m) := by
            ring
        _ ≤ ((K' : ℝ) / (b : ℝ)) ^ #IPrev * ((K' : ℝ) / (b : ℝ)) ^ #J := by
            rw [hratio_J]
            exact mul_le_mul_of_nonneg_right (ih IPrev) (by positivity)
        _ = ((K' : ℝ) / (b : ℝ)) ^ #I := by rw [← pow_add, ← hI_card]
        _ ≤ (((K' + 1 : ℕ) : ℝ) / (b : ℝ)) ^ #I :=
            pow_le_pow_left₀ (by positivity) hmono_K #I
  -- Step 2: Union bound over all `choose (m * K) i` subsets `I` of size `i`.
  have hsub :
      (univ.filter fun v : Fin K → Fin m → Fin b =>
          #(univ.biUnion fun u : Fin K => univ.image fun r : Fin m => (r, v u r)) = m * K - i) ⊆
        ((univ : Finset (Fin K × Fin m)).powersetCard i).biUnion fun I =>
          univ.filter fun v => I ⊆ blockColl v := by
    intro v hv
    have hunion := (mem_filter.mp hv).2
    have hcoll_card : #(blockColl v) = i := by
      have hadd := card_blockUnion_add_card_blockColl v
      omega
    exact mem_biUnion.mpr ⟨blockColl v, mem_powersetCard.mpr ⟨subset_univ _, hcoll_card⟩,
      mem_filter.mpr ⟨mem_univ v, subset_rfl⟩⟩
  have hcard_tot : (Fintype.card (Fin K → Fin m → Fin b) : ℝ) = ((b : ℝ) ^ m) ^ K := by
    simp [Fintype.card_fin]
  rw [hcard_tot]
  calc (#{v : Fin K → Fin m → Fin b |
          #(univ.biUnion fun u : Fin K => univ.image fun r : Fin m => (r, v u r)) =
            m * K - i} : ℝ) /
        ((b : ℝ) ^ m) ^ K
      ≤ (∑ I ∈ (univ : Finset (Fin K × Fin m)).powersetCard i,
          (#{v : Fin K → Fin m → Fin b | I ⊆ blockColl v} : ℝ)) / ((b : ℝ) ^ m) ^ K := by
        gcongr
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ = ∑ I ∈ (univ : Finset (Fin K × Fin m)).powersetCard i,
          (#{v : Fin K → Fin m → Fin b | I ⊆ blockColl v} : ℝ) / ((b : ℝ) ^ m) ^ K :=
        sum_div _ _ _
    _ ≤ ∑ I ∈ (univ : Finset (Fin K × Fin m)).powersetCard i, ((K : ℝ) / (b : ℝ)) ^ i := by
        refine sum_le_sum fun I hI => ?_
        have hIc := (mem_powersetCard.mp hI).2
        simpa [hIc] using hfixed_I K I
    _ = ((m * K).choose i : ℝ) * ((K : ℝ) / (b : ℝ)) ^ i := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, mul_comm K m, nsmul_eq_mul]

end Papers.toc_v006a010
