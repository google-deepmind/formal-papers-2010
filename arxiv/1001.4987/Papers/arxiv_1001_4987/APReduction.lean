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

public import CslibFrontier.Computability.Complexity.Classes.FPRAS
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Iteration
public import CslibFrontier.Probability.IID
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Probabilistic.Adaptive
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Approximation-preserving reductions and FP

This module defines polynomial-time counting functions `FP`, exponential-factor randomized
approximation schemes (`ApproxExp`, `IsRASOracle`), and approximation-preserving reductions
(`APReducible`, `APEquiv`) in the sense of Dyer–Goldberg–Greenhill–Jerrum (2004).

It establishes reflexivity (for polynomially bit-bounded counting functions), transitivity,
closure of `Cslib.Complexity.FPRAS` under `APReducible` (via median amplification), and the
general single-query reduction builder `APReducible.of_approx_polyTime`.

## Main definitions

* `Papers.arxiv_1001_4987.FP`: counting functions computable in polynomial time.
* `Papers.arxiv_1001_4987.ApproxExp`: multiplicative `exp (±1/p)` approximation.
* `Papers.arxiv_1001_4987.IsRASOracle`: stateless randomized approximation scheme oracle.
* `Papers.arxiv_1001_4987.ValidAPQueries`: syntactic validity and query-length bound for
  AP-reduction oracle queries.
* `Papers.arxiv_1001_4987.APReducible`, `Papers.arxiv_1001_4987.APEquiv`:
  approximation-preserving reducibility and interreducibility (`≤_AP`, `≡_AP`).

## Main results

* `Papers.arxiv_1001_4987.APReducible.of_mem_FP`, `.refl`, `.trans`, `.mem_FPRAS`,
  `.of_approx_polyTime`: closure and construction theorems for AP-reductions.
-/

public section

namespace Papers.arxiv_1001_4987

open Cslib Cslib.Complexity Cslib.Probability
open Turing.MultiTapeTM

section FPAndApprox

variable {α β γ : Type}

/-- Counting functions computable exactly in deterministic polynomial time. -/
@[expose] def FP (enc : α ↪ List Bool) : Set (α → ℕ) :=
  {f | ComputableInPolyTime f enc encNat}

/-- `y` approximates `c` within multiplicative factor `exp (1 / p)`:
`exp (-(1 / p)) * c ≤ y ≤ exp (1 / p) * c`. For `c = 0`, this forces `y = 0`. -/
@[expose] def ApproxExp (c p y : ℕ) : Prop :=
  Real.exp (-(1 / (p : ℝ))) * c ≤ y ∧ (y : ℝ) ≤ Real.exp (1 / (p : ℝ)) * c

/-- A counting function has polynomially bounded binary output length. -/
@[expose] def HasPolyBitLength (enc : α ↪ List Bool) (f : α → ℕ) : Prop :=
  ∃ B : α → ℕ, ComputableInPolyTime B enc encUnary ∧ ∀ x, (encNat (f x)).length ≤ B x

theorem ApproxExp.eq_zero_of_zero {p y : ℕ} (h : ApproxExp 0 p y) : y = 0 := by
  have h2 := h.2
  simp only [Nat.cast_zero, mul_zero, Nat.cast_nonpos] at h2
  exact h2

theorem ApproxExp.of_eq {c p y : ℕ} (h : y = c) : ApproxExp c p y := by
  subst h
  have hx : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  constructor
  · have h1 : Real.exp (-(1 / (p : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Nat.cast_nonneg (α := ℝ) y]
  · have h2 : (1 : ℝ) ≤ Real.exp (1 / (p : ℝ)) := Real.one_le_exp hx
    nlinarith [Nat.cast_nonneg (α := ℝ) y]

theorem ApproxExp.mono_prec {c p q y : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (h : ApproxExp c q y) : ApproxExp c p y := by
  have hle : (1 : ℝ) / q ≤ 1 / p :=
    one_div_le_one_div_of_le (by exact_mod_cast hp) (by exact_mod_cast hpq)
  constructor
  · calc Real.exp (-(1 / (p : ℝ))) * c
        ≤ Real.exp (-(1 / (q : ℝ))) * c := by gcongr
      _ ≤ y := h.1
  · calc (y : ℝ) ≤ Real.exp (1 / (q : ℝ)) * c := h.2
      _ ≤ Real.exp (1 / (p : ℝ)) * c := by gcongr

/-- If `|y - c| ≤ c / (p + 1)` for `p > 0`, then `ApproxExp c p y`. -/
theorem ApproxExp.of_abs_le_div_succ {c p y : ℕ} (hp : 0 < p)
    (h : |(y : ℝ) - c| ≤ (c : ℝ) / (p + 1 : ℕ)) : ApproxExp c p y := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  rw [abs_le] at h
  have h1 : (1 : ℝ) + 1 / p ≤ Real.exp (1 / (p : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (p : ℝ))]
  have h2 : Real.exp (-(1 / (p : ℝ))) ≤ (p : ℝ) / (p + 1) := by
    rw [Real.exp_neg]
    have hinv : (1 + 1 / (p : ℝ))⁻¹ = (p : ℝ) / (p + 1) := by field_simp
    rw [← hinv]
    exact inv_anti₀ (by positivity) h1
  have hsub : (p : ℝ) / (p + 1) * c = (c : ℝ) - (c : ℝ) / (p + 1 : ℕ) := by
    push_cast; field_simp; ring
  have hadd : (c : ℝ) + (c : ℝ) / (p + 1 : ℕ) ≤ (1 + 1 / (p : ℝ)) * c := by
    push_cast
    have hd : (1 : ℝ) / ((p : ℝ) + 1) ≤ 1 / p :=
      one_div_le_one_div_of_le hpR (by linarith)
    nlinarith [div_eq_mul_one_div (c : ℝ) ((p : ℝ) + 1), div_eq_mul_one_div (c : ℝ) (p : ℝ)]
  constructor
  · calc Real.exp (-(1 / (p : ℝ))) * c
        ≤ (p : ℝ) / (p + 1) * c := by gcongr
      _ = (c : ℝ) - (c : ℝ) / (p + 1 : ℕ) := hsub
      _ ≤ y := by linarith [h.1]
  · calc (y : ℝ) ≤ (c : ℝ) + (c : ℝ) / (p + 1 : ℕ) := by linarith [h.2]
      _ ≤ (1 + 1 / (p : ℝ)) * c := hadd
      _ ≤ Real.exp (1 / (p : ℝ)) * c := by gcongr

/-- Rounding a rational `ApproxWithin c (2 * p + 2) num den` estimate to the nearest natural
number `(2 * num + den) / (2 * den)` yields an integer `ApproxExp c p` estimate. -/
theorem ApproxExp.of_approxWithin_round {c p num den : ℕ} (hp : 0 < p)
    (h : ApproxWithin c (2 * p + 2) num den) :
    ApproxExp c p ((2 * num + den) / (2 * den)) := by
  obtain ⟨hden, hle⟩ := h
  set y := (2 * num + den) / (2 * den)
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
  have h2den : 0 < 2 * den := by omega
  have hq_lo : 2 * den * y ≤ 2 * num + den := Nat.mul_div_le _ _
  have hq_hi : 2 * num + den < 2 * den * (y + 1) := by
    have hlt := Nat.lt_div_mul_add (a := 2 * num + den) h2den
    have hcomm : 2 * den * (y + 1) = y * (2 * den) + 2 * den := by ring
    rw [hcomm]
    exact hlt
  have hy_diff : |(y : ℝ) - (num : ℝ) / den| ≤ 1 / 2 := by
    rw [abs_le]
    have hloR : (2 * den * y : ℝ) ≤ 2 * num + den := by exact_mod_cast hq_lo
    have hhiR : (2 * num + den : ℝ) < 2 * den * (y + 1) := by exact_mod_cast hq_hi
    constructor
    · rw [le_sub_iff_add_le]; field_simp; linarith
    · rw [sub_le_iff_le_add]; field_simp; linarith
  by_cases hc : c ≤ p
  · have hlt : |(num : ℝ) / den - c| < 1 / 2 := by
      have hcR : (c : ℝ) ≤ p := by exact_mod_cast hc
      have hden2 : (0 : ℝ) < (2 * p + 2 : ℕ) := by positivity
      calc |(num : ℝ) / den - c|
          ≤ (c : ℝ) / (2 * p + 2 : ℕ) := hle
        _ ≤ (p : ℝ) / (2 * p + 2 : ℕ) := by gcongr
        _ < 1 / 2 := by
          rw [div_lt_div_iff₀ hden2 (by norm_num)]
          push_cast; linarith
    have hyc : y = c := by
      rw [abs_lt] at hlt
      have hlo : (2 * c * den : ℝ) < 2 * num + den := by
        have := hlt.1; field_simp at this; linarith
      have hhi : (2 * num + den : ℝ) < 2 * (c + 1) * den := by
        have := hlt.2; field_simp at this; linarith
      have hloN : 2 * c * den ≤ 2 * num + den := by exact_mod_cast hlo.le
      have hhiN : 2 * num + den < 2 * (c + 1) * den := by exact_mod_cast hhi
      have hge : c ≤ y := (Nat.le_div_iff_mul_le h2den).mpr (by linarith)
      have hlt' : y < c + 1 := (Nat.div_lt_iff_lt_mul h2den).mpr (by linarith)
      omega
    exact ApproxExp.of_eq hyc
  · push Not at hc
    have hcp1 : (p + 1 : ℕ) ≤ c := hc
    have hhalf : (1 : ℝ) / 2 ≤ (c : ℝ) / (2 * p + 2 : ℕ) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : ((p + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast hcp1
      push_cast at *; linarith
    have htri : |(y : ℝ) - c| ≤ (c : ℝ) / (p + 1 : ℕ) := by
      have h1 := abs_sub_le (y : ℝ) ((num : ℝ) / den) (c : ℝ)
      have h2 : (c : ℝ) / (2 * p + 2 : ℕ) + (c : ℝ) / (2 * p + 2 : ℕ) =
          (c : ℝ) / (p + 1 : ℕ) := by
        push_cast; field_simp; ring
      linarith
    exact ApproxExp.of_abs_le_div_succ hp htri

/-- An `ApproxExp c (2 * p) y` estimate yields `ApproxWithin c p y 1`. -/
theorem ApproxExp.approxWithin_of_two_mul {c p y : ℕ} (hp : 0 < p)
    (h : ApproxExp c (2 * p) y) : ApproxWithin c p y 1 := by
  refine ⟨Nat.one_pos, ?_⟩
  simp only [Nat.cast_one, div_one]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hx : (1 : ℝ) / ((2 * p : ℕ) : ℝ) ≤ 1 / 2 := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h1mx : (0 : ℝ) < 1 - (1 : ℝ) / ((2 * p : ℕ) : ℝ) := by linarith
  have hexp_hi : Real.exp ((1 : ℝ) / ((2 * p : ℕ) : ℝ)) ≤ 1 + 1 / (p : ℝ) := by
    have hneg : 1 - (1 : ℝ) / ((2 * p : ℕ) : ℝ) ≤
        Real.exp (-((1 : ℝ) / ((2 * p : ℕ) : ℝ))) := by
      linarith [Real.add_one_le_exp (-((1 : ℝ) / ((2 * p : ℕ) : ℝ)))]
    have hinv : Real.exp ((1 : ℝ) / ((2 * p : ℕ) : ℝ)) ≤
        (1 - (1 : ℝ) / ((2 * p : ℕ) : ℝ))⁻¹ := by
      rw [← inv_inv (Real.exp _), ← Real.exp_neg]
      exact inv_anti₀ h1mx hneg
    refine hinv.trans ?_
    rw [inv_le_iff_one_le_mul₀ h1mx]
    push_cast
    have hmul : (1 + 1 / (p : ℝ)) * (1 - 1 / (2 * (p : ℝ))) =
        1 + ((p : ℝ) - 1) / (2 * (p : ℝ) ^ 2) := by
      field_simp; ring
    rw [hmul]
    have hnum : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have hden : (0 : ℝ) ≤ 2 * (p : ℝ) ^ 2 := by positivity
    linarith [div_nonneg hnum hden]
  have hexp_lo : 1 - 1 / (p : ℝ) ≤ Real.exp (-((1 : ℝ) / ((2 * p : ℕ) : ℝ))) := by
    have hneg := Real.add_one_le_exp (-((1 : ℝ) / ((2 * p : ℕ) : ℝ)))
    push_cast at *
    have : (1 : ℝ) / (2 * p) ≤ 1 / p :=
      one_div_le_one_div_of_le hpR (by linarith)
    linarith
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  rw [abs_le]
  constructor
  · have h1 := h.1
    have hmul : (1 - 1 / (p : ℝ)) * c ≤
        Real.exp (-((1 : ℝ) / ((2 * p : ℕ) : ℝ))) * c := by gcongr
    have : (1 - 1 / (p : ℝ)) * c = (c : ℝ) - (c : ℝ) / p := by ring
    linarith
  · have h2 := h.2
    have hmul : Real.exp ((1 : ℝ) / ((2 * p : ℕ) : ℝ)) * c ≤ (1 + 1 / (p : ℝ)) * c := by gcongr
    have : (1 + 1 / (p : ℝ)) * c = (c : ℝ) + (c : ℝ) / p := by ring
    linarith

/-- Length bound for an `ApproxExp c p y` estimate when `p ≥ 1`: `y ≤ 3 * c`. -/
theorem ApproxExp.le_three_mul {c p y : ℕ} (hp : 0 < p) (h : ApproxExp c p y) :
    y ≤ 3 * c := by
  have h1 : (1 : ℝ) / p ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hp)]
    exact_mod_cast hp
  have hexp : Real.exp (1 / (p : ℝ)) ≤ 3 :=
    (Real.exp_le_exp.mpr h1).trans Real.exp_one_lt_three.le
  have hy : (y : ℝ) ≤ 3 * c :=
    h.2.trans (mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg c))
  exact_mod_cast hy

theorem length_encNat_eq_size (n : ℕ) : (encNat n).length = n.size := by
  change n.bits.length = n.size
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    by_cases h : b = false ∧ n = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · rw [Nat.bits_append_bit n b (fun hn =>
        Bool.eq_true_of_not_eq_false fun hb => h ⟨hb, hn⟩)]
      have hpos : 0 < Nat.bit b n := by
        rcases b with _ | _
        · have : n ≠ 0 := fun hn => h ⟨rfl, hn⟩
          simp [Nat.bit]; omega
        · simp [Nat.bit]
      rw [List.length_cons, ih, Nat.size_bit hpos.ne']

theorem length_encNat_le_of_approxExp {c p y : ℕ} (hp : 0 < p) (h : ApproxExp c p y) :
    (encNat y).length ≤ (encNat c).length + 2 := by
  have hy := h.le_three_mul hp
  rw [length_encNat_eq_size, length_encNat_eq_size]
  have hlt : y < 2 ^ (c.size + 2) := by
    calc y ≤ 3 * c := hy
      _ < 4 * 2 ^ c.size := by
        have hcs : c < 2 ^ c.size := Nat.lt_size_self c
        omega
      _ = 2 ^ (c.size + 2) := by ring
  exact Nat.size_le.mpr hlt

end FPAndApprox

section APReducibility

variable {α β γ : Type}

/-- Evaluate a `WordOracleComp Unit` program against a stateless randomized word oracle `O`. -/
noncomputable def evalWordOracle (O : List Bool → PMF (List Bool))
    (prog : WordOracleComp Unit γ) : PMF γ :=
  (ProbOracleComp.runWith (fun q () => (O q.2).map (·, ())) prog ()).map Prod.fst

/-- A stateless randomized word oracle `O` is a randomized approximation scheme (RAS) for
`(encB, g)` if for every `y : β` and `p > 0`, `O (encPair encB encUnary (y, p))` outputs
`encNat Y` with `ApproxExp (g y) p Y` with probability at least `3 / 4`. -/
@[expose] def IsRASOracle (encB : β ↪ List Bool) (g : β → ℕ)
    (O : List Bool → PMF (List Bool)) : Prop :=
  ∀ (y : β) (p : ℕ), 0 < p →
    (3 / 4 : ℝ) ≤ ((O (encPair encB encUnary (y, p))).toOuterMeasure
      {w | ∃ Y : ℕ, w = encNat Y ∧ ApproxExp (g y) p Y}).toReal

/-- Syntactic validity of AP-reduction queries: every external oracle call is an encoded pair
`(y, r)` with `0 < r` and encoded length at most `bound`. -/
def ValidAPQueries (encB : β ↪ List Bool) (bound : ℕ) :
    WordOracleComp Unit γ → Prop
  | .pure _ => True
  | .liftBind (.inl _) cont => ∀ i, ValidAPQueries encB bound (cont i)
  | .liftBind (.inr ((), w)) cont =>
      (∃ y r, 0 < r ∧ w = encPair encB encUnary (y, r) ∧
        (encPair encB encUnary (y, r)).length ≤ bound) ∧
      ∀ ans, ValidAPQueries encB bound (cont ans)

/-- **Approximation-preserving reduction** (`f ≤_AP g`) in the sense of
Dyer–Goldberg–Greenhill–Jerrum (2004): a strict oracle PPT machine `M` on `(x, p)` (with `p` in
unary representing `ε = 1 / p`) whose oracle calls are all valid `(y, r)` queries with
polynomially bounded size and inverse error `r`, and which is a RAS for `f` whenever the oracle
is a RAS for `g`. -/
@[expose] def APReducible (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (f : α → ℕ) (g : β → ℕ) : Prop :=
  ∃ (M : α × ℕ → WordOracleComp Unit ℕ) (c d : ℕ),
    IsOraclePPTOn (encPair encA encUnary) encNat M ∧
    (∀ x p, 0 < p →
      ValidAPQueries encB (c * ((encPair encA encUnary (x, p)).length + 1) ^ d) (M (x, p))) ∧
    ∀ O, IsRASOracle encB g O → ∀ x p, 0 < p →
      (3 / 4 : ℝ) ≤ ((evalWordOracle O (M (x, p))).toOuterMeasure
        {Y | ApproxExp (f x) p Y}).toReal

/-- Approximation-preserving interreducibility (`f ≡_AP g`). -/
@[expose] def APEquiv (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (f : α → ℕ) (g : β → ℕ) : Prop :=
  APReducible encA encB f g ∧ APReducible encB encA g f

theorem APEquiv.symm {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : α → ℕ} {g : β → ℕ}
    (h : APEquiv encA encB f g) : APEquiv encB encA g f :=
  ⟨h.2, h.1⟩

/-! ### Structural lemmas for `evalWordOracle` and `ValidAPQueries` -/

theorem evalWordOracle_pure (O : List Bool → PMF (List Bool)) (a : γ) :
    evalWordOracle O (pure a) = PMF.pure a := by
  simp [evalWordOracle, ProbOracleComp.runWith_pure]

theorem evalWordOracle_map (O : List Bool → PMF (List Bool)) {δ : Type}
    (f : γ → δ) (prog : WordOracleComp Unit γ) :
    evalWordOracle O (f <$> prog) = (evalWordOracle O prog).map f := by
  simp [evalWordOracle, ProbOracleComp.runWith_map, PMF.map_comp, Function.comp_def]

theorem evalWordOracle_bind (O : List Bool → PMF (List Bool)) {δ : Type}
    (prog : WordOracleComp Unit γ) (k : γ → WordOracleComp Unit δ) :
    evalWordOracle O (prog >>= k) =
      (evalWordOracle O prog).bind fun a => evalWordOracle O (k a) := by
  simp only [evalWordOracle, ProbOracleComp.runWith_bind, PMF.map_bind, PMF.bind_map,
    Function.comp_def]

theorem evalWordOracle_query (O : List Bool → PMF (List Bool)) (w : List Bool) :
    evalWordOracle O (ProbOracleComp.query
      (spec := fun _ : Unit × List Bool => List Bool) ((), w)) = O w := by
  simp only [evalWordOracle, ProbOracleComp.runWith_query, PMF.map_comp, Function.comp_def]
  exact PMF.map_id (O w)

theorem evalWordOracle_sample (O : List Bool → PMF (List Bool)) (p : ProbComp γ) :
    evalWordOracle O (ProbOracleComp.sample p) = ProbComp.eval p := by
  simp only [evalWordOracle, ProbOracleComp.runWith_sample, PMF.map_comp, Function.comp_def]
  exact PMF.map_id (ProbComp.eval p)

theorem evalWordOracle_interpret (O : List Bool → PMF (List Bool))
    (handler : Unit × List Bool → WordOracleComp Unit (List Bool))
    (prog : WordOracleComp Unit γ) :
    evalWordOracle O
      (OracleComp.interpret
        (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n)) handler)
        prog) =
    evalWordOracle (fun w => evalWordOracle O (handler ((), w))) prog := by
  unfold evalWordOracle
  have h1 := ProbOracleComp.runWith_interpret_sumHandler
    (oracle := fun (q : Unit × List Bool) () => (O q.2).map (·, ())) handler prog ()
  rw [h1]
  congr 1
  congr 1
  funext q s
  cases s
  cases q with
  | mk u w =>
    cases u
    simp only [ProbOracleComp.runWith_readOnly, PMF.map_comp, Function.comp_def]

theorem validAPQueries_pure (encB : β ↪ List Bool) (B : ℕ) (a : γ) :
    ValidAPQueries encB B (pure a) := trivial

theorem validAPQueries_mono {encB : β ↪ List Bool} {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂)
    {prog : WordOracleComp Unit γ} (h : ValidAPQueries encB B₁ prog) :
    ValidAPQueries encB B₂ prog := by
  induction prog with
  | pure a => trivial
  | liftBind q cont ih =>
    cases q with
    | inl n => exact fun i => ih i (h i)
    | inr uw =>
      rcases uw with ⟨⟨⟩, w⟩
      obtain ⟨⟨y, r, hr, rfl, hlen⟩, hk⟩ := h
      exact ⟨⟨y, r, hr, rfl, hlen.trans hB⟩, fun ans => ih ans (hk ans)⟩

theorem validAPQueries_bind {encB : β ↪ List Bool} {B : ℕ} {δ : Type}
    {p : WordOracleComp Unit γ} {k : γ → WordOracleComp Unit δ}
    (hp : ValidAPQueries encB B p) (hk : ∀ a, ValidAPQueries encB B (k a)) :
    ValidAPQueries encB B (p >>= k) := by
  induction p with
  | pure a => exact hk a
  | liftBind q cont ih =>
    cases q with
    | inl n => exact fun i => ih i (hp i)
    | inr uw =>
      rcases uw with ⟨⟨⟩, w⟩
      exact ⟨hp.1, fun ans => ih ans (hp.2 ans)⟩

theorem validAPQueries_map {encB : β ↪ List Bool} {B : ℕ} {δ : Type}
    (f : γ → δ) {p : WordOracleComp Unit γ} (hp : ValidAPQueries encB B p) :
    ValidAPQueries encB B (f <$> p) := by
  rw [map_eq_pure_bind]
  exact validAPQueries_bind hp (fun _ => validAPQueries_pure encB B _)

theorem validAPQueries_sample (encB : β ↪ List Bool) (B : ℕ) (p : ProbComp γ) :
    ValidAPQueries encB B (ProbOracleComp.sample p) := by
  induction p with
  | pure a => trivial
  | liftBind n cont ih => exact fun i => ih i

theorem validAPQueries_query {encB : β ↪ List Bool} {B : ℕ} {y : β} {r : ℕ}
    (hr : 0 < r) (hlen : (encPair encB encUnary (y, r)).length ≤ B) :
    ValidAPQueries encB B
      (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), encPair encB encUnary (y, r))) :=
  ⟨⟨y, r, hr, rfl, hlen⟩, fun _ => trivial⟩

theorem validAPQueries_iterate {encB : β ↪ List Bool} {B : ℕ}
    {step : γ → WordOracleComp Unit γ}
    (hstep : ∀ s, ValidAPQueries encB B (step s)) :
    ∀ n s, ValidAPQueries encB B (OracleComp.iterate n step s)
  | 0, s => validAPQueries_pure encB B s
  | n + 1, s => by
    rw [OracleComp.iterate_succ_bind]
    exact validAPQueries_bind (hstep s) (fun s' => validAPQueries_iterate hstep n s')

theorem validAPQueries_interpret {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {δ : Type} {B₁ B₂ : ℕ}
    {handler : Unit × List Bool → WordOracleComp Unit (List Bool)}
    {prog : WordOracleComp Unit δ}
    (hp : ValidAPQueries encB B₁ prog)
    (hh : ∀ y r, 0 < r → (encPair encB encUnary (y, r)).length ≤ B₁ →
      ValidAPQueries encC B₂ (handler ((), encPair encB encUnary (y, r)))) :
    ValidAPQueries encC B₂
      (OracleComp.interpret
        (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n)) handler)
        prog) := by
  induction prog with
  | pure a => trivial
  | liftBind q cont ih =>
    cases q with
    | inl n =>
      change ValidAPQueries encC B₂
        (ProbOracleComp.sample (ProbComp.unifFin n) >>= fun i =>
          OracleComp.interpret _ (cont i))
      exact validAPQueries_bind (validAPQueries_sample encC B₂ _) (fun i => ih i (hp i))
    | inr uw =>
      rcases uw with ⟨⟨⟩, w⟩
      obtain ⟨⟨y, r, hr, rfl, hlen⟩, hk⟩ := hp
      change ValidAPQueries encC B₂
        (handler ((), encPair encB encUnary (y, r)) >>= fun ans =>
          OracleComp.interpret _ (cont ans))
      exact validAPQueries_bind (hh y r hr hlen) (fun ans => ih ans (hk ans))

/-! ### Core closure theorems for `APReducible` -/

/-- Any problem in `FP` AP-reduces to every counting function (using zero oracle queries). -/
theorem APReducible.of_mem_FP {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → ℕ} {g : β → ℕ} (hf : f ∈ FP encA) :
    APReducible encA encB f g := by
  refine ⟨fun xp => pure (f xp.1), 0, 0, ?_, fun _ _ _ => trivial, fun O _ x p _ => ?_⟩
  · exact (hf.comp (ComputableInPolyTime.fst encA encUnary)).isOraclePPTOn
  · rw [evalWordOracle_pure, PMF.toOuterMeasure_pure_apply]
    have hmem : f x ∈ {Y | ApproxExp (f x) p Y} := ApproxExp.of_eq rfl
    simp [hmem]
    norm_num

/-- General single-query AP-reduction builder with an optional direct fallback `direct`. -/
theorem APReducible.of_approx_polyTime {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → ℕ} {g : β → ℕ}
    (direct : α × ℕ → Option ℕ)
    (queryInst : α × ℕ → β) (queryPrec : α × ℕ → ℕ)
    (replyBound : α × ℕ → ℕ) (post : (α × ℕ) × ℕ → ℕ)
    (hdirect : ComputableInPolyTime direct (encPair encA encUnary) (encOption encNat))
    (hinst : ComputableInPolyTime queryInst (encPair encA encUnary) encB)
    (hprec : ComputableInPolyTime queryPrec (encPair encA encUnary) encUnary)
    (hbound : ComputableInPolyTime replyBound (encPair encA encUnary) encUnary)
    (hpost : ComputableInPolyTime post (encPair (encPair encA encUnary) encNat) encNat)
    (hdirect_ok : ∀ x p v, 0 < p → direct (x, p) = some v → ApproxExp (f x) p v)
    (hprec_pos : ∀ x p, 0 < p → direct (x, p) = none → 0 < queryPrec (x, p))
    (hreply : ∀ x p Y, 0 < p → direct (x, p) = none →
      ApproxExp (g (queryInst (x, p))) (queryPrec (x, p)) Y →
      (encNat Y).length ≤ replyBound (x, p))
    (hcorrect : ∀ x p Y, 0 < p → direct (x, p) = none →
      ApproxExp (g (queryInst (x, p))) (queryPrec (x, p)) Y →
      ApproxExp (f x) p (post ((x, p), Y))) :
    APReducible encA encB f g := by
  let req : α × ℕ → List Bool := fun xp => encPair encB encUnary (queryInst xp, queryPrec xp)
  have hreq : ComputableInPolyTime req (encPair encA encUnary) encBits :=
    (hinst.prod hprec).of_enc_eq fun _ => rfl
  obtain ⟨c, d, hlen⟩ := hreq.polyBounded_length.exists_le
  let branchQuery : α × ℕ → WordOracleComp Unit ℕ := fun xp =>
    (fun bits => post (xp, ofBits bits)) <$>
      (List.take (replyBound xp) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), req xp))
  let M : α × ℕ → WordOracleComp Unit ℕ := fun xp =>
    if (direct xp).isSome then pure ((direct xp).getD 0) else branchQuery xp
  have hcond : ComputableInPolyTime (fun xp => (direct xp).isSome)
      (encPair encA encUnary) encBool :=
    ComputableInPolyTime.optionIsSome hdirect
  have hgetD : ComputableInPolyTime (fun xp => (direct xp).getD 0)
      (encPair encA encUnary) encNat :=
    (ComputableInPolyTime.optionGetD encNat).comp (hdirect.prod (.const 0))
  have hqPPT : IsOraclePPTOn (encPair encA encUnary) encNat branchQuery := by
    have hqt := IsOraclePPTOn.query_take (Operation := Unit) () hreq hbound
    have hmap := hpost.comp ((ComputableInPolyTime.fst _ _).prod
      (ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.snd _ _)))
    simpa only [branchQuery] using hqt.map_with hmap
  have hMPPT : IsOraclePPTOn (encPair encA encUnary) encNat M :=
    IsOraclePPTOn.cond hcond hgetD.isOraclePPTOn hqPPT
  refine ⟨M, c, d, hMPPT, fun x p hp => ?_, fun O hO x p hp => ?_⟩
  · dsimp only [M]
    cases hd : direct (x, p) with
    | some v => simp [validAPQueries_pure]
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, branchQuery, Functor.map_map]
      refine validAPQueries_map _ (validAPQueries_query (hprec_pos x p hp hd) ?_)
      simpa only [req, encBits_apply] using hlen (x, p)
  · dsimp only [M]
    cases hd : direct (x, p) with
    | some v =>
      simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, evalWordOracle_pure,
        PMF.toOuterMeasure_pure_apply]
      have hmem : v ∈ {Y | ApproxExp (f x) p Y} := hdirect_ok x p v hp hd
      simp [hmem]; norm_num
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, branchQuery,
        evalWordOracle_map, evalWordOracle_query, PMF.map_comp, Function.comp_def,
        PMF.toOuterMeasure_map_apply]
      refine (hO (queryInst (x, p)) (queryPrec (x, p)) (hprec_pos x p hp hd)).trans ?_
      refine PMF.toOuterMeasure_toReal_mono _ ?_
      rintro w ⟨Y, rfl, hY⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [List.take_of_length_le (hreply x p Y hp hd hY), ofBits_encNat]
      exact hcorrect x p Y hp hd hY

/-- Reflexivity of AP-reducibility for any polynomially bit-bounded counting function. -/
theorem APReducible.refl {encA : α ↪ List Bool} {f : α → ℕ}
    (hpoly : HasPolyBitLength encA f) : APReducible encA encA f f := by
  obtain ⟨B, hB, hBle⟩ := hpoly
  refine APReducible.of_approx_polyTime
    (direct := fun _ => none)
    (queryInst := Prod.fst)
    (queryPrec := Prod.snd)
    (replyBound := fun xp => B xp.1 + 2)
    (post := Prod.snd)
    (.const none)
    (ComputableInPolyTime.fst encA encUnary)
    (ComputableInPolyTime.snd encA encUnary)
    (ComputableInPolyTime.unary_add' (hB.comp (ComputableInPolyTime.fst encA encUnary))
      (.const 2))
    (ComputableInPolyTime.snd _ encNat)
    (fun _ _ _ _ h => by cases h)
    (fun _ _ hp _ => hp)
    (fun x p Y hp _ hY =>
      (length_encNat_le_of_approxExp hp hY).trans (Nat.add_le_add_right (hBle x) 2))
    (fun _ _ _ _ _ hY => hY)

/-- Rounding lemma for exact-multiplicity AP-reductions: if `M ≥ 1` and
`ApproxExp (M * c) (8 * p) Y'`, then `(2 * Y' + M) / (2 * M)` satisfies `ApproxExp c p`. -/
theorem ApproxExp.div_round_of_eight_mul {M c p Y' : ℕ} (hM : 1 ≤ M) (hp : 0 < p)
    (h : ApproxExp (M * c) (8 * p) Y') :
    ApproxExp c p ((2 * Y' + M) / (2 * M)) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [mul_zero] at h
    have hY0 : Y' = 0 := ApproxExp.eq_zero_of_zero h
    subst hY0
    have hq : (2 * 0 + M) / (2 * M) = 0 := Nat.div_eq_of_lt (by omega)
    rw [hq]
    exact ApproxExp.of_eq rfl
  · set q := (2 * Y' + M) / (2 * M)
    set r := (2 * Y' + M) % (2 * M)
    have hdiv : 2 * M * q + r = 2 * Y' + M := Nat.div_add_mod (2 * Y' + M) (2 * M)
    have hr_lt : r < 2 * M := Nat.mod_lt _ (by omega)
    set u : ℝ := 1 / (p : ℝ)
    set x : ℝ := 1 / ((8 * p : ℕ) : ℝ)
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp
    have hu_pos : 0 < u := div_pos zero_lt_one hpR
    have hu_le1 : u ≤ 1 := by
      dsimp only [u]; rw [div_le_one hpR]; exact_mod_cast hp
    have hx_eq : x = u / 8 := by dsimp only [x, u]; push_cast; ring
    have hx_pos : 0 < x := by linarith
    have hx_le : x ≤ 1 / 8 := by linarith
    have hexp_neg_x : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have hexp_x : Real.exp x ≤ 1 + 2 * x := by
      have h1 : (1 - x) * Real.exp x ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hexp_neg_x (Real.exp_pos x).le
        rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
      have h2 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
      nlinarith
    have hexp_u : 1 + u / 2 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hexp_neg_u : Real.exp (-u) ≤ 1 - u / 2 := by
      have h1 : Real.exp (-u) * (1 + u) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp u) (Real.exp_pos (-u)).le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
        linarith
      have h2 : 1 ≤ (1 - u / 2) * (1 + u) := by nlinarith
      nlinarith
    obtain ⟨hlo, hhi⟩ := h
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM
    have hcR : (0 : ℝ) < c := by exact_mod_cast hc
    have hlo' : (1 - x) * ((M : ℝ) * c) ≤ Y' := by
      have h1 : (1 - x) * ((M * c : ℕ) : ℝ) ≤ Real.exp (-x) * ((M * c : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hexp_neg_x (Nat.cast_nonneg _)
      have h2 := h1.trans hlo
      simpa only [Nat.cast_mul] using h2
    have hhi' : (Y' : ℝ) ≤ (1 + 2 * x) * ((M : ℝ) * c) := by
      have h1 : Real.exp x * ((M * c : ℕ) : ℝ) ≤ (1 + 2 * x) * ((M * c : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hexp_x (Nat.cast_nonneg _)
      have h2 := hhi.trans h1
      simpa only [Nat.cast_mul] using h2
    have hdivR : 2 * (M : ℝ) * q + r = 2 * Y' + M := by exact_mod_cast hdiv
    have hrR_lt : (r : ℝ) < 2 * M := by exact_mod_cast hr_lt
    have hrR_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    by_cases hsmall : (c : ℝ) * x < 1 / 4
    · have hlt_hi : 2 * (Y' : ℝ) + M < 2 * M * (c + 1) := by nlinarith
      have hlt_lo : 2 * (M : ℝ) * c < 2 * Y' + M := by nlinarith
      have hq_eq : q = c := by
        have h1 : 2 * M * c < 2 * Y' + M := by exact_mod_cast hlt_lo
        have h2 : 2 * Y' + M < 2 * M * (c + 1) := by exact_mod_cast hlt_hi
        have hq_lo : c ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * M)).mpr (by nlinarith)
        have hq_hi : q < c + 1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * M)).mpr (by nlinarith)
        omega
      rw [hq_eq]
      exact ApproxExp.of_eq rfl
    · push Not at hsmall
      have hhalf : (1 : ℝ) / 2 ≤ (u / 4) * c := by nlinarith
      constructor
      · have hq_lo : (1 - u / 2) * (c : ℝ) ≤ q := by
          have : (M : ℝ) * ((1 - u / 2) * c) ≤ (M : ℝ) * q := by nlinarith
          exact le_of_mul_le_mul_left this hMR
        exact (mul_le_mul_of_nonneg_right hexp_neg_u hcR.le).trans hq_lo
      · have hq_hi : (q : ℝ) ≤ (1 + u / 2) * c := by
          have : (M : ℝ) * q ≤ (M : ℝ) * ((1 + u / 2) * c) := by nlinarith
          exact le_of_mul_le_mul_left this hMR
        exact hq_hi.trans (mul_le_mul_of_nonneg_right hexp_u hcR.le)

/-- **Exact-multiplicity AP-reduction**: if `red` and `mult` are polynomial-time computable with
`1 ≤ mult x` and `g (red x) = mult x * f x` for all `x`, and `f` has polynomial bit length, then
`f ≤_AP g`. -/
theorem APReducible.of_exact_mul {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → ℕ} {g : β → ℕ} (red : α → β) (mult : α → ℕ)
    (hred : ComputableInPolyTime red encA encB)
    (hmult : ComputableInPolyTime mult encA encNat)
    (hpos : ∀ x, 1 ≤ mult x)
    (heq : ∀ x, g (red x) = mult x * f x)
    (hpoly : HasPolyBitLength encA f) :
    APReducible encA encB f g := by
  obtain ⟨B, hB, hBle⟩ := hpoly
  let encIn := encPair encA encUnary
  have hmultLen : ComputableInPolyTime (fun xp : α × ℕ => (encNat (mult xp.1)).length)
      encIn encUnary :=
    ComputableInPolyTime.length_bits.comp
      ((hmult.comp (ComputableInPolyTime.fst encA encUnary)).of_enc_eq fun _ => rfl)
  have hreplyBound : ComputableInPolyTime
      (fun xp : α × ℕ => (encNat (mult xp.1)).length + B xp.1 + 4) encIn encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hmultLen
        (hB.comp (ComputableInPolyTime.fst encA encUnary)))
      (.const 4)
  have hpost : ComputableInPolyTime
      (fun z : (α × ℕ) × ℕ => (2 * z.2 + mult z.1.1) / (2 * mult z.1.1))
      (encPair encIn encNat) encNat := by
    have hm := hmult.comp ((ComputableInPolyTime.fst encA encUnary).comp
      (ComputableInPolyTime.fst encIn encNat))
    have hY := ComputableInPolyTime.snd encIn encNat
    exact ComputableInPolyTime.binary_div'
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' (.const 2) hY) hm)
      (ComputableInPolyTime.binary_mul' (.const 2) hm)
  refine APReducible.of_approx_polyTime
    (direct := fun _ => none)
    (queryInst := fun xp => red xp.1)
    (queryPrec := fun xp => 8 * xp.2)
    (replyBound := fun xp => (encNat (mult xp.1)).length + B xp.1 + 4)
    (post := fun z => (2 * z.2 + mult z.1.1) / (2 * mult z.1.1))
    (.const none)
    (hred.comp (ComputableInPolyTime.fst encA encUnary))
    (ComputableInPolyTime.unary_mul' (.const 8) (ComputableInPolyTime.snd encA encUnary))
    hreplyBound hpost
    (fun _ _ _ _ h => by cases h)
    (fun _ _ hp _ => by omega)
    (fun x p Y' hp _ hY' => by
      have h1 := length_encNat_le_of_approxExp (by omega : 0 < 8 * p) hY'
      rw [heq x] at h1
      have hmul_len : (encNat (mult x * f x)).length ≤
          (encNat (mult x)).length + (encNat (f x)).length := by
        rw [length_encNat_eq_size, length_encNat_eq_size, length_encNat_eq_size]
        have hlt : mult x * f x < 2 ^ ((mult x).size + (f x).size) := by
          rw [pow_add]
          exact Nat.mul_lt_mul'' (Nat.lt_size_self _) (Nat.lt_size_self _)
        exact Nat.size_le.mpr hlt
      have hfx := hBle x
      dsimp only
      omega)
    (fun x p Y' hp _ hY' => by
      rw [heq x] at hY'
      exact ApproxExp.div_round_of_eight_mul (hpos x) hp hY')

/-- Transitivity of AP-reducibility (`f ≤_AP g` and `g ≤_AP h` imply `f ≤_AP h`), given a
polynomial-time total decoder for the intermediate encoding `encB`. -/
theorem APReducible.trans {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    (D : Decoder encB) {f : α → ℕ} {g : β → ℕ} {h : γ → ℕ}
    (hfg : APReducible encA encB f g) (hgh : APReducible encB encC g h) :
    APReducible encA encC f h := by
  obtain ⟨M, c₁, d₁, hMPPT, hMvalid, hMras⟩ := hfg
  obtain ⟨N, c₂, d₂, hNPPT, hNvalid, hNras⟩ := hgh
  let decPair : Decoder (encPair encB encUnary) := Decoder.pair D Decoder.unary
  have hdecPair : ComputableInPolyTime decPair.decode encBits (encPair encB encUnary) :=
    decPair.computableInPolyTime
  let handler : (α × ℕ) → Unit × List Bool → WordOracleComp Unit (List Bool) :=
    fun _ q => encNat <$> N (decPair.decode q.2)
  have hhandler_ppt :
      IsOraclePPTOn (encPair (encPair encA encUnary) (encPair encUnit encBits)) encBits
        (fun pair => handler pair.1 pair.2) := by
    have hprep : ComputableInPolyTime
        (fun pair : (α × ℕ) × (Unit × List Bool) => decPair.decode pair.2.2)
        (encPair (encPair encA encUnary) (encPair encUnit encBits))
        (encPair encB encUnary) :=
      hdecPair.comp ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    exact (IsOraclePPTOn.iff_encoded.mp hNPPT).preprocess hprep
  obtain ⟨cN, dN, hNlen⟩ := hNPPT.length_le
  obtain ⟨cD, dD, hDlen⟩ := hdecPair.polyBounded_length.exists_le
  let res : (α × ℕ) → List Bool → ℕ :=
    fun _ w => cN * (cD * (w.length + 1) ^ dD + 1) ^ dN
  have hres : ComputableInPolyTime (fun p : (α × ℕ) × List Bool => res p.1 p.2)
      (encPair (encPair encA encUnary) encBits) encUnary := by
    have hlen_w : ComputableInPolyTime (fun p : (α × ℕ) × List Bool => p.2.length)
        (encPair (encPair encA encUnary) encBits) encUnary :=
      ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd _ _)
    have h1 : ComputableInPolyTime (fun p : (α × ℕ) × List Bool => (p.2.length + 1) ^ dD)
        (encPair (encPair encA encUnary) encBits) encUnary :=
      (ComputableInPolyTime.unary_pow dD).comp
        (ComputableInPolyTime.unary_add' hlen_w (.const 1))
    have h2 : ComputableInPolyTime
        (fun p : (α × ℕ) × List Bool => cD * (p.2.length + 1) ^ dD + 1)
        (encPair (encPair encA encUnary) encBits) encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (.const cD) h1) (.const 1)
    exact ComputableInPolyTime.unary_mul' (.const cN)
      ((ComputableInPolyTime.unary_pow dN).comp h2)
  have hbound : ∀ xp q reply, reply ∈ OracleComp.support (handler xp q) →
      reply.length ≤ res xp q.2 := by
    intro xp q reply hreply
    obtain ⟨Y, hY, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hreply
    obtain ⟨State, oracle, s, s', hrun⟩ :=
      (ProbOracleComp.mem_support_iff_exists (hne := fun _ => ⟨[]⟩)).mp hY
    have hlenY := hNlen (decPair.decode q.2) State oracle s s' Y (by
      rwa [ProbOracleComp.runWith_eq_run_interpret])
    have hlenD : (encPair encB encUnary (decPair.decode q.2)).length ≤
        cD * (q.2.length + 1) ^ dD := by
      simpa only [encBits_apply] using hDlen q.2
    calc (encNat Y).length
        ≤ cN * ((encPair encB encUnary (decPair.decode q.2)).length + 1) ^ dN := hlenY
      _ ≤ cN * (cD * (q.2.length + 1) ^ dD + 1) ^ dN := by gcongr
  let composed : α × ℕ → WordOracleComp Unit ℕ := fun xp =>
    OracleComp.interpret
      (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n)) (handler xp))
      (M xp)
  have hcomp_ppt : IsOraclePPTOn (encPair encA encUnary) encNat composed :=
    hMPPT.interpret_preprocess_open' ComputableInPolyTime.id' hhandler_ppt hres hbound
  let c₃ := c₂ * (c₁ + 1) ^ d₂
  let d₃ := d₁ * d₂
  refine ⟨composed, c₃, d₃, hcomp_ppt, fun x p hp => ?_, fun O hO x p hp => ?_⟩
  · refine validAPQueries_interpret (hMvalid x p hp) fun y r hr hylen => ?_
    have hdec : decPair.decode (encPair encB encUnary (y, r)) = (y, r) := decPair.decode_enc (y, r)
    dsimp only [handler]
    rw [hdec]
    refine validAPQueries_map encNat (validAPQueries_mono ?_ (hNvalid y r hr))
    set n := (encPair encA encUnary (x, p)).length
    have h1 : (encPair encB encUnary (y, r)).length + 1 ≤ (c₁ + 1) * (n + 1) ^ d₁ := by
      have hpos : 1 ≤ (n + 1) ^ d₁ := Nat.one_le_pow d₁ (n + 1) (Nat.succ_pos n)
      nlinarith
    calc c₂ * ((encPair encB encUnary (y, r)).length + 1) ^ d₂
        ≤ c₂ * ((c₁ + 1) * (n + 1) ^ d₁) ^ d₂ := by gcongr
      _ = c₃ * (n + 1) ^ d₃ := by
        simp only [c₃, d₃, mul_pow, ← pow_mul]
        ring
  · have hev : evalWordOracle O (composed (x, p)) =
        evalWordOracle (fun w => evalWordOracle O (handler (x, p) ((), w))) (M (x, p)) :=
      evalWordOracle_interpret O (handler (x, p)) (M (x, p))
    rw [hev]
    refine hMras (fun w => evalWordOracle O (handler (x, p) ((), w))) ?_ x p hp
    intro y r hr
    dsimp only [handler]
    rw [decPair.decode_enc, evalWordOracle_map, PMF.toOuterMeasure_map_apply]
    refine (hNras O hO y r hr).trans (PMF.toOuterMeasure_toReal_mono _ ?_)
    intro Y hY
    exact ⟨Y, rfl, hY⟩

end APReducibility

section MedianAmplification

variable {α β γ : Type}

/-- Choosing index `r` from the sorted list of `2 * r` natural numbers lies inside `[L, U]`
whenever strictly fewer than `r` entries lie outside `[L, U]`. -/
private theorem sorted_median_mem_Icc {xs : List ℕ} {r : ℕ} (hr : 0 < r) (hlen : xs.length = 2 * r)
    {L U : ℝ} (hbad : (xs.countP fun (y : ℕ) => decide (¬ (L ≤ (y : ℝ) ∧ (y : ℝ) ≤ U))) < r) :
    let s := xs.insertionSort (· ≤ ·)
    L ≤ (s.getD r 0 : ℝ) ∧ (s.getD r 0 : ℝ) ≤ U := by
  intro s
  have hperm : s.Perm xs := List.perm_insertionSort (· ≤ ·) xs
  have hslen : s.length = 2 * r := hperm.length_eq.trans hlen
  have hsorted : s.Pairwise (· ≤ ·) := List.pairwise_insertionSort (· ≤ ·) xs
  have hrlt : r < s.length := by omega
  have hget : s.getD r 0 = s[r] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrlt, Option.getD_some]
  rw [hget]
  let P : ℕ → Bool := fun y => decide (¬ (L ≤ (y : ℝ) ∧ (y : ℝ) ≤ U))
  have hbad' : xs.countP P < r := hbad
  have hbad_s : s.countP P < r := by
    have hcp : s.countP P = xs.countP P := hperm.countP_eq P
    omega
  have hcount_ge (Q : ℕ → Bool) (I : Finset (Fin s.length))
      (hI : ∀ i ∈ I, Q s[i.val] = true) : I.card ≤ s.countP Q := by
    have hofFn : ∀ (l : List ℕ),
        (Finset.univ.filter fun i : Fin l.length => Q l[i.val] = true).card = l.countP Q := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.countP_cons]
        change (Finset.univ.filter fun i : Fin (l.length + 1) =>
          Q (a :: l)[i.val] = true).card = _
        rw [Fin.card_filter_univ_succ]
        simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]
        cases Q a <;> simp
    rw [← hofFn s]
    exact Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hI i hi⟩
  constructor
  · by_contra hlt
    push Not at hlt
    let I : Finset (Fin s.length) := Finset.univ.filter fun i => i.val ≤ r
    have hIcard : r + 1 ≤ I.card := by
      have himg : (Finset.range (r + 1)).image (fun k => ⟨min k (s.length - 1), by omega⟩ :
          ℕ → Fin s.length) ⊆ I := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        simp only [Finset.mem_range] at hk
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      calc r + 1 = (Finset.range (r + 1)).card := (Finset.card_range _).symm
        _ = ((Finset.range (r + 1)).image (fun k =>
            (⟨min k (s.length - 1), by omega⟩ : Fin s.length))).card := by
          symm
          refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
          simp only [Finset.mem_coe, Finset.mem_range] at ha hb
          have := congrArg Fin.val hab
          simp only at this
          omega
        _ ≤ I.card := Finset.card_le_card himg
    have hle := hcount_ge P I fun i hi => by
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hsi : s[i.val] ≤ s[r] := by
        rcases eq_or_lt_of_le hi with heq | hlti
        · simp [heq]
        · exact List.pairwise_iff_getElem.mp hsorted i.val r i.2 hrlt hlti
      have hsiR : (s[i.val] : ℝ) ≤ s[r] := by exact_mod_cast hsi
      simp only [P, decide_eq_true_eq, not_and_or, not_le]
      exact Or.inl (lt_of_le_of_lt hsiR hlt)
    omega
  · by_contra hgt
    push Not at hgt
    let I : Finset (Fin s.length) := Finset.univ.filter fun i => r ≤ i.val
    have hIcard : r ≤ I.card := by
      have himg : (Finset.range r).image (fun k => ⟨min (r + k) (s.length - 1), by omega⟩ :
          ℕ → Fin s.length) ⊆ I := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        simp only [Finset.mem_range] at hk
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      calc r = (Finset.range r).card := (Finset.card_range _).symm
        _ = ((Finset.range r).image (fun k =>
            (⟨min (r + k) (s.length - 1), by omega⟩ : Fin s.length))).card := by
          symm
          refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
          simp only [Finset.mem_coe, Finset.mem_range] at ha hb
          have := congrArg Fin.val hab
          simp only at this
          omega
        _ ≤ I.card := Finset.card_le_card himg
    have hle := hcount_ge P I fun i hi => by
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hsi : s[r] ≤ s[i.val] := by
        rcases eq_or_lt_of_le hi with heq | hlti
        · simp [heq]
        · exact List.pairwise_iff_getElem.mp hsorted r i.val hrlt i.2 hlti
      have hsiR : (s[r] : ℝ) ≤ s[i.val] := by exact_mod_cast hsi
      simp only [P, decide_eq_true_eq, not_and_or, not_le]
      exact Or.inr (lt_of_lt_of_le hgt hsiR)
    omega

/-- Drawing `k` independent samples from `comp : ProbComp γ` via `OracleComp.iterate` agrees in
law with `(List.ofFn ·).reverse <$> PMF.iid (ProbComp.eval comp) k`. -/
theorem eval_iterate_cons_eq_iid (comp : ProbComp γ) :
    ∀ k : ℕ,
      ProbComp.eval (OracleComp.iterate k (fun acc => (· :: acc) <$> comp) []) =
        (Probability.PMF.iid (ProbComp.eval comp) k).map (fun v => (List.ofFn v).reverse)
  | 0 => by
    simp [OracleComp.iterate, Probability.PMF.iid]
  | k + 1 => by
    rw [OracleComp.iterate_succ_bind]
    have hmap : ∀ (xs : List γ) (n : ℕ),
        OracleComp.iterate n (fun acc => (· :: acc) <$> comp) xs =
          (· ++ xs) <$> OracleComp.iterate n (fun acc => (· :: acc) <$> comp) [] := by
      intro xs n
      induction n generalizing xs with
      | zero => simp [OracleComp.iterate]
      | succ n ih =>
        rw [OracleComp.iterate_succ, OracleComp.iterate_succ, ih, bind_map_left, map_bind]
        congr 1; funext l
        simp only [Functor.map_map, List.cons_append]
    simp only [ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    have hih := eval_iterate_cons_eq_iid comp k
    rw [Probability.PMF.iid]
    change _ = PMF.map (fun v => (List.ofFn v).reverse)
      (PMF.bind comp.eval fun a => PMF.map (Fin.cons a) (Probability.PMF.iid comp.eval k))
    rw [PMF.map_bind]
    congr 1; funext a
    rw [hmap [a] k, ProbComp.eval_map, hih, PMF.map_comp, PMF.map_comp]
    congr 1; funext v
    simp only [Function.comp_def, List.ofFn_succ, List.reverse_cons, Fin.cons_succ, Fin.cons_zero]

/-- **`FPRAS` is closed under AP-reductions** (given a total polynomial-time decoder for `encB`). -/
theorem APReducible.mem_FPRAS {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (D : Decoder encB) {f : α → ℕ} {g : β → ℕ}
    (hfg : APReducible encA encB f g) (hg : g ∈ FPRAS encB) :
    f ∈ FPRAS encA := by
  classical
  obtain ⟨M, _, _, hMPPT, _, hMras⟩ := hfg
  obtain ⟨A, hAPPT, hAapprox⟩ := hg
  let decPair : Decoder (encPair encB encUnary) := Decoder.pair D Decoder.unary
  have hdecPair : ComputableInPolyTime decPair.decode encBits (encPair encB encUnary) :=
    decPair.computableInPolyTime
  let roundEst : ℕ × ℕ → ℕ := fun p => (2 * p.1 + p.2) / (2 * p.2)
  have hround : ComputableInPolyTime roundEst (encPair encNat encNat) encNat := by
    unfold roundEst
    exact ComputableInPolyTime.binary_div'
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (.const 2) (ComputableInPolyTime.fst encNat encNat))
        (ComputableInPolyTime.snd encNat encNat))
      (ComputableInPolyTime.binary_mul' (.const 2) (ComputableInPolyTime.snd encNat encNat))
  let A_ras : β × ℕ → ProbComp ℕ := fun yq => roundEst <$> A yq.1 (2 * yq.2 + 2) 2
  have hAras_ppt : IsPPTOn (encPair encB encUnary) encNat A_ras := by
    have hprep : ComputableInPolyTime (fun yq : β × ℕ => (yq.1, (2 * yq.2 + 2, 2)))
        (encPair encB encUnary) (encPair encB (encPair encUnary encUnary)) :=
      (ComputableInPolyTime.fst encB encUnary).prod
        ((ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (.const 2) (ComputableInPolyTime.snd encB encUnary))
          (.const 2)).prod (.const 2))
    exact (hAPPT.preprocess hprep).map hround
  let handler : (α × ℕ) → Unit × List Bool → WordOracleComp Empty (List Bool) :=
    fun _ q => ProbOracleComp.sample (encNat <$> A_ras (decPair.decode q.2))
  have hhandler_closed :
      IsPPTOn (encPair (encPair encA encUnary) (encPair encUnit encBits)) encBits
        (fun pair => encNat <$> A_ras (decPair.decode pair.2.2)) := by
    have hprep : ComputableInPolyTime
        (fun pair : (α × ℕ) × (Unit × List Bool) => decPair.decode pair.2.2)
        (encPair (encPair encA encUnary) (encPair encUnit encBits))
        (encPair encB encUnary) :=
      hdecPair.comp ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    exact (isPPTOn_iff_encoded.mp hAras_ppt).preprocess hprep
  obtain ⟨cA, dA, hAlen⟩ := hAras_ppt.length_le
  obtain ⟨cD, dD, hDlen⟩ := hdecPair.polyBounded_length.exists_le
  let res : (α × ℕ) → List Bool → ℕ :=
    fun _ w => cA * (cD * (w.length + 1) ^ dD + 1) ^ dA
  have hres : ComputableInPolyTime (fun p : (α × ℕ) × List Bool => res p.1 p.2)
      (encPair (encPair encA encUnary) encBits) encUnary := by
    have hlen_w : ComputableInPolyTime (fun p : (α × ℕ) × List Bool => p.2.length)
        (encPair (encPair encA encUnary) encBits) encUnary :=
      ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd _ _)
    have h1 : ComputableInPolyTime (fun p : (α × ℕ) × List Bool => (p.2.length + 1) ^ dD)
        (encPair (encPair encA encUnary) encBits) encUnary :=
      (ComputableInPolyTime.unary_pow dD).comp
        (ComputableInPolyTime.unary_add' hlen_w (.const 1))
    have h2 : ComputableInPolyTime
        (fun p : (α × ℕ) × List Bool => cD * (p.2.length + 1) ^ dD + 1)
        (encPair (encPair encA encUnary) encBits) encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (.const cD) h1) (.const 1)
    exact ComputableInPolyTime.unary_mul' (.const cA)
      ((ComputableInPolyTime.unary_pow dA).comp h2)
  have hbound : ∀ xp q reply, reply ∈ OracleComp.support (handler xp q) →
      reply.length ≤ res xp q.2 := by
    intro xp q reply hreply
    rw [ProbOracleComp.support_sample, ProbComp.eval_map, PMF.mem_support_map_iff] at hreply
    obtain ⟨Y, hY, rfl⟩ := hreply
    have hlenY := hAlen (decPair.decode q.2) Y hY
    have hlenD : (encPair encB encUnary (decPair.decode q.2)).length ≤
        cD * (q.2.length + 1) ^ dD := by
      simpa only [encBits_apply] using hDlen q.2
    calc (encNat Y).length
        ≤ cA * ((encPair encB encUnary (decPair.decode q.2)).length + 1) ^ dA := hlenY
      _ ≤ cA * (cD * (q.2.length + 1) ^ dD + 1) ^ dA := by gcongr
  let R₁_comp : α × ℕ → ProbComp ℕ := fun xp =>
    OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifFin (fun q => encNat <$> A_ras (decPair.decode q.2)))
      (M xp)
  have hR₁_eq : ∀ xp,
      OracleComp.interpret
        (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n)) (handler xp))
        (M xp) =
      ProbOracleComp.sample (R₁_comp xp) := by
    intro xp
    have hsub : ∀ p : WordOracleComp Unit ℕ,
        OracleComp.interpret
          (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
            (handler xp)) p =
        ProbOracleComp.sample
          (OracleComp.interpret
            (OracleComp.sumHandler ProbComp.unifFin
              (fun q => encNat <$> A_ras (decPair.decode q.2))) p) := by
      intro p
      induction p with
      | pure a => rfl
      | liftBind q cont ih =>
        cases q with
        | inl n =>
          change ProbOracleComp.sample (ProbComp.unifFin n) >>= (fun i =>
              OracleComp.interpret _ (cont i)) =
            ProbOracleComp.sample (ProbComp.unifFin n >>= fun i => OracleComp.interpret _ (cont i))
          rw [ProbOracleComp.sample_bind]
          congr 1; funext i; exact ih i
        | inr uw =>
          change handler xp uw >>= (fun ans => OracleComp.interpret _ (cont ans)) =
            ProbOracleComp.sample ((encNat <$> A_ras (decPair.decode uw.2)) >>= fun ans =>
              OracleComp.interpret _ (cont ans))
          rw [ProbOracleComp.sample_bind]
          congr 1; funext ans; exact ih ans
    exact hsub (M xp)
  have hR₁_ppt : IsPPTOn (encPair encA encUnary) encNat R₁_comp := by
    have hopen := hMPPT.interpret_preprocess_open' (External := Empty)
      (operationEncoding := encUnit) ComputableInPolyTime.id'
      (hhandler_closed.isOraclePPTOn (Operation := Empty)) hres hbound
    exact IsOraclePPTOn.isPPTOn (by simpa only [hR₁_eq] using hopen)
  have hR₁_acc : ∀ x p, 0 < p →
      (3 / 4 : ℝ) ≤ ((ProbComp.eval (R₁_comp (x, p))).toOuterMeasure
        {Y | ApproxExp (f x) p Y}).toReal := by
    intro x p hp
    have hev : ∀ prog : WordOracleComp Unit ℕ,
        ProbComp.eval (OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifFin
            (fun q => encNat <$> A_ras (decPair.decode q.2))) prog) =
        evalWordOracle (fun w => ProbComp.eval (encNat <$> A_ras (decPair.decode w))) prog := by
      intro prog
      induction prog with
      | pure a =>
        simp only [OracleComp.interpret, PFunctor.FreeM.liftM, ProbComp.eval_pure]
        exact (evalWordOracle_pure _ a).symm
      | liftBind q cont ih =>
        cases q with
        | inl n =>
          change ProbComp.eval (ProbComp.unifFin n >>= fun i =>
              OracleComp.interpret _ (cont i)) =
            evalWordOracle _ (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont)
          simp only [ProbComp.eval_bind, evalWordOracle, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_sample, PMF.map_bind, PMF.bind_map, Function.comp_def]
          congr 1; funext i
          exact ih i
        | inr uw =>
          rcases uw with ⟨⟨⟩, w⟩
          change ProbComp.eval ((encNat <$> A_ras (decPair.decode w)) >>= fun ans =>
              OracleComp.interpret _ (cont ans)) =
            evalWordOracle _ (ProbOracleComp.query
              (spec := fun _ : Unit × List Bool => List Bool) ((), w) >>= cont)
          simp only [ProbComp.eval_bind, evalWordOracle, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_query, PMF.map_bind, PMF.bind_map, Function.comp_def]
          congr 1; funext ans
          exact ih ans
    rw [hev (M (x, p))]
    refine hMras _ (fun y q hq => ?_) x p hp
    rw [decPair.decode_enc, ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
    have hA := hAapprox y (2 * q + 2) 2 (by omega)
    have h34 : (3 / 4 : ℝ) = 1 - (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [h34]
    refine hA.trans ?_
    rw [ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
    refine PMF.toOuterMeasure_toReal_mono _ ?_
    rintro ⟨num, den⟩ hnd
    exact ⟨roundEst (num, den), rfl, ApproxExp.of_approxWithin_round hq hnd⟩
  let medProg : α → ℕ → ℕ → ProbComp (ℕ × ℕ) := fun x p t =>
    if t = 0 then pure (0, 1)
    else do
      let xs ← OracleComp.iterate (2 * (3 * t))
        (fun acc => (· :: acc) <$> R₁_comp (x, 2 * p)) []
      pure ((xs.insertionSort (· ≤ ·)).getD (3 * t) 0, 1)
  refine ⟨medProg, ?_, ?_⟩
  · obtain ⟨cR, dR, hRlen⟩ := hR₁_ppt.length_le
    let InEnc := encPair encA (encPair encUnary encUnary)
    have hx : ComputableInPolyTime (fun z : α × ℕ × ℕ => z.1) InEnc encA :=
      ComputableInPolyTime.fst _ _
    have hp : ComputableInPolyTime (fun z : α × ℕ × ℕ => z.2.1) InEnc encUnary :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have ht : ComputableInPolyTime (fun z : α × ℕ × ℕ => z.2.2) InEnc encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hcount : ComputableInPolyTime (fun z : α × ℕ × ℕ => 2 * (3 * z.2.2)) InEnc encUnary :=
      ComputableInPolyTime.unary_mul' (.const 2) (ComputableInPolyTime.unary_mul' (.const 3) ht)
    have hstep : IsPPTOn (encPair InEnc (encList encNat)) (encList encNat)
        (fun pair => (· :: pair.2) <$> R₁_comp (pair.1.1, 2 * pair.1.2.1)) := by
      have hprep : ComputableInPolyTime
          (fun pair : (α × ℕ × ℕ) × List ℕ => (pair.1.1, 2 * pair.1.2.1))
          (encPair InEnc (encList encNat)) (encPair encA encUnary) :=
        (hx.comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.unary_mul' (.const 2) (hp.comp (ComputableInPolyTime.fst _ _)))
      exact (hR₁_ppt.preprocess hprep).map_with
        (ComputableInPolyTime.cons' (ComputableInPolyTime.snd _ _)
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    have hpoly_growth : PolyBounded (fun z : α × ℕ × ℕ => (InEnc z).length)
        (fun z => 2 * (cR * ((encPair encA encUnary (z.1, 2 * z.2.1)).length + 1) ^ dR) + 1) := by
      have hxp : ComputableInPolyTime (fun z : α × ℕ × ℕ => (z.1, 2 * z.2.1))
          InEnc (encPair encA encUnary) :=
        hx.prod (ComputableInPolyTime.unary_mul' (.const 2) hp)
      have hb := hxp.polyBounded_length
      exact ((PolyBounded.const 2).mul ((PolyBounded.const cR).mul
        ((hb.add (.const 1)).pow dR))).add (.const 1)
    have hiter : IsPPTOn InEnc (encList encNat)
        (fun z => OracleComp.iterate (2 * (3 * z.2.2))
          (fun acc => (· :: acc) <$> R₁_comp (z.1, 2 * z.2.1)) []) := by
      refine IsPPTOn.iterateWith_of_bounded_growth hcount (.const []) hstep hpoly_growth ?_
      intro z acc next hnext
      rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hnext
      obtain ⟨Y, hY, rfl⟩ := hnext
      have hlenY := hRlen (z.1, 2 * z.2.1) Y hY
      rw [encList_cons, List.length_append, length_frame]
      omega
    have hsort : ComputableInPolyTime
        (fun p : (α × ℕ × ℕ) × List ℕ => ((p.2.insertionSort (· ≤ ·)).getD (3 * p.1.2.2) 0, 1))
        (encPair InEnc (encList encNat)) (encPair encNat encNat) := by
      have hsorted : ComputableInPolyTime
          (fun p : (α × ℕ × ℕ) × List ℕ => p.2.insertionSort (· ≤ ·))
          (encPair InEnc (encList encNat)) (encList encNat) :=
        ComputableInPolyTime.insertionSortWithInput
          (r := fun _ a b => a ≤ b)
          (ComputableInPolyTime.snd _ _)
          (ComputableInPolyTime.binary_le'
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.snd _ _))
      have hidx : ComputableInPolyTime
          (fun p : (α × ℕ × ℕ) × List ℕ => 3 * p.1.2.2)
          (encPair InEnc (encList encNat)) encUnary :=
        ComputableInPolyTime.unary_mul' (.const 3) (ht.comp (ComputableInPolyTime.fst _ _))
      exact ((ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
        (hsorted.prod hidx)).prod (.const 1)
    have hbranch := hiter.map_with
      (f := fun z xs => ((xs.insertionSort (· ≤ ·)).getD (3 * z.2.2) 0, 1)) hsort
    have hzero : ComputableInPolyTime (fun z : α × ℕ × ℕ => decide (z.2.2 = 0)) InEnc encBool :=
      ComputableInPolyTime.unary_eq' ht (.const 0)
    have hite := IsPPTOn.ite hzero (ComputableInPolyTime.const (0, 1)).isPPTOn hbranch
    convert hite using 1
    funext ⟨x, p, t⟩
    simp only [Function.uncurry, medProg, bind_pure_comp]
  · intro x p t hp
    dsimp only [medProg]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp only [↓reduceIte, pow_zero, sub_self, ENNReal.toReal_nonneg]
    · simp only [Nat.ne_of_gt ht, ↓reduceIte, bind_pure_comp, ProbComp.eval_map,
        eval_iterate_cons_eq_iid, PMF.map_comp, Function.comp_def, PMF.toOuterMeasure_map_apply]
      set r := 3 * t
      have hr : 0 < r := by omega
      set μ := ProbComp.eval (R₁_comp (x, 2 * p))
      let bad : ℕ → Bool := fun Y => decide (¬ ApproxExp (f x) (2 * p) Y)
      have hbad_prob : ((μ.map bad) true).toReal ≤ 1 / 4 := by
        have h1 := hR₁_acc x (2 * p) (by omega)
        have hcompl := PMF.toOuterMeasure_toReal_add_compl μ {Y | ApproxExp (f x) (2 * p) Y}
        have hmap : ((μ.map bad) true).toReal =
            (μ.toOuterMeasure {Y | ApproxExp (f x) (2 * p) Y}ᶜ).toReal := by
          rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
          congr 2; ext Y
          simp [bad]
        rw [hmap]; linarith
      have hiid := Probability.PMF.iid_card_ge_le (q := μ.map bad) (ε := 1 / 4)
        hbad_prob (by norm_num) r
      rw [Probability.PMF.iid_map, PMF.toOuterMeasure_map_apply] at hiid
      have hpow : (4 * (1 / 4 : ℝ) * (1 - 1 / 4)) ^ r ≤ (1 / 2 : ℝ) ^ t := by
        have hbase : (4 * (1 / 4 : ℝ) * (1 - 1 / 4)) ^ 3 ≤ 1 / 2 := by norm_num
        calc (4 * (1 / 4 : ℝ) * (1 - 1 / 4)) ^ (3 * t)
            = ((4 * (1 / 4 : ℝ) * (1 - 1 / 4)) ^ 3) ^ t := by rw [pow_mul]
          _ ≤ (1 / 2 : ℝ) ^ t := pow_le_pow_left₀ (by norm_num) hbase t
      have hcompl := PMF.toOuterMeasure_toReal_add_compl (Probability.PMF.iid μ (2 * r))
        ((fun v : Fin (2 * r) → ℕ =>
          (((List.ofFn v).reverse.insertionSort (· ≤ ·)).getD r 0, 1)) ⁻¹'
          {out | ApproxWithin (f x) p out.1 out.2})
      have hfail_sub :
          ((fun v : Fin (2 * r) → ℕ =>
            (((List.ofFn v).reverse.insertionSort (· ≤ ·)).getD r 0, 1)) ⁻¹'
            {out | ApproxWithin (f x) p out.1 out.2})ᶜ ⊆
          (fun (v : Fin (2 * r) → ℕ) i => bad (v i)) ⁻¹'
            {w | r ≤ (Finset.univ.filter fun i => w i = true).card} := by
        intro v hv
        simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq] at hv ⊢
        by_contra hlt
        push Not at hlt
        have hcnt : ((List.ofFn v).reverse.countP fun (y : ℕ) =>
            decide (¬ (Real.exp (-(1 / ((2 * p : ℕ) : ℝ))) * f x ≤ (y : ℝ) ∧
              (y : ℝ) ≤ Real.exp (1 / ((2 * p : ℕ) : ℝ)) * f x))) < r := by
          rw [List.countP_reverse]
          have heq : ((List.ofFn v).countP fun (y : ℕ) =>
              decide (¬ (Real.exp (-(1 / ((2 * p : ℕ) : ℝ))) * f x ≤ (y : ℝ) ∧
                (y : ℝ) ≤ Real.exp (1 / ((2 * p : ℕ) : ℝ)) * f x))) =
              (Finset.univ.filter fun i : Fin (2 * r) => bad (v i) = true).card := by
            have hof : ∀ {n : ℕ} (g : Fin n → Bool),
                (List.ofFn g).countP id = (Finset.univ.filter fun i => g i = true).card := by
              intro n g
              induction n with
              | zero => simp
              | succ n ih =>
                rw [List.ofFn_succ, List.countP_cons, Fin.card_filter_univ_succ]
                cases g 0 <;> simp [ih]
            have h1 := hof (bad ∘ v)
            rw [← List.map_ofFn, List.countP_map] at h1
            change List.countP bad (List.ofFn v) =
              (Finset.univ.filter fun i : Fin (2 * r) => bad (v i) = true).card at h1
            rw [← h1]
            exact List.countP_congr fun y _ => by simp [bad, ApproxExp]
          omega
        have hmed := sorted_median_mem_Icc hr (by simp) hcnt
        exact hv (ApproxExp.approxWithin_of_two_mul hp hmed)
      have hfail_le :
          ((Probability.PMF.iid μ (2 * r)).toOuterMeasure
            ((fun v : Fin (2 * r) → ℕ =>
              (((List.ofFn v).reverse.insertionSort (· ≤ ·)).getD r 0, 1)) ⁻¹'
              {out | ApproxWithin (f x) p out.1 out.2})ᶜ).toReal ≤ (1 / 2 : ℝ) ^ t :=
        (PMF.toOuterMeasure_toReal_mono _ hfail_sub).trans (hiid.trans hpow)
      linarith

end MedianAmplification

end Papers.arxiv_1001_4987
