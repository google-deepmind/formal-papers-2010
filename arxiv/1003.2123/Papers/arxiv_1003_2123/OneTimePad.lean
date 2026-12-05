module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. J. J. H. van Son, "Quantifying Shannon's
   Work Function for Cryptanalytic Attacks", arXiv:1003.2123, https://arxiv.org/abs/1003.2123.
   Original paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Primitives.PRG.Basic
public import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Crypto.Game
public import Papers.arxiv_1003_2123.CostModel
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Time Pad Challenges, Statistical-Distance Optimality, and Biased Keys

Formalization of Section 3.1 (`\label{OTPchallenges}`, `main.tex:605-652`) of R. J. J. H. van Son,
*Quantifying Shannon's Work Function for Cryptanalytic Attacks* (`arXiv:1003.2123`), built directly
on `Cslib.Crypto.Protocols.PerfectSecrecy`, `Cslib.Probability.PMF`, `Cslib.Crypto.PRG`, and
`CslibFrontier.Crypto.Game`.

## Main definitions

- `Papers.arxiv_1003_2123.padToLength`: pads a variable-length bit string to a common length
  `l` before XOR encryption (`main.tex:622-624`).
- `Papers.arxiv_1003_2123.otpWithKeyGen`: One-Time Pad encryption scheme over `BitVec l` with
  an arbitrary key distribution `keyGen : PMF (BitVec l)`.
- `Papers.arxiv_1003_2123.encChallengeGame`, `paddedOtpChallengeGame`: chosen-plaintext
  indistinguishability challenge games returning a `Cslib.Crypto.Game` (`main.tex:618-627`).
- `Papers.arxiv_1003_2123.anomalyGuesser`: Bayes-optimal attacker strategy choosing the
  plaintext whose implied key exhibits the higher probability (`main.tex:630-634`).

## Main results

- `Papers.arxiv_1003_2123.otp_challenge_guessingAdvantage_eq_zero`,
  `Papers.arxiv_1003_2123.paddedOtp_uniform_guessingAdvantage_eq_zero`:
  under a uniform One-Time Pad (`Cslib.Crypto.Protocols.PerfectSecrecy.otp`), every fixed-length
  or padded variable-length chosen-plaintext challenge has zero guessing advantage
  (`main.tex:635`).
- `Papers.arxiv_1003_2123.otp_workFunction_eq_top`:
  Shannon's work function for the ideal One-Time Pad at any positive advantage threshold is `⊤`.
- `Papers.arxiv_1003_2123.encChallengeGame_guessingAdvantage_le_half_dist` and
  `Papers.arxiv_1003_2123.anomalyGuesser_guessingAdvantage_eq_half_dist`:
  exact statistical-distance optimality of `anomalyGuesser`.
- `Papers.arxiv_1003_2123.otpWithKeyGen_unwinnable_iff_uniform`:
  chosen-plaintext OTP challenges are unwinnable if and only if the key distribution is uniform
  (`main.tex:630-637`).
- `Papers.arxiv_1003_2123.otp_expandingPRG_winnable`:
  an OTP keyed by any expanding PRG (`Cslib.Crypto.PRG.Generator.IsExpanding`) is always winnable
  strictly above chance (`main.tex:635-639`).
-/

public section

namespace Papers.arxiv_1003_2123

open Cslib.Crypto
open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Probability.PMF
open scoped Cslib.Probability.PMF ENNReal NNReal

/-! ### Variable-Length Padding and General-Key One-Time Pad (`main.tex:618-624`) -/

/-- Zero-pad a bit string `m : List Bool` to fixed length `l` as a `BitVec l` (`main.tex:622-624`:
"pad the shortest plaintext to the length of the longest before encryption"). -/
def padToLength (l : ℕ) (m : List Bool) : BitVec l :=
  (BitVec.ofBoolListLE m).setWidth l

/-- On equal-length bit strings fitting within `l`, `padToLength` is injective. -/
theorem padToLength_injective_of_length_eq {l : ℕ} {m₀ m₁ : List Bool}
    (hlen : m₀.length = m₁.length) (hle : m₀.length ≤ l)
    (hpad : padToLength l m₀ = padToLength l m₁) : m₀ = m₁ := by
  apply List.ext_getElem hlen
  intro i hi₀ hi₁
  have hilt : i < l := Nat.lt_of_lt_of_le hi₀ hle
  have hbit := congrArg (fun v : BitVec l ↦ v.getLsbD i) hpad
  unfold padToLength at hbit
  simp only [BitVec.getLsbD_setWidth, hilt, decide_true, Bool.true_and,
    BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₀,
    List.getElem?_eq_getElem hi₁, Option.getD_some] at hbit
  exact hbit

/-- One-Time Pad encryption scheme over `BitVec l` with an arbitrary key distribution `keyGen`.
When `keyGen = uniformOfFintype (BitVec l)`, this coincides with
`Cslib.Crypto.Protocols.PerfectSecrecy.otp l`. -/
noncomputable def otpWithKeyGen {l : ℕ} (keyGen : PMF (BitVec l)) :
    EncScheme (BitVec l) (BitVec l) (BitVec l) :=
  .ofPure keyGen (· ^^^ ·) (· ^^^ ·) fun k m ↦ by
    simp [xor_cancel_left]

/-- Under the uniform key distribution, `otpWithKeyGen` coincides with `Cslib`'s `otp`. -/
theorem otpWithKeyGen_uniform_eq_otp (l : ℕ) :
    otpWithKeyGen (uniformOfFintype (BitVec l)) = otp l := by
  unfold otpWithKeyGen
  rfl

/-- For `otpWithKeyGen keyGen`, the probability of observing ciphertext `c` given plaintext `m`
equals `keyGen (c ^^^ m)`. -/
theorem otpWithKeyGen_ciphertextDist_apply {l : ℕ} (keyGen : PMF (BitVec l))
    (m c : BitVec l) :
    (otpWithKeyGen keyGen).ciphertextDist m c = keyGen (c ^^^ m) := by
  change (keyGen.bind fun k ↦ PMF.pure (k ^^^ m)) c = keyGen (c ^^^ m)
  rw [PMF.bind_apply, tsum_eq_single (c ^^^ m)]
  · simp [xor_cancel_right]
  · intro k hk
    have hne : c ≠ k ^^^ m := by
      intro heq
      apply hk
      rw [heq, xor_cancel_right]
    simp [PMF.pure_apply, hne]

/-! ### Chosen-Plaintext Indistinguishability Challenge Game (`main.tex:618-627`) -/

/-- Two-message chosen-plaintext indistinguishability challenge game for an encryption scheme:
the Environment flips a fair coin `b`, encrypts `m₀` (`b = false`) or `m₁` (`b = true`), and the
Attacker wins iff its guess matches `b` (`main.tex:618-627`). -/
noncomputable def encChallengeGame {M K C : Type} (scheme : EncScheme M K C)
    (m₀ m₁ : M) (guess : C → PMF Bool) : Game :=
  (uniformOfFintype Bool).bind fun b ↦
    (scheme.ciphertextDist (if b then m₁ else m₀)).bind fun c ↦
      (guess c).map fun g ↦ (g == b)

/-- Variable-length padded One-Time Pad challenge game: two plaintexts `m₀, m₁ : List Bool` are
padded to `l = max m₀.length m₁.length` before XOR encryption (`main.tex:620-625`). -/
noncomputable def paddedOtpChallengeGame
    (keyGen : (l : ℕ) → PMF (BitVec l)) (m₀ m₁ : List Bool)
    (guess : BitVec (max m₀.length m₁.length) → PMF Bool) : Game :=
  encChallengeGame (otpWithKeyGen (keyGen (max m₀.length m₁.length)))
    (padToLength (max m₀.length m₁.length) m₀)
    (padToLength (max m₀.length m₁.length) m₁)
    guess

/-- For any ciphertext-indistinguishable (equivalently, perfectly secret) encryption scheme, the
chosen-plaintext challenge game reduces identically to a fair coin flip, regardless of the
plaintexts or attacker strategy (`main.tex:625-626, 635`). -/
theorem encChallengeGame_eq_fairCoin_of_perfectlySecret {M K C : Type}
    (scheme : EncScheme M K C) (hsec : scheme.PerfectlySecret)
    (m₀ m₁ : M) (guess : C → PMF Bool) :
    encChallengeGame scheme m₀ m₁ guess = uniformOfFintype Bool := by
  have hci : scheme.ciphertextDist m₁ = scheme.ciphertextDist m₀ :=
    (scheme.perfectlySecret_iff_ciphertextIndist.mp hsec) m₁ m₀
  unfold encChallengeGame
  ext r
  rw [PMF.bind_apply, tsum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, hci, uniformOfFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat]
  rw [← mul_add, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
  have hterm : ∀ c : C,
      scheme.ciphertextDist m₀ c * (PMF.map (fun g ↦ g == false) (guess c)) r +
      scheme.ciphertextDist m₀ c * (PMF.map (fun g ↦ g == true) (guess c)) r =
        scheme.ciphertextDist m₀ c := by
    intro c
    rw [← mul_add]
    have hbool : (PMF.map (fun g ↦ g == false) (guess c)) r +
        (PMF.map (fun g ↦ g == true) (guess c)) r = 1 := by
      cases r with
      | false =>
        simp only [PMF.map_apply]
        rw [tsum_bool, tsum_bool]
        simp only [Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
        rw [add_comm, ← tsum_bool]
        exact (guess c).tsum_coe
      | true =>
        simp only [PMF.map_apply]
        rw [tsum_bool, tsum_bool]
        simp only [Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.not_true,
          Bool.true_eq_false, ↓reduceIte, zero_add, add_zero]
        rw [← tsum_bool]
        exact (guess c).tsum_coe
    rw [hbool, mul_one]
  simp_rw [hterm]
  rw [(scheme.ciphertextDist m₀).tsum_coe, mul_one]

/-- Ideal One-Time Pad (`Cslib.Crypto.Protocols.PerfectSecrecy.otp`) yields a fair coin flip on
every chosen-plaintext challenge (`main.tex:635`). -/
theorem otp_challenge_eq_fairCoin (l : ℕ) (m₀ m₁ : BitVec l) (guess : BitVec l → PMF Bool) :
    encChallengeGame (otp l) m₀ m₁ guess = uniformOfFintype Bool :=
  encChallengeGame_eq_fairCoin_of_perfectlySecret (otp l) (otp_perfectlySecret l) m₀ m₁ guess

/-- Every attacker has zero guessing advantage against the ideal One-Time Pad (`main.tex:635`). -/
theorem otp_challenge_guessingAdvantage_eq_zero (l : ℕ) (m₀ m₁ : BitVec l)
    (guess : BitVec l → PMF Bool) :
    Game.guessingAdvantage (encChallengeGame (otp l) m₀ m₁ guess) = 0 := by
  rw [otp_challenge_eq_fairCoin, Game.guessingAdvantage, Game.advantage_self]

/-- Every attacker has zero guessing advantage against the variable-length padded One-Time Pad
with uniform keys (`main.tex:620-626, 635`). -/
theorem paddedOtp_uniform_guessingAdvantage_eq_zero (m₀ m₁ : List Bool)
    (guess : BitVec (max m₀.length m₁.length) → PMF Bool) :
    Game.guessingAdvantage
      (paddedOtpChallengeGame (fun n ↦ uniformOfFintype (BitVec n)) m₀ m₁ guess) = 0 := by
  unfold paddedOtpChallengeGame
  rw [otpWithKeyGen_uniform_eq_otp]
  exact otp_challenge_guessingAdvantage_eq_zero _ _ _ guess

/-- Shannon's work function for the ideal One-Time Pad is infinite (`⊤`) at any positive winning
advantage threshold `τ > 0` (`main.tex:586-589, 625-626, 635`). -/
theorem otp_workFunction_eq_top (l : ℕ) {S : Type*} (cost : S → ℝ≥0)
    (m₀ m₁ : S → BitVec l) (guess : S → BitVec l → PMF Bool)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    workFunction cost
      (fun s ↦ τ ≤ Game.guessingAdvantage (encChallengeGame (otp l) (m₀ s) (m₁ s) (guess s))) =
      ⊤ := by
  rw [workFunction_eq_top_iff]
  intro s hs
  rw [otp_challenge_guessingAdvantage_eq_zero] at hs
  exact not_lt_of_ge hs hτ

/-! ### Exact Statistical-Distance Optimality and Non-Uniform Key Converse (`main.tex:630-639`) -/

private theorem encChallengeGame_succProbability_real {M K C : Type} [Fintype C]
    (scheme : EncScheme M K C) (m₀ m₁ : M) (guess : C → PMF Bool) :
    (Game.succProbability (encChallengeGame scheme m₀ m₁ guess) : ℝ) - 1 / 2 =
      (1 / 2) * ∑ c : C,
        ((scheme.ciphertextDist m₀ c).toReal - (scheme.ciphertextDist m₁ c).toReal) *
          ((guess c false).toReal - 1 / 2) := by
  have hsum_g : ∀ c : C, (guess c false).toReal + (guess c true).toReal = 1 := by
    intro c
    have h1 : guess c false + guess c true = 1 := by
      rw [← tsum_bool]; exact (guess c).tsum_coe
    rw [← ENNReal.toReal_add ((guess c).apply_ne_top false) ((guess c).apply_ne_top true), h1,
      ENNReal.toReal_one]
  have hsum_p : ∀ m : M, ∑ c : C, (scheme.ciphertextDist m c).toReal = 1 := by
    intro m
    rw [← ENNReal.toReal_one, ← (scheme.ciphertextDist m).tsum_coe, tsum_fintype,
      ENNReal.toReal_sum fun c _ ↦ (scheme.ciphertextDist m).apply_ne_top c]
  have htrue : (encChallengeGame scheme m₀ m₁ guess true).toReal =
      (1 / 2) * ∑ c : C,
        ((scheme.ciphertextDist m₀ c).toReal * (guess c false).toReal +
          (scheme.ciphertextDist m₁ c).toReal * (guess c true).toReal) := by
    unfold encChallengeGame
    rw [PMF.bind_apply, tsum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, uniformOfFintype_apply, Fintype.card_bool,
      Nat.cast_ofNat]
    have hmap_false : ∀ c : C, (PMF.map (fun g ↦ g == false) (guess c)) true = guess c false := by
      intro c
      simp [PMF.map_apply]
    have hmap_true : ∀ c : C, (PMF.map (fun g ↦ g == true) (guess c)) true = guess c true := by
      intro c
      simp [PMF.map_apply]
    rw [PMF.bind_apply, PMF.bind_apply]
    simp_rw [hmap_false, hmap_true, tsum_fintype]
    rw [← mul_add, ← Finset.sum_add_distrib,
      ENNReal.toReal_mul, ENNReal.toReal_sum fun c _ ↦ ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ((scheme.ciphertextDist m₀).apply_ne_top c)
            ((guess c).apply_ne_top false),
          ENNReal.mul_ne_top ((scheme.ciphertextDist m₁).apply_ne_top c)
            ((guess c).apply_ne_top true)⟩]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    rw [ENNReal.toReal_add
      (ENNReal.mul_ne_top ((scheme.ciphertextDist m₀).apply_ne_top c)
        ((guess c).apply_ne_top false))
      (ENNReal.mul_ne_top ((scheme.ciphertextDist m₁).apply_ne_top c)
        ((guess c).apply_ne_top true)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
  rw [Game.coe_succProbability, htrue]
  have h1 : ∑ c : C,
      ((scheme.ciphertextDist m₀ c).toReal * (guess c false).toReal +
        (scheme.ciphertextDist m₁ c).toReal * (guess c true).toReal) - 1 =
      ∑ c : C,
        ((scheme.ciphertextDist m₀ c).toReal - (scheme.ciphertextDist m₁ c).toReal) *
          ((guess c false).toReal - 1 / 2) := by
    have hhalf : (1 : ℝ) = ∑ c : C,
        ((scheme.ciphertextDist m₀ c).toReal + (scheme.ciphertextDist m₁ c).toReal) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, hsum_p m₀, hsum_p m₁]
      norm_num
    conv_lhs => rw [hhalf]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro c _
    have hg : (guess c true).toReal = 1 - (guess c false).toReal := by linarith [hsum_g c]
    rw [hg]
    ring
  linarith

/-- Universal statistical-distance upper bound: no attacker strategy `guess` can achieve guessing
advantage exceeding half the statistical distance between the two ciphertext distributions. -/
theorem encChallengeGame_guessingAdvantage_le_half_dist {M K C : Type} [Fintype C]
    (scheme : EncScheme M K C) (m₀ m₁ : M) (guess : C → PMF Bool) :
    (Game.guessingAdvantage (encChallengeGame scheme m₀ m₁ guess) : ℝ) ≤
      dist (scheme.ciphertextDist m₀) (scheme.ciphertextDist m₁) / 2 := by
  rw [Game.coe_guessingAdvantage, encChallengeGame_succProbability_real, dist_eq]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have htri : |∑ c : C,
      ((scheme.ciphertextDist m₀ c).toReal - (scheme.ciphertextDist m₁ c).toReal) *
        ((guess c false).toReal - 1 / 2)| ≤
      ∑ c : C,
        |(scheme.ciphertextDist m₀ c).toReal - (scheme.ciphertextDist m₁ c).toReal| *
          |(guess c false).toReal - 1 / 2| := by
    calc |∑ c : C, _|
        ≤ ∑ c : C, |((scheme.ciphertextDist m₀ c).toReal - (scheme.ciphertextDist m₁ c).toReal) *
            ((guess c false).toReal - 1 / 2)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ c : C, _ := by
          apply Finset.sum_congr rfl
          intro c _
          exact abs_mul _ _
  have hle : ∑ c : C,
      |(scheme.ciphertextDist m₀ c).toReal - (scheme.ciphertextDist m₁ c).toReal| *
        |(guess c false).toReal - 1 / 2| ≤
      ∑ c : C,
        |(scheme.ciphertextDist m₀ c).toReal - (scheme.ciphertextDist m₁ c).toReal| * (1 / 2) := by
    apply Finset.sum_le_sum
    intro c _
    have h0 : 0 ≤ (guess c false).toReal := ENNReal.toReal_nonneg
    have h1 : (guess c false).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (guess c) false)
    have habs : |(guess c false).toReal - 1 / 2| ≤ 1 / 2 :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)
  rw [← Finset.sum_mul] at hle
  linarith

/-- Explicit anomaly-exploiting guesser for an OTP with key distribution `keyGen`: given
ciphertext `c`, XOR `c` with both candidate plaintexts and choose `m₁` (`true`) when the implied
key `c ^^^ m₁` has strictly higher probability than `c ^^^ m₀`, else choose `m₀` (`false`)
(`main.tex:630-634`). -/
noncomputable def anomalyGuesser {l : ℕ} (keyGen : PMF (BitVec l)) (m₀ m₁ : BitVec l)
    (c : BitVec l) : PMF Bool := by
  classical
  exact PMF.pure (decide (keyGen (c ^^^ m₀) < keyGen (c ^^^ m₁)))

/-- The anomaly-exploiting guesser achieves the exact Bayes-optimal guessing advantage equal to
half the statistical distance between the two ciphertext distributions (`main.tex:630-634`). -/
theorem anomalyGuesser_guessingAdvantage_eq_half_dist {l : ℕ}
    (keyGen : PMF (BitVec l)) (m₀ m₁ : BitVec l) :
    (Game.guessingAdvantage
        (encChallengeGame (otpWithKeyGen keyGen) m₀ m₁ (anomalyGuesser keyGen m₀ m₁)) : ℝ) =
      dist ((otpWithKeyGen keyGen).ciphertextDist m₀) ((otpWithKeyGen keyGen).ciphertextDist m₁) /
        2 := by
  classical
  rw [Game.coe_guessingAdvantage, encChallengeGame_succProbability_real, dist_eq]
  have hterm : ∀ c : BitVec l,
      (((otpWithKeyGen keyGen).ciphertextDist m₀ c).toReal -
          ((otpWithKeyGen keyGen).ciphertextDist m₁ c).toReal) *
        ((anomalyGuesser keyGen m₀ m₁ c false).toReal - 1 / 2) =
      |((otpWithKeyGen keyGen).ciphertextDist m₀ c).toReal -
          ((otpWithKeyGen keyGen).ciphertextDist m₁ c).toReal| / 2 := by
    intro c
    simp only [otpWithKeyGen_ciphertextDist_apply]
    unfold anomalyGuesser
    have hlt_iff :
        keyGen (c ^^^ m₀) < keyGen (c ^^^ m₁) ↔
          (keyGen (c ^^^ m₀)).toReal < (keyGen (c ^^^ m₁)).toReal :=
      (ENNReal.toReal_lt_toReal (keyGen.apply_ne_top _) (keyGen.apply_ne_top _)).symm
    by_cases h : keyGen (c ^^^ m₀) < keyGen (c ^^^ m₁)
    · have hr : (keyGen (c ^^^ m₀)).toReal < (keyGen (c ^^^ m₁)).toReal := hlt_iff.mp h
      have hp : (PMF.pure (decide (keyGen (c ^^^ m₀) < keyGen (c ^^^ m₁)))) false = 0 := by
        simp [h]
      rw [hp, ENNReal.toReal_zero, abs_of_neg (sub_neg.mpr hr)]
      ring
    · have hr : (keyGen (c ^^^ m₁)).toReal ≤ (keyGen (c ^^^ m₀)).toReal := by
        have hge : keyGen (c ^^^ m₁) ≤ keyGen (c ^^^ m₀) := le_of_not_gt h
        exact ENNReal.toReal_mono (keyGen.apply_ne_top _) hge
      have hp : (PMF.pure (decide (keyGen (c ^^^ m₀) < keyGen (c ^^^ m₁)))) false = 1 := by
        simp [h]
      rw [hp, ENNReal.toReal_one, abs_of_nonneg (sub_nonneg.mpr hr)]
      ring
  simp_rw [hterm, ← Finset.sum_div]
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ((∑ c : BitVec l,
      |((otpWithKeyGen keyGen).ciphertextDist m₀ c).toReal -
        ((otpWithKeyGen keyGen).ciphertextDist m₁ c).toReal|) / 2) := by
    have hsum : 0 ≤ ∑ c : BitVec l,
        |((otpWithKeyGen keyGen).ciphertextDist m₀ c).toReal -
          ((otpWithKeyGen keyGen).ciphertextDist m₁ c).toReal| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  rw [abs_of_nonneg hnonneg]
  ring

/-- Complete characterization of Section 3.1 (`main.tex:630-637`): chosen-plaintext OTP challenges
are unwinnable above chance (zero guessing advantage for every pair of plaintexts and every
guesser) if and only if the key distribution `keyGen` is uniform over `BitVec l`. -/
theorem otpWithKeyGen_unwinnable_iff_uniform {l : ℕ} (keyGen : PMF (BitVec l)) :
    (∀ (m₀ m₁ : BitVec l) (guess : BitVec l → PMF Bool),
      Game.guessingAdvantage (encChallengeGame (otpWithKeyGen keyGen) m₀ m₁ guess) = 0) ↔
      keyGen = uniformOfFintype (BitVec l) := by
  constructor
  · intro hunwin
    by_contra hne
    have hne_const : ∃ k₀ k₁ : BitVec l, keyGen k₀ ≠ keyGen k₁ := by
      by_contra hall
      push Not at hall
      apply hne
      ext k
      have hconst : ∀ x : BitVec l, keyGen x = keyGen k := fun x ↦ hall x k
      have hsum : (Fintype.card (BitVec l) : ℝ≥0∞) * keyGen k = 1 := by
        have ht := keyGen.tsum_coe
        rw [tsum_fintype] at ht
        simpa [hconst, Finset.sum_const, nsmul_eq_mul] using ht
      have hcard_ne_zero : (Fintype.card (BitVec l) : ℝ≥0∞) ≠ 0 := by
        simp [Fintype.card_ne_zero]
      have hcard_ne_top : (Fintype.card (BitVec l) : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.natCast_ne_top _
      rw [uniformOfFintype_apply]
      calc keyGen k
          = (Fintype.card (BitVec l) : ℝ≥0∞)⁻¹ *
              ((Fintype.card (BitVec l) : ℝ≥0∞) * keyGen k) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hcard_ne_zero hcard_ne_top, one_mul]
        _ = (Fintype.card (BitVec l) : ℝ≥0∞)⁻¹ := by rw [hsum, mul_one]
    obtain ⟨k₀, k₁, hk⟩ := hne_const
    let m₀ : BitVec l := 0
    let m₁ : BitVec l := k₀ ^^^ k₁
    have hzero := hunwin m₀ m₁ (anomalyGuesser keyGen m₀ m₁)
    have hdist_zero :
        dist ((otpWithKeyGen keyGen).ciphertextDist m₀)
          ((otpWithKeyGen keyGen).ciphertextDist m₁) = 0 := by
      have hadv := anomalyGuesser_guessingAdvantage_eq_half_dist keyGen m₀ m₁
      rw [hzero, NNReal.coe_zero] at hadv
      linarith
    have heq_dist := dist_eq_zero.mp hdist_zero
    have hval := congrArg (fun p : PMF (BitVec l) ↦ p k₀) heq_dist
    rw [otpWithKeyGen_ciphertextDist_apply, otpWithKeyGen_ciphertextDist_apply] at hval
    have hx0 : k₀ ^^^ m₀ = k₀ := by simp [m₀]
    have hx1 : k₀ ^^^ m₁ = k₁ := by simp [m₁, xor_cancel_left]
    rw [hx0, hx1] at hval
    exact hk hval
  · intro hunif m₀ m₁ guess
    rw [hunif, otpWithKeyGen_uniform_eq_otp]
    exact otp_challenge_guessingAdvantage_eq_zero l m₀ m₁ guess

/-- PRNG-driven OTP vulnerability (`main.tex:635-639`): if One-Time Pad keys are generated by any
expanding `Cslib` PRG `G` (`|Seed| < |BitVec l|`), then there exist plaintexts `m₀, m₁` for which
`anomalyGuesser G.outputDist m₀ m₁` wins the OTP challenge strictly above chance. -/
theorem otp_expandingPRG_winnable {Seed : Type*} [Fintype Seed] [Nonempty Seed] {l : ℕ}
    (G : PRG.Generator Seed (BitVec l)) (hG : G.IsExpanding) :
    ∃ m₀ m₁ : BitVec l,
      0 < Game.guessingAdvantage
        (encChallengeGame (otpWithKeyGen G.outputDist) m₀ m₁
          (anomalyGuesser G.outputDist m₀ m₁)) := by
  have hnotunif : G.outputDist ≠ uniformOfFintype (BitVec l) := by
    intro hunif
    exact PRG.Generator.not_secure_zero_of_isExpanding G hG
      ((PRG.Generator.secure_zero_iff_outputDist_eq_uniform G).mpr hunif)
  have hnotall : ¬ ∀ (m₀ m₁ : BitVec l) (guess : BitVec l → PMF Bool),
      Game.guessingAdvantage (encChallengeGame (otpWithKeyGen G.outputDist) m₀ m₁ guess) = 0 := by
    intro hall
    exact hnotunif ((otpWithKeyGen_unwinnable_iff_uniform G.outputDist).mp hall)
  push Not at hnotall
  obtain ⟨m₀, m₁, guess, hne⟩ := hnotall
  have hpos_guess :
      (0 : ℝ) < (Game.guessingAdvantage
        (encChallengeGame (otpWithKeyGen G.outputDist) m₀ m₁ guess) : ℝ) := by
    exact_mod_cast pos_iff_ne_zero.mpr hne
  have hle :
      (Game.guessingAdvantage
          (encChallengeGame (otpWithKeyGen G.outputDist) m₀ m₁ guess) : ℝ) ≤
        (Game.guessingAdvantage
          (encChallengeGame (otpWithKeyGen G.outputDist) m₀ m₁
            (anomalyGuesser G.outputDist m₀ m₁)) : ℝ) := by
    rw [anomalyGuesser_guessingAdvantage_eq_half_dist]
    exact encChallengeGame_guessingAdvantage_le_half_dist _ m₀ m₁ guess
  refine ⟨m₀, m₁, ?_⟩
  exact_mod_cast lt_of_lt_of_le hpos_guess hle

/-! ### Non-Degenerate Witness for Expanding PRG-Keyed OTP -/

/-- Concrete non-degenerate witness: a 1-bit-to-2-bit bit-doubling expanding PRG driving a 2-bit
OTP yields strictly positive guessing advantage (`1/2`) via `anomalyGuesser`. -/
theorem otp_expandingPRG_nonvacuity_witness :
    ∃ (G : PRG.Generator (BitVec 1) (BitVec 2)),
      G.IsExpanding ∧
      ∃ m₀ m₁ : BitVec 2,
        0 < Game.guessingAdvantage
          (encChallengeGame (otpWithKeyGen G.outputDist) m₀ m₁
            (anomalyGuesser G.outputDist m₀ m₁)) := by
  let G : PRG.Generator (BitVec 1) (BitVec 2) :=
    ⟨fun s ↦ if s = 0 then (0 : BitVec 2) else (3 : BitVec 2)⟩
  have hExp : G.IsExpanding := by
    change Fintype.card (BitVec 1) < Fintype.card (BitVec 2)
    decide
  exact ⟨G, hExp, otp_expandingPRG_winnable G hExp⟩

end Papers.arxiv_1003_2123
