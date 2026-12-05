module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pulkit Grover, Aaron B. Wagner, Anant
   Sahai, "Information embedding meets distributed control", arXiv:1003.0520 (v1),
   https://arxiv.org/abs/1003.0520, DOI: https://doi.org/10.1109/ITWKSPS.2010.5503206. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1003_0520.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Blocklength Diagonalization and Subcode Selection for Gaussian Information Embedding

This module establishes the finite measurable witness selection, subcode extraction, and
blocklength diagonalization lemmas used to pass from finite-blocklength and sub-rate achievability
bounds to asymptotic reliable coding sequences in Section 3 of Grover, Wagner, and Sahai (2010),
formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1003.0520».pickNat`,
  `Papers.«arxiv-1003.0520».pickNat_lt_imp`, `Papers.«arxiv-1003.0520».exists_pickNat_lt`,
  `Papers.«arxiv-1003.0520».pickNat_eq_of_unique`,
  `Papers.«arxiv-1003.0520».measurable_pickNat`,
  `Papers.«arxiv-1003.0520».measurable_pickNat_elim`: constructive measurable selection of the
  first satisfying index in `Fin n` and measurable elimination over the selected index.
- `Papers.«arxiv-1003.0520».exists_diag_at_fixed_M`: diagonal extraction across increasing
  error/distortion tolerances at a fixed block-message schedule `M : ℕ → ℕ+`.
- `Papers.«arxiv-1003.0520».exists_diag_reliable_of_forall_lt`: constructive diagonal sequence
  extraction across increasing blocklengths from strictly sub-rate reliable sequences with
  asymptotic MSE upper bound `C : ℝ≥0∞`.

## Source correspondence

In `InfoEmbeddingITTransFeb25.tex` (`arXiv:1003.0520v1`):
- Section 3.2 (Eq. (28), lines 353–367) and Corollary 2 (Eq. (29), lines 370–395): subcode
  selection and diagonal extraction across blocklengths (`exists_diag_at_fixed_M`,
  `exists_diag_reliable_of_forall_lt`).
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1003_0520

/-! ### Finite index selection and diagonalization across blocklengths -/

section SelectionAndDiagonalization

private noncomputable def firstNat (n : ℕ) (P : Fin n → Prop) [DecidablePred P] : ℕ → ℕ
  | 0 => n
  | k + 1 =>
    if firstNat n P k < n then firstNat n P k
    else if hk : k < n then if P ⟨k, hk⟩ then k else n
    else n

/-- Constructive selection of the smallest index `i : Fin n` satisfying `P i`, returning `n` if
no such index exists. -/
noncomputable def pickNat (n : ℕ) (P : Fin n → Prop) [DecidablePred P] : ℕ :=
  firstNat n P n

private lemma firstNat_le (n : ℕ) (P : Fin n → Prop) [DecidablePred P] :
    ∀ k : ℕ, firstNat n P k ≤ n
  | 0 => le_rfl
  | k + 1 => by
    simp only [firstNat]
    split_ifs <;> omega

private lemma firstNat_lt_imp {n : ℕ} {P : Fin n → Prop} [DecidablePred P] :
    ∀ {k : ℕ} (hlt : firstNat n P k < n), firstNat n P k < k ∧ P ⟨firstNat n P k, hlt⟩
  | 0, hlt => by simp [firstNat] at hlt
  | k + 1, hlt => by
    by_cases hprev : firstNat n P k < n
    · have heq : firstNat n P (k + 1) = firstNat n P k := by
        simp only [firstNat, ite_eq_left hprev]
      obtain ⟨h1, h2⟩ := firstNat_lt_imp hprev
      refine ⟨heq ▸ Nat.lt_succ_of_lt h1, ?_⟩
      convert h2
    · by_cases hk : k < n
      · have hPk : P ⟨k, hk⟩ := by
          by_contra hnot
          have heq : firstNat n P (k + 1) = n := by
            simp only [firstNat, hprev, ↓reduceIte, dite_eq_left hk, hnot]
          omega
        have heq : firstNat n P (k + 1) = k := by
          simp only [firstNat, hprev, ↓reduceIte, dite_eq_left hk, ite_eq_left hPk]
        refine ⟨?_, ?_⟩
        · rw [heq]; exact Nat.lt_succ_self k
        · convert hPk
      · have heq : firstNat n P (k + 1) = n := by
          simp only [firstNat, hprev, ↓reduceIte, dite_eq_right hk]
        omega

/-- If `pickNat n P < n`, then the selected index satisfies `P`. -/
theorem pickNat_lt_imp {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (hlt : pickNat n P < n) : P ⟨pickNat n P, hlt⟩ :=
  (firstNat_lt_imp hlt).2

private lemma exists_firstNat_lt {n : ℕ} {P : Fin n → Prop} [DecidablePred P] :
    ∀ {k : ℕ}, (∃ i : Fin n, i.1 < k ∧ P i) → firstNat n P k < n
  | 0, ⟨_, hi, _⟩ => by omega
  | k + 1, ⟨i, hi, hPi⟩ => by
    by_cases hprev : firstNat n P k < n
    · simpa only [firstNat, ite_eq_left hprev] using hprev
    · by_cases hk : k < n
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | hik
        · exact absurd (exists_firstNat_lt ⟨i, hik, hPi⟩) hprev
        · have heq : (⟨k, hk⟩ : Fin n) = i := Fin.ext hik.symm
          have hPk : P ⟨k, hk⟩ := heq ▸ hPi
          simpa only [firstNat, hprev, ↓reduceIte, dite_eq_left hk, ite_eq_left hPk] using hk
      · have hik : i.1 < k := by omega
        exact absurd (exists_firstNat_lt ⟨i, hik, hPi⟩) hprev

/-- If some index in `Fin n` satisfies `P`, then `pickNat n P < n`. -/
theorem exists_pickNat_lt {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (h : ∃ i : Fin n, P i) : pickNat n P < n :=
  let ⟨i, hi⟩ := h
  exists_firstNat_lt ⟨i, i.2, hi⟩

/-- If `i : Fin n` is the unique index satisfying `P`, then `pickNat n P = i.1`. -/
theorem pickNat_eq_of_unique {n : ℕ} {P : Fin n → Prop} [DecidablePred P] {i : Fin n}
    (hi : P i) (huniq : ∀ j : Fin n, P j → j = i) :
    pickNat n P = i.1 := by
  have hlt : pickNat n P < n := exists_pickNat_lt ⟨i, hi⟩
  exact congrArg Fin.val (huniq ⟨pickNat n P, hlt⟩ (pickNat_lt_imp hlt))

private lemma measurable_firstNat {α : Type*} [MeasurableSpace α] {n : ℕ}
    {P : α → Fin n → Prop} [∀ a, DecidablePred (P a)]
    (hP : ∀ i : Fin n, MeasurableSet {a | P a i}) :
    ∀ k : ℕ, Measurable (fun a ↦ firstNat n (P a) k)
  | 0 => measurable_const
  | k + 1 => by
    have ih := measurable_firstNat hP k
    simp only [firstNat]
    refine Measurable.ite (measurableSet_lt ih measurable_const) ih ?_
    by_cases hk : k < n
    · simp only [dite_eq_left hk]
      exact Measurable.ite (hP ⟨k, hk⟩) measurable_const measurable_const
    · simp only [dite_eq_right hk]
      exact measurable_const

/-- Measurability of `pickNat` under measurable predicates on `Fin n`. -/
theorem measurable_pickNat {α : Type*} [MeasurableSpace α] {n : ℕ}
    {P : α → Fin n → Prop} [∀ a, DecidablePred (P a)]
    (hP : ∀ i : Fin n, MeasurableSet {a | P a i}) :
    Measurable (fun a ↦ pickNat n (P a)) :=
  measurable_firstNat hP n

/-- Measurable branching on a bounded `ℕ`-valued index selector. -/
theorem measurable_pickNat_elim {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {n : ℕ} {idx : α → ℕ} (hidx : Measurable idx)
    {f : Fin n → α → β} (hf : ∀ i, Measurable (f i))
    {g : α → β} (hg : Measurable g) :
    Measurable (fun a ↦ if h : idx a < n then f ⟨idx a, h⟩ a else g a) := by
  intro s hs
  have hpre : (fun a ↦ if h : idx a < n then f ⟨idx a, h⟩ a else g a) ⁻¹' s =
      ({a | n ≤ idx a} ∩ g ⁻¹' s) ∪ ⋃ i : Fin n, ({a | idx a = i.1} ∩ f i ⁻¹' s) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iUnion]
    split_ifs with hlt
    · constructor
      · rintro hfa
        right
        refine ⟨⟨idx a, hlt⟩, rfl, hfa⟩
      · rintro (⟨hle, _⟩ | ⟨i, hi, hfa⟩)
        · omega
        · have heq : i = ⟨idx a, hlt⟩ := Fin.ext hi.symm
          rwa [← heq]
    · constructor
      · intro hga
        left
        exact ⟨Nat.le_of_not_lt hlt, hga⟩
      · rintro (⟨_, hga⟩ | ⟨i, hi, _⟩)
        · exact hga
        · omega
  rw [hpre]
  exact ((measurableSet_le measurable_const hidx).inter (hg hs)).union
    (MeasurableSet.iUnion fun i ↦ (hidx (measurableSet_singleton i.1)).inter (hf i hs))

private def stageAux (N : ℕ → ℕ) (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if N (k + 1) ≤ m then k + 1 else stageAux N m k

private def stageOf (N : ℕ → ℕ) (m : ℕ) : ℕ :=
  stageAux N m m

private lemma le_of_strictMono_nat {N : ℕ → ℕ} (hN : ∀ k, N k < N (k + 1)) :
    ∀ k : ℕ, k ≤ N k
  | 0 => Nat.zero_le _
  | k + 1 => by
    have hk := le_of_strictMono_nat hN k
    have hlt := hN k
    omega

private lemma stageAux_spec (N : ℕ → ℕ) (m : ℕ) (hm0 : N 0 ≤ m) :
    ∀ n : ℕ, N (stageAux N m n) ≤ m
  | 0 => hm0
  | k + 1 => by
    simp only [stageAux]
    split_ifs with h
    · exact h
    · exact stageAux_spec N m hm0 k

private lemma le_stageAux (N : ℕ → ℕ) (m k : ℕ) (hkN : N k ≤ m) :
    ∀ n : ℕ, k ≤ n → k ≤ stageAux N m n
  | 0, hkn => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkn
    subst hk0
    exact le_rfl
  | n + 1, hkn => by
    simp only [stageAux]
    split_ifs with h
    · exact hkn
    · rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hkn) with hk_lt | hk_eq
      · exact le_stageAux N m k hkN n (Nat.lt_succ_iff.mp hk_lt)
      · subst hk_eq
        exact absurd hkN h

private lemma stageOf_bounds {N : ℕ → ℕ} (hN : ∀ k, N k < N (k + 1)) {k m : ℕ}
    (hm : N k ≤ m) :
    k ≤ stageOf N m ∧ N (stageOf N m) ≤ m := by
  have hk_le_m : k ≤ m := (le_of_strictMono_nat hN k).trans hm
  have hN_mono : Monotone N := monotone_nat_of_le_succ fun j ↦ (hN j).le
  exact ⟨le_stageAux N m k hm m hk_le_m, stageAux_spec N m ((hN_mono (Nat.zero_le k)).trans hm) m⟩

private lemma exists_diag_from_N₀ {σ P R : ℝ} {C : ℝ≥0∞}
    (M_of : (ℕ → ℕ) → ℕ → ℕ+) (N₀ : ℕ → ℕ) (c_err c_mse : ℝ)
    (hc_err : 0 < c_err) (hc_mse : 0 < c_mse)
    (hstep : ∀ (N : ℕ → ℕ), (∀ k, N k < N (k + 1)) → (∀ k, N₀ k ≤ N k) →
      ∀ m : ℕ, 1 ≤ m → N₀ (stageOf N m) ≤ m →
        ∃ (enc' : Encoder m (M_of N m)) (dec' : Decoder m (M_of N m)),
          Measurable enc' ∧ Measurable dec' ∧
          (∀ idx : Fin (M_of N m), msgAvgPowerENNReal m σ enc' idx ≤ ENNReal.ofReal (m * P)) ∧
          errorProb m (M_of N m) σ enc' dec' ≤ c_err / ((stageOf N m : ℝ) + 1) ∧
          blockMSEENNReal m (M_of N m) σ enc' dec' ≤
            C + ENNReal.ofReal (c_mse / ((stageOf N m : ℝ) + 1)))
    (hrate : ∀ N : ℕ → ℕ, (∀ k, N k < N (k + 1)) → (∀ k, N₀ k ≤ N k) →
      R ≤ Filter.liminf (fun m : ℕ ↦ (m : ℝ)⁻¹ * Real.logb 2 (M_of N m)) atTop) :
    ∃ (N : ℕ → ℕ) (enc : ∀ m, Encoder m (M_of N m)) (dec : ∀ m, Decoder m (M_of N m)),
      IsReliableSequence σ P R (M_of N) enc dec ∧ seqLimsupMSEENNReal σ (M_of N) enc dec ≤ C := by
  let N0 : ℕ := max 1 (N₀ 0)
  let N : ℕ → ℕ := Nat.rec N0 (fun k prev ↦ max (prev + 1) (N₀ (k + 1)))
  have hN0_eq : N 0 = N0 := rfl
  have hN_mono : ∀ k : ℕ, N k < N (k + 1) := fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (N k)) (le_max_left _ _)
  have hN₀_le_N : ∀ k : ℕ, N₀ k ≤ N k := by
    intro k
    cases k with
    | zero => exact le_max_right _ _
    | succ k => exact le_max_right _ _
  have hm_ge1 : ∀ m : ℕ, N0 ≤ m → 1 ≤ m := fun m hm ↦ (le_max_left 1 (N₀ 0)).trans hm
  have hex_m : ∀ m : ℕ, ∃ (enc' : Encoder m (M_of N m)) (dec' : Decoder m (M_of N m)),
      (1 ≤ m → Measurable enc' ∧ Measurable dec') ∧
      (1 ≤ m → ∀ idx : Fin (M_of N m), msgAvgPowerENNReal m σ enc' idx ≤ ENNReal.ofReal (m * P)) ∧
      (N0 ≤ m →
        errorProb m (M_of N m) σ enc' dec' ≤ c_err / ((stageOf N m : ℝ) + 1) ∧
        blockMSEENNReal m (M_of N m) σ enc' dec' ≤
          C + ENNReal.ofReal (c_mse / ((stageOf N m : ℝ) + 1))) := by
    intro m
    by_cases hmN : N0 ≤ m
    · have hNj : N₀ (stageOf N m) ≤ m :=
        (hN₀_le_N _).trans (stageOf_bounds hN_mono (k := 0) (show N 0 ≤ m from hmN)).2
      obtain ⟨enc', dec', henc', hdec', hpow', herr', hmse'⟩ :=
        hstep N hN_mono hN₀_le_N m (hm_ge1 m hmN) hNj
      exact ⟨enc', dec', fun _ ↦ ⟨henc', hdec'⟩, fun _ ↦ hpow', fun _ ↦ ⟨herr', hmse'⟩⟩
    · refine ⟨fun p ↦ p.2, fun _ ↦ (⟨0, (M_of N m).2⟩, 0),
        fun _ ↦ ⟨measurable_snd, measurable_const⟩,
        fun _ idx ↦ ?_,
        fun h ↦ absurd h hmN⟩
      rw [msgAvgPowerENNReal_def]
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        ENNReal.ofReal_zero, lintegral_const, zero_mul]
      exact bot_le
  choose enc dec hmeas_ed hpow_ed hbound_ed using hex_m
  refine ⟨N, enc, dec, ⟨hrate N hN_mono hN₀_le_N, fun m hm ↦ hmeas_ed m hm,
    fun m hm idx ↦ hpow_ed m hm idx, ?_⟩, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos hε hc_err)
    refine ⟨N k, fun m hm ↦ ?_⟩
    have hm0 : N0 ≤ m :=
      (monotone_nat_of_le_succ (fun j ↦ (hN_mono j).le) (Nat.zero_le k)).trans hm
    have hk_le_j : k ≤ stageOf N m := (stageOf_bounds hN_mono hm).1
    have hj_le_k : 1 / ((stageOf N m : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      have hk_cast : (k : ℝ) ≤ (stageOf N m : ℝ) := Nat.cast_le.mpr hk_le_j
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (errorProb_nonneg m (M_of N m) σ (enc m) (dec m))]
    calc errorProb m (M_of N m) σ (enc m) (dec m)
        ≤ c_err / ((stageOf N m : ℝ) + 1) := (hbound_ed m hm0).1
      _ = c_err * (1 / ((stageOf N m : ℝ) + 1)) := by ring
      _ ≤ c_err * (1 / ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left hj_le_k hc_err.le
      _ < ε := (lt_div_iff₀' hc_err).mp hk
  · rcases eq_top_or_lt_top C with rfl | hC_lt
    · exact le_top
    · rw [seqLimsupMSEENNReal_def, limsup_le_iff]
      intro y hy
      have h_tendsto : Tendsto (fun k : ℕ ↦ C + ENNReal.ofReal (c_mse / ((k : ℝ) + 1)))
          atTop (nhds C) := by
        have h0 : Tendsto (fun k : ℕ ↦ C.toReal + c_mse / ((k : ℝ) + 1))
            atTop (nhds (C.toReal + 0)) := by
          refine tendsto_const_nhds.add ?_
          simpa [div_eq_mul_inv] using
            (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c_mse)
        have h1 := ENNReal.tendsto_ofReal h0
        rw [add_zero, ENNReal.ofReal_toReal hC_lt.ne] at h1
        refine h1.congr fun k ↦ ?_
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
          ENNReal.ofReal_toReal hC_lt.ne]
      obtain ⟨k, hk⟩ := (h_tendsto.eventually (gt_mem_nhds hy)).exists
      refine Filter.eventually_atTop.mpr ⟨N k, fun m hm ↦ ?_⟩
      have hm0 : N0 ≤ m :=
        (monotone_nat_of_le_succ (fun j ↦ (hN_mono j).le) (Nat.zero_le k)).trans hm
      have hk_le_j : k ≤ stageOf N m := (stageOf_bounds hN_mono hm).1
      have hj_le_k : ENNReal.ofReal (c_mse / ((stageOf N m : ℝ) + 1)) ≤
          ENNReal.ofReal (c_mse / ((k : ℝ) + 1)) := by
        apply ENNReal.ofReal_le_ofReal
        have hk_cast : (k : ℝ) ≤ (stageOf N m : ℝ) := Nat.cast_le.mpr hk_le_j
        exact div_le_div_of_nonneg_left hc_mse.le (by positivity) (by linarith)
      exact ((hbound_ed m hm0).2.trans (add_le_add_right hj_le_k C)).trans_lt hk

/-- Diagonal sequence extraction across vanishing MSE slacks at a fixed message-count schedule. -/
theorem exists_diag_at_fixed_M {σ P R : ℝ} {C : ℝ≥0∞}
    (M : ℕ → ℕ+)
    (hseq : ∀ k : ℕ, ∃ (enc : ∀ m, Encoder m (M m)) (dec : ∀ m, Decoder m (M m)),
      IsReliableSequence σ P R M enc dec ∧
        seqLimsupMSEENNReal σ M enc dec ≤ C + ENNReal.ofReal (1 / ((k : ℝ) + 1))) :
    ∃ (enc : ∀ m, Encoder m (M m)) (dec : ∀ m, Decoder m (M m)),
      IsReliableSequence σ P R M enc dec ∧ seqLimsupMSEENNReal σ M enc dec ≤ C := by
  choose enc_k dec_k hrel_k hmse_k using hseq
  have hN₀ : ∀ k : ℕ, ∃ N₀ : ℕ, ∀ m : ℕ, N₀ ≤ m →
      errorProb m (M m) σ (enc_k k m) (dec_k k m) ≤ 1 / ((k : ℝ) + 1) ∧
      blockMSEENNReal m (M m) σ (enc_k k m) (dec_k k m) ≤
        C + ENNReal.ofReal (2 / ((k : ℝ) + 1)) := by
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have herr_ev : ∀ᶠ m : ℕ in atTop,
        errorProb m (M m) σ (enc_k k m) (dec_k k m) ≤ 1 / ((k : ℝ) + 1) :=
      ((hrel_k k).2.2.2.eventually (gt_mem_nhds hk_pos)).mono fun m hm ↦ hm.le
    have hmse_ev : ∀ᶠ m : ℕ in atTop,
        blockMSEENNReal m (M m) σ (enc_k k m) (dec_k k m) ≤
          C + ENNReal.ofReal (2 / ((k : ℝ) + 1)) := by
      rcases eq_top_or_lt_top C with rfl | hC_lt
      · exact Eventually.of_forall fun _ ↦ le_top
      · have hlt : C + ENNReal.ofReal (1 / ((k : ℝ) + 1)) <
            C + ENNReal.ofReal (2 / ((k : ℝ) + 1)) :=
          ENNReal.add_lt_add_left hC_lt.ne
            ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
              (div_lt_div_of_pos_right one_lt_two (by positivity)))
        exact (eventually_lt_of_limsup_lt ((hmse_k k).trans_lt hlt)).mono fun m hm ↦ hm.le
    exact Filter.eventually_atTop.mp (herr_ev.and hmse_ev)
  choose N₀ hN₀_spec using hN₀
  obtain ⟨_, enc, dec, hrel, hmse⟩ :=
    exists_diag_from_N₀ (fun _ ↦ M) N₀ 1 2 zero_lt_one zero_lt_two
      (fun N _ _ m hm1 hmN ↦
        ⟨enc_k (stageOf N m) m, dec_k (stageOf N m) m, ((hrel_k _).2.1 m hm1).1,
          ((hrel_k _).2.1 m hm1).2, (hrel_k _).2.2.1 m hm1,
          (hN₀_spec _ m hmN).1, (hN₀_spec _ m hmN).2⟩)
      (fun _ _ _ ↦ (hrel_k 0).1)
  exact ⟨enc, dec, hrel, hmse⟩

private lemma exists_subset_avg_le {A B : ℕ} (hB1 : 1 ≤ B) (hBA : B ≤ A) (f : Fin A → ℝ) :
    ∃ S₀ ∈ Finset.powersetCard B (Finset.univ : Finset (Fin A)),
      (B : ℝ)⁻¹ * ∑ i ∈ S₀, f i ≤ (A : ℝ)⁻¹ * ∑ i : Fin A, f i := by
  have hne : (Finset.powersetCard B (Finset.univ : Finset (Fin A))).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hBA)
  obtain ⟨S₀, hS₀_mem, hS₀_min⟩ :=
    Finset.exists_min_image _ (fun S : Finset (Fin A) ↦ ∑ i ∈ S, f i) hne
  refine ⟨S₀, hS₀_mem, ?_⟩
  have hsum_le :
      ((Finset.powersetCard B (Finset.univ : Finset (Fin A))).card : ℝ) * ∑ i ∈ S₀, f i ≤
        ∑ S ∈ Finset.powersetCard B (Finset.univ : Finset (Fin A)), ∑ i ∈ S, f i := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun S hS ↦ hS₀_min S hS
  have hswap :
      (∑ S ∈ Finset.powersetCard B (Finset.univ : Finset (Fin A)), ∑ i ∈ S, f i) =
        ∑ i : Fin A,
          (((Finset.powersetCard B (Finset.univ : Finset (Fin A))).filter
            (fun S ↦ i ∈ S)).card : ℝ) * f i := by
    have hrew : ∀ S : Finset (Fin A),
        (∑ i ∈ S, f i) = ∑ i : Fin A, if i ∈ S then f i else 0 := fun S ↦ by
      simp [Finset.sum_ite_mem]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard_filter : ∀ i : Fin A,
      ((Finset.powersetCard B (Finset.univ : Finset (Fin A))).filter (fun S ↦ i ∈ S)).card =
        (A - 1).choose (B - 1) := by
    intro i
    have hbij :
        (Finset.powersetCard B (Finset.univ : Finset (Fin A))).filter (fun S ↦ i ∈ S) =
          (Finset.powersetCard (B - 1) ((Finset.univ : Finset (Fin A)).erase i)).image
            (fun T ↦ insert i T) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨hcard, hiS⟩
        refine ⟨S.erase i, ⟨Finset.erase_subset_erase i (Finset.subset_univ S), ?_⟩,
          Finset.insert_erase hiS⟩
        rw [Finset.card_erase_of_mem hiS, hcard]
      · rintro ⟨T, ⟨hT_sub, hT_card⟩, rfl⟩
        have hiT : i ∉ T := fun h ↦ (Finset.mem_erase.mp (hT_sub h)).1 rfl
        refine ⟨?_, Finset.mem_insert_self i T⟩
        rw [Finset.card_insert_of_notMem hiT, hT_card]
        omega
    rw [hbij, Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]
    · intro T₁ hT₁ T₂ hT₂ heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hT₁ hT₂
      have hi1 : i ∉ T₁ := fun h ↦ (Finset.mem_erase.mp (hT₁.1 h)).1 rfl
      have hi2 : i ∉ T₂ := fun h ↦ (Finset.mem_erase.mp (hT₂.1 h)).1 rfl
      have her1 : (insert i T₁).erase i = T₁ := Finset.erase_insert hi1
      have her2 : (insert i T₂).erase i = T₂ := Finset.erase_insert hi2
      rw [← her1, ← her2, heq]
  have hcard_all :
      (Finset.powersetCard B (Finset.univ : Finset (Fin A))).card = A.choose B := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard_all, hswap] at hsum_le
  simp_rw [hcard_filter, ← Finset.mul_sum] at hsum_le
  have hchoose_nat : B * A.choose B = A * (A - 1).choose (B - 1) := by
    obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
    obtain ⟨a, rfl⟩ : ∃ a, A = a + 1 := ⟨A - 1, by omega⟩
    simpa [mul_comm] using (Nat.add_one_mul_choose_eq a b).symm
  have hchoose_real : (B : ℝ) * (A.choose B : ℝ) = (A : ℝ) * ((A - 1).choose (B - 1) : ℝ) := by
    exact_mod_cast hchoose_nat
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB1
  have hA_pos : (0 : ℝ) < A := Nat.cast_pos.mpr (hB1.trans hBA)
  have hch_pos : (0 : ℝ) < (A.choose B : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hBA)
  rw [inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ hB_pos hA_pos]
  have hmul := mul_le_mul_of_nonneg_left hsum_le hA_pos.le
  have hrew1 : (A : ℝ) * ((A.choose B : ℝ) * ∑ i ∈ S₀, f i) =
      (A.choose B : ℝ) * ((∑ i ∈ S₀, f i) * (A : ℝ)) := by ring
  have hrew2 : (A : ℝ) * (((A - 1).choose (B - 1) : ℝ) * ∑ i : Fin A, f i) =
      (A.choose B : ℝ) * ((∑ i : Fin A, f i) * (B : ℝ)) := by
    calc (A : ℝ) * (((A - 1).choose (B - 1) : ℝ) * ∑ i : Fin A, f i)
        = ((A : ℝ) * ((A - 1).choose (B - 1) : ℝ)) * ∑ i : Fin A, f i := by ring
      _ = ((B : ℝ) * (A.choose B : ℝ)) * ∑ i : Fin A, f i := by rw [← hchoose_real]
      _ = (A.choose B : ℝ) * ((∑ i : Fin A, f i) * (B : ℝ)) := by ring
  rw [hrew1, hrew2] at hmul
  exact le_of_mul_le_mul_left hmul hch_pos

/-- Conditional decoding error probability for message `i`. -/
@[expose] noncomputable def condErr (m A : ℕ) (σ : ℝ) (enc : Encoder m A) (dec : Decoder m A)
    (i : Fin A) : ℝ :=
  ((iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩).prod (iidGaussian m 1)).real
    {p | (dec (enc (i, p.1) + p.2)).1 ≠ i}

/-- Definitional unfolding of `condErr`. -/
theorem condErr_def (m A : ℕ) (σ : ℝ) (enc : Encoder m A) (dec : Decoder m A) (i : Fin A) :
    condErr m A σ enc dec i =
      ((iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩).prod (iidGaussian m 1)).real
        {p | (dec (enc (i, p.1) + p.2)).1 ≠ i} := rfl

/-- Conditional per-letter mean squared distortion for message `i`. -/
@[expose] noncomputable def condDist (m A : ℕ) (σ : ℝ) (enc : Encoder m A) (dec : Decoder m A)
    (i : Fin A) : ℝ :=
  (m : ℝ)⁻¹ * ∫ p, ‖enc (i, p.1) - (dec (enc (i, p.1) + p.2)).2‖ ^ 2
    ∂((iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩).prod (iidGaussian m 1))

/-- Definitional unfolding of `condDist`. -/
theorem condDist_def (m A : ℕ) (σ : ℝ) (enc : Encoder m A) (dec : Decoder m A) (i : Fin A) :
    condDist m A σ enc dec i =
      (m : ℝ)⁻¹ * ∫ p, ‖enc (i, p.1) - (dec (enc (i, p.1) + p.2)).2‖ ^ 2
        ∂((iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩).prod (iidGaussian m 1)) := rfl

/-- Associativity measure-preserving equivalence for `experimentMeasure`. -/
theorem measurePreserving_experimentAssoc (m A : ℕ) [NeZero A] (σ : ℝ) :
    MeasurePreserving
      (MeasurableEquiv.prodAssoc (α := Fin A)
        (β := EuclideanSpace ℝ (Fin m)) (γ := EuclideanSpace ℝ (Fin m)))
      (experimentMeasure m A σ)
      (((PMF.uniformFintype (Fin A)).toMeasure).prod
        ((iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩).prod (iidGaussian m 1))) := by
  let _ : IsProbabilityMeasure (PMF.uniformFintype (Fin A)).toMeasure :=
    PMF.toMeasure.isProbabilityMeasure _
  let _ : IsProbabilityMeasure (iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureIidGaussian m _
  let _ : IsProbabilityMeasure (iidGaussian m 1) :=
    instIsProbabilityMeasureIidGaussian m 1
  rw [experimentMeasure_def]
  exact measurePreserving_prodAssoc _ _ _

/-- Message-uniform average decomposition of `errorProb`. -/
theorem errorProb_eq_avg_condErr (m A : ℕ) [NeZero A] (σ : ℝ) {enc : Encoder m A}
    {dec : Decoder m A} (henc : Measurable enc) (hdec : Measurable dec) :
    errorProb m A σ enc dec = (A : ℝ)⁻¹ * ∑ i : Fin A, condErr m A σ enc dec i := by
  let μA := (PMF.uniformFintype (Fin A)).toMeasure
  let μSZ := (iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩).prod (iidGaussian m 1)
  let _ : IsProbabilityMeasure μA := PMF.toMeasure.isProbabilityMeasure _
  let _ : IsProbabilityMeasure (iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureIidGaussian m _
  let _ : IsProbabilityMeasure (iidGaussian m 1) := instIsProbabilityMeasureIidGaussian m 1
  let E : Set ((Fin A × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) :=
    {ω | decodedMsgRV enc dec ω ≠ msgRV ω}
  have hE_meas : MeasurableSet E :=
    (measurableSet_eq_fun (measurable_decodedMsgRV henc hdec) measurable_msgRV).compl
  let E' := MeasurableEquiv.prodAssoc.symm ⁻¹' E
  have hE_eq : (experimentMeasure m A σ).real E = (μA.prod μSZ).real E' := by
    rw [Measure.real, Measure.real,
      (measurePreserving_experimentAssoc m A σ).symm.measure_preimage hE_meas.nullMeasurableSet]
  rw [errorProb_def, hE_eq, Measure.real,
    Measure.prod_apply (MeasurableEquiv.prodAssoc.symm.measurable hE_meas)]
  have h_int : (∫⁻ i : Fin A, μSZ (Prod.mk i ⁻¹' E') ∂μA) =
      ∑ i : Fin A, ENNReal.ofReal ((A : ℝ)⁻¹ * condErr m A σ enc dec i) := by
    rw [lintegral_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hμA_i : μA {i} = ENNReal.ofReal (A : ℝ)⁻¹ := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.ofReal_inv_of_pos
        (Nat.cast_pos.mpr (NeZero.pos A)), ENNReal.ofReal_natCast]
    have hpre_i : Prod.mk i ⁻¹' E' = {p | (dec (enc (i, p.1) + p.2)).1 ≠ i} := by ext p; rfl
    rw [hμA_i, hpre_i, mul_comm,
      ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg A)), condErr, Measure.real]
    congr 2
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hcond_nn : ∀ i : Fin A, 0 ≤ condErr m A σ enc dec i := fun _ ↦ measureReal_nonneg
  rw [h_int, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg A)) (hcond_nn _)),
    ← Finset.mul_sum]

/-- Message-uniform average decomposition of `blockMSE`. -/
theorem blockMSE_eq_avg_condDist (m A : ℕ) [NeZero A] (σ : ℝ) {enc : Encoder m A}
    {dec : Decoder m A}
    (hint : Integrable (fun ω ↦ ‖modifiedHostRV enc ω - decodedHostRV enc dec ω‖ ^ 2)
      (experimentMeasure m A σ)) :
    blockMSE m A σ enc dec = (A : ℝ)⁻¹ * ∑ i : Fin A, condDist m A σ enc dec i := by
  let μA := (PMF.uniformFintype (Fin A)).toMeasure
  let μSZ := (iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩).prod (iidGaussian m 1)
  let _ : IsProbabilityMeasure μA := PMF.toMeasure.isProbabilityMeasure _
  let _ : IsProbabilityMeasure (iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureIidGaussian m _
  let _ : IsProbabilityMeasure (iidGaussian m 1) := instIsProbabilityMeasureIidGaussian m 1
  let f := fun ω ↦ ‖modifiedHostRV enc ω - decodedHostRV enc dec ω‖ ^ 2
  let eAssoc := MeasurableEquiv.prodAssoc (α := Fin A)
    (β := EuclideanSpace ℝ (Fin m)) (γ := EuclideanSpace ℝ (Fin m))
  have hf_int' : Integrable (f ∘ eAssoc.symm) (μA.prod μSZ) :=
    ((measurePreserving_experimentAssoc m A σ).symm.integrable_comp_emb
      eAssoc.symm.measurableEmbedding).mpr hint
  rw [blockMSE_def]
  change (m : ℝ)⁻¹ * (∫ ω, f ω ∂(experimentMeasure m A σ)) = _
  rw [← (measurePreserving_experimentAssoc m A σ).symm.integral_comp' f]
  change (m : ℝ)⁻¹ * (∫ x, (f ∘ eAssoc.symm) x ∂(μA.prod μSZ)) = _
  rw [integral_prod _ hf_int', integral_fintype (hf_int'.integral_prod_left)]
  have hsum : (∑ i : Fin A, μA.real {i} • ∫ p, (f ∘ eAssoc.symm) (i, p) ∂μSZ) =
      (A : ℝ)⁻¹ * ∑ i : Fin A, ∫ p, ‖enc (i, p.1) - (dec (enc (i, p.1) + p.2)).2‖ ^ 2 ∂μSZ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hμA_i : μA.real {i} = (A : ℝ)⁻¹ := by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [hμA_i, smul_eq_mul]; rfl
  rw [hsum]; simp_rw [condDist, ← Finset.mul_sum]; ring

private lemma forall_of_ae_uniformFintype {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {P : α → Prop}
    (h : ∀ᵐ i ∂(PMF.uniformFintype α).toMeasure, P i) (i : α) : P i := by
  by_contra hi
  have hle : (PMF.uniformFintype α).toMeasure {i} ≤
      (PMF.uniformFintype α).toMeasure {j | ¬ P j} :=
    measure_mono (Set.singleton_subset_iff.mpr hi)
  rw [ae_iff] at h
  rw [h, nonpos_iff_eq_zero, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
    PMF.uniformFintype_apply] at hle
  simp at hle

private lemma subcode_of_subset {m A B : ℕ} [NeZero A] [NeZero B] (σ : ℝ)
    {enc : Encoder m A} {dec : Decoder m A} (henc : Measurable enc) (hdec : Measurable dec)
    (S₀ : Finset (Fin A)) (hcard : S₀.card = B) :
    ∃ (enc' : Encoder m B) (dec' : Decoder m B),
      Measurable enc' ∧ Measurable dec' ∧
      (∀ idx : Fin B, ∃ i : Fin A, ∀ s, enc' (idx, s) = enc (i, s)) ∧
      errorProb m B σ enc' dec' ≤ (B : ℝ)⁻¹ * ∑ i ∈ S₀, condErr m A σ enc dec i ∧
      (Integrable (fun ω ↦ ‖modifiedHostRV enc ω - decodedHostRV enc dec ω‖ ^ 2)
          (experimentMeasure m A σ) →
        Integrable (fun ω ↦ ‖modifiedHostRV enc' ω - decodedHostRV enc' dec' ω‖ ^ 2)
          (experimentMeasure m B σ) ∧
        blockMSE m B σ enc' dec' = (B : ℝ)⁻¹ * ∑ i ∈ S₀, condDist m A σ enc dec i) := by
  classical
  let e : Fin B ≃ S₀ := (finCongr hcard.symm).trans S₀.equivFin.symm
  let enc' : Encoder m B := fun p ↦ enc ((e p.1).1, p.2)
  let dec' : Decoder m B := fun y ↦
    let res := dec y
    (if h : res.1 ∈ S₀ then e.symm ⟨res.1, h⟩ else ⟨0, NeZero.pos B⟩, res.2)
  have henc' : Measurable enc' :=
    henc.comp ((measurable_of_countable (fun idx : Fin B ↦ (e idx).1)).prodMap measurable_id)
  have hdec' : Measurable dec' :=
    Measurable.prodMk
      ((measurable_of_countable (fun r1 : Fin A ↦
        if h : r1 ∈ S₀ then e.symm ⟨r1, h⟩ else (⟨0, NeZero.pos B⟩ : Fin B))).comp
        (measurable_fst.comp hdec))
      (measurable_snd.comp hdec)
  refine ⟨enc', dec', henc', hdec', fun idx ↦ ⟨(e idx).1, fun _ ↦ rfl⟩, ?_, ?_⟩
  · rw [errorProb_eq_avg_condErr m B σ henc' hdec']
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg B))
    have hidx : ∀ idx : Fin B, condErr m B σ enc' dec' idx ≤ condErr m A σ enc dec (e idx).1 := by
      intro idx
      let _ : IsProbabilityMeasure (iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩) :=
        instIsProbabilityMeasureIidGaussian m _
      let _ : IsProbabilityMeasure (iidGaussian m 1) := instIsProbabilityMeasureIidGaussian m 1
      refine measureReal_mono fun p hp heq ↦ hp ?_
      have hmem : (dec (enc ((e idx).1, p.1) + p.2)).1 ∈ S₀ := by rw [heq]; exact (e idx).2
      dsimp only [dec', enc']
      rw [dite_eq_left hmem]
      have hsub : (⟨(dec (enc ((e idx).1, p.1) + p.2)).1, hmem⟩ : S₀) = e idx := Subtype.ext heq
      rw [hsub, Equiv.symm_apply_apply]
    have hsum : (∑ idx : Fin B, condErr m A σ enc dec (e idx).1) =
        ∑ i ∈ S₀, condErr m A σ enc dec i := by
      rw [← Finset.sum_coe_sort S₀]
      exact Equiv.sum_comp e (fun x : S₀ ↦ condErr m A σ enc dec x.1)
    exact (Finset.sum_le_sum fun idx _ ↦ hidx idx).trans_eq hsum
  · intro hintA
    let μA := (PMF.uniformFintype (Fin A)).toMeasure
    let μB := (PMF.uniformFintype (Fin B)).toMeasure
    let μSZ := (iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩).prod (iidGaussian m 1)
    let _ : IsProbabilityMeasure μA := PMF.toMeasure.isProbabilityMeasure _
    let _ : IsProbabilityMeasure μB := PMF.toMeasure.isProbabilityMeasure _
    let _ : IsProbabilityMeasure (iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩) :=
      instIsProbabilityMeasureIidGaussian m _
    let _ : IsProbabilityMeasure (iidGaussian m 1) := instIsProbabilityMeasureIidGaussian m 1
    let fA := fun ω ↦ ‖modifiedHostRV enc ω - decodedHostRV enc dec ω‖ ^ 2
    let fB := fun ω ↦ ‖modifiedHostRV enc' ω - decodedHostRV enc' dec' ω‖ ^ 2
    let eAssocA := MeasurableEquiv.prodAssoc (α := Fin A)
      (β := EuclideanSpace ℝ (Fin m)) (γ := EuclideanSpace ℝ (Fin m))
    let eAssocB := MeasurableEquiv.prodAssoc (α := Fin B)
      (β := EuclideanSpace ℝ (Fin m)) (γ := EuclideanSpace ℝ (Fin m))
    have hfA_meas : AEStronglyMeasurable (fA ∘ eAssocA.symm) (μA.prod μSZ) :=
      ((continuous_norm.measurable.comp
        ((measurable_modifiedHostRV henc).sub
          (measurable_decodedHostRV henc hdec))).pow_const 2 |>.comp
        eAssocA.symm.measurable).aestronglyMeasurable
    have hfA_int' : Integrable (fA ∘ eAssocA.symm) (μA.prod μSZ) :=
      ((measurePreserving_experimentAssoc m A σ).symm.integrable_comp_emb
        eAssocA.symm.measurableEmbedding).mpr hintA
    have hi_int : ∀ i : Fin A, Integrable (fun p ↦ fA (eAssocA.symm (i, p))) μSZ :=
      forall_of_ae_uniformFintype ((integrable_prod_iff hfA_meas).mp hfA_int').1
    have hfB_meas : AEStronglyMeasurable (fB ∘ eAssocB.symm) (μB.prod μSZ) :=
      ((continuous_norm.measurable.comp
        ((measurable_modifiedHostRV henc').sub
          (measurable_decodedHostRV henc' hdec'))).pow_const 2 |>.comp
        eAssocB.symm.measurable).aestronglyMeasurable
    have hfB_int' : Integrable (fB ∘ eAssocB.symm) (μB.prod μSZ) := by
      rw [integrable_prod_iff hfB_meas]
      exact ⟨ae_of_all _ fun idx ↦ hi_int (e idx).1, Integrable.of_finite⟩
    have hintB : Integrable fB (experimentMeasure m B σ) :=
      ((measurePreserving_experimentAssoc m B σ).symm.integrable_comp_emb
        eAssocB.symm.measurableEmbedding).mp hfB_int'
    refine ⟨hintB, ?_⟩
    rw [blockMSE_eq_avg_condDist m B σ hintB]
    congr 1
    have hsum : (∑ idx : Fin B, condDist m A σ enc dec (e idx).1) =
        ∑ i ∈ S₀, condDist m A σ enc dec i := by
      rw [← Finset.sum_coe_sort S₀]
      exact Equiv.sum_comp e (fun x : S₀ ↦ condDist m A σ enc dec x.1)
    rw [← hsum]
    exact Finset.sum_congr rfl fun idx _ ↦ rfl

/-- Constructive diagonal selection across blocklengths from strictly sub-rate reliable
sequences. -/
theorem exists_diag_reliable_of_forall_lt {σ P R : ℝ} (hR : 0 < R) {C : ℝ≥0∞}
    (hseq : ∀ R' : ℝ, 0 ≤ R' → R' < R →
      ∃ (M : ℕ → ℕ+) (enc : ∀ m, Encoder m (M m)) (dec : ∀ m, Decoder m (M m)),
        IsReliableSequence σ P R' M enc dec ∧ seqLimsupMSEENNReal σ M enc dec ≤ C) :
    ∃ (M : ℕ → ℕ+) (enc : ∀ m, Encoder m (M m)) (dec : ∀ m, Decoder m (M m)),
      IsReliableSequence σ P R M enc dec ∧ seqLimsupMSEENNReal σ M enc dec ≤ C := by
  let Rk : ℕ → ℝ := fun k ↦ max (R / 2) (R - 1 / ((k : ℝ) + 1))
  have hRk_bounds : ∀ k : ℕ, 0 < Rk k ∧ Rk k < R := fun k ↦
    ⟨lt_of_lt_of_le (half_pos hR) (le_max_left _ _),
      max_lt (half_lt_self hR) (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])⟩
  choose M_k enc_k dec_k hrel_k hmse_k using
    fun k ↦ hseq (Rk k) (hRk_bounds k).1.le (hRk_bounds k).2
  have hN₀ : ∀ k : ℕ, ∃ N₀ : ℕ, ∀ m : ℕ, N₀ ≤ m →
      1 ≤ m ∧
      Rk k - 1 / ((k : ℝ) + 1) ≤ (m : ℝ)⁻¹ * Real.logb 2 (M_k k m) ∧
      errorProb m (M_k k m) σ (enc_k k m) (dec_k k m) ≤ 1 / (((k : ℝ) + 1) ^ 2) ∧
      blockMSEENNReal m (M_k k m) σ (enc_k k m) (dec_k k m) ≤
        C + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hk2_pos : (0 : ℝ) < 1 / (((k : ℝ) + 1) ^ 2) := by positivity
    have hrate_ev : ∀ᶠ m : ℕ in atTop,
        Rk k - 1 / ((k : ℝ) + 1) ≤ (m : ℝ)⁻¹ * Real.logb 2 (M_k k m) := by
      let S_rate : Set ℝ := {a : ℝ | ∀ᶠ m : ℕ in atTop, a ≤ (m : ℝ)⁻¹ * Real.logb 2 (M_k k m)}
      have hS_ne : S_rate.Nonempty := ⟨0, Eventually.of_forall fun m ↦
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
          (Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr (M_k k m).2))⟩
      have hlt_sup : Rk k - 1 / ((k : ℝ) + 1) < sSup S_rate := by
        have hlim := (hrel_k k).1
        rw [Filter.liminf_eq] at hlim
        exact lt_of_lt_of_le (by linarith) hlim
      obtain ⟨b, hb_mem, hb_gt⟩ := exists_lt_of_lt_csSup hS_ne hlt_sup
      exact hb_mem.mono fun m hm ↦ hb_gt.le.trans hm
    have herr_ev : ∀ᶠ m : ℕ in atTop,
        errorProb m (M_k k m) σ (enc_k k m) (dec_k k m) ≤ 1 / (((k : ℝ) + 1) ^ 2) :=
      ((hrel_k k).2.2.2.eventually (gt_mem_nhds hk2_pos)).mono fun m hm ↦ hm.le
    have hmse_ev : ∀ᶠ m : ℕ in atTop,
        blockMSEENNReal m (M_k k m) σ (enc_k k m) (dec_k k m) ≤
          C + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
      rcases eq_top_or_lt_top C with rfl | hC_lt
      · exact Eventually.of_forall fun _ ↦ le_top
      · have hlt : C < C + ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
          ENNReal.lt_add_right hC_lt.ne (ENNReal.ofReal_pos.mpr hk_pos).ne'
        exact (eventually_lt_of_limsup_lt ((hmse_k k).trans_lt hlt)).mono fun m hm ↦ hm.le
    obtain ⟨N₀, hN₀_spec⟩ := Filter.eventually_atTop.mp
      ((eventually_ge_atTop 1).and (hrate_ev.and (herr_ev.and hmse_ev)))
    exact ⟨N₀, fun m hm ↦
      ⟨(hN₀_spec m hm).1, (hN₀_spec m hm).2.1, (hN₀_spec m hm).2.2.1, (hN₀_spec m hm).2.2.2⟩⟩
  choose N₀ hN₀_spec using hN₀
  let M_of : (ℕ → ℕ) → ℕ → ℕ+ := fun N m ↦ min (M_k (stageOf N m) m) (messageCountPNat m R)
  have h_c_err : 0 < (if C = ⊤ then 1 else C.toReal + 2) := by
    split_ifs <;> linarith [ENNReal.toReal_nonneg (a := C)]
  have hstep : ∀ (N : ℕ → ℕ), (∀ k, N k < N (k + 1)) → (∀ k, N₀ k ≤ N k) →
      ∀ m : ℕ, 1 ≤ m → N₀ (stageOf N m) ≤ m →
        ∃ (enc' : Encoder m (M_of N m)) (dec' : Decoder m (M_of N m)),
          Measurable enc' ∧ Measurable dec' ∧
          (∀ idx : Fin (M_of N m), msgAvgPowerENNReal m σ enc' idx ≤ ENNReal.ofReal (m * P)) ∧
          errorProb m (M_of N m) σ enc' dec' ≤
            (if C = ⊤ then 1 else C.toReal + 2) / ((stageOf N m : ℝ) + 1) ∧
          blockMSEENNReal m (M_of N m) σ enc' dec' ≤
            C + ENNReal.ofReal (2 / ((stageOf N m : ℝ) + 1)) := by
    intro N _ _ m hm1 hmN
    let j := stageOf N m
    let A : ℕ := M_k j m
    let B : ℕ := M_of N m
    have hB1 : 1 ≤ B := (M_of N m).2
    have hBA : B ≤ A := Nat.min_le_left _ _
    obtain ⟨henc_j, hdec_j⟩ := (hrel_k j).2.1 m hm1
    have hj_spec := hN₀_spec j m hmN
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hj1_le : 1 / (((j : ℝ) + 1) ^ 2) ≤ 1 / ((j : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
    have hpow_of_map : ∀ {enc' : Encoder m B},
        (∀ idx : Fin B, ∃ i : Fin A, ∀ s, enc' (idx, s) = enc_k j m (i, s)) →
        (∀ idx : Fin B, msgAvgPowerENNReal m σ enc' idx ≤ ENNReal.ofReal (m * P)) := by
      intro enc' hmap idx
      obtain ⟨i, hi_eq⟩ := hmap idx
      rw [msgAvgPowerENNReal_def]
      simp_rw [hi_eq]
      exact (hrel_k j).2.2.1 m hm1 i
    by_cases hC_top : C = ⊤
    · obtain ⟨S₀, hS₀_mem, hS₀_avg⟩ := exists_subset_avg_le hB1 hBA
        (fun i : Fin A ↦ condErr m A σ (enc_k j m) (dec_k j m) i)
      obtain ⟨enc', dec', henc', hdec', hmap, herr', _⟩ :=
        subcode_of_subset (m := m) (A := A) (B := B) σ henc_j hdec_j S₀
          (Finset.mem_powersetCard.mp hS₀_mem).2
      refine ⟨enc', dec', henc', hdec', hpow_of_map hmap, ?_, by simp [hC_top]⟩
      rw [ite_eq_left hC_top]
      exact (herr'.trans (hS₀_avg.trans_eq
        (errorProb_eq_avg_condErr m A σ henc_j hdec_j).symm)).trans
        (hj_spec.2.2.1.trans hj1_le)
    · have hmse_lt_top : blockMSEENNReal m A σ (enc_k j m) (dec_k j m) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hC_top, ENNReal.ofReal_ne_top⟩)
          hj_spec.2.2.2
      have hintA : Integrable (fun ω ↦
          ‖modifiedHostRV (enc_k j m) ω - decodedHostRV (enc_k j m) (dec_k j m) ω‖ ^ 2)
          (experimentMeasure m A σ) :=
        integrable_of_blockMSEENNReal_ne_top henc_j hdec_j hmse_lt_top
      let score : Fin A → ℝ := fun i ↦
        ((j : ℝ) + 1) * condErr m A σ (enc_k j m) (dec_k j m) i +
          condDist m A σ (enc_k j m) (dec_k j m) i
      obtain ⟨S₀, hS₀_mem, hS₀_avg⟩ := exists_subset_avg_le hB1 hBA score
      obtain ⟨enc', dec', henc', hdec', hmap, herr', hdist'⟩ :=
        subcode_of_subset (m := m) (A := A) (B := B) σ henc_j hdec_j S₀
          (Finset.mem_powersetCard.mp hS₀_mem).2
      obtain ⟨hintB, hmseB_eq⟩ := hdist' hintA
      have havg_score : (B : ℝ)⁻¹ * ∑ i ∈ S₀, score i ≤
          ((j : ℝ) + 1) * errorProb m A σ (enc_k j m) (dec_k j m) +
            blockMSE m A σ (enc_k j m) (dec_k j m) := by
        refine hS₀_avg.trans_eq ?_
        simp only [score, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
        rw [errorProb_eq_avg_condErr m A σ henc_j hdec_j, blockMSE_eq_avg_condDist m A σ hintA]
        ring
      have hpart_err :
          ((j : ℝ) + 1) * ((B : ℝ)⁻¹ * ∑ i ∈ S₀, condErr m A σ (enc_k j m) (dec_k j m) i) ≤
            (B : ℝ)⁻¹ * ∑ i ∈ S₀, score i := by
        rw [← mul_assoc, mul_comm ((j : ℝ) + 1), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg B))
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ le_add_of_nonneg_right
          (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (integral_nonneg fun _ ↦ sq_nonneg _))
      have hpart_dist : (B : ℝ)⁻¹ * ∑ i ∈ S₀, condDist m A σ (enc_k j m) (dec_k j m) i ≤
          (B : ℝ)⁻¹ * ∑ i ∈ S₀, score i := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg B))
        exact Finset.sum_le_sum fun i _ ↦
          le_add_of_nonneg_left (mul_nonneg hj_pos.le measureReal_nonneg)
      have hmse_j_le : blockMSE m A σ (enc_k j m) (dec_k j m) ≤
          C.toReal + 1 / ((j : ℝ) + 1) := by
        have h1 := hj_spec.2.2.2
        rw [blockMSEENNReal_eq_ofReal hm1 hintA, ← ENNReal.ofReal_toReal hC_top,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
          ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
        exact h1
      have h_one_le : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hmse_j_le1 : blockMSE m A σ (enc_k j m) (dec_k j m) ≤ C.toReal + 1 :=
        hmse_j_le.trans (by linarith [div_le_one_of_le₀ h_one_le hj_pos.le])
      refine ⟨enc', dec', henc', hdec', hpow_of_map hmap, ?_, ?_⟩
      · rw [ite_eq_right hC_top]
        have herr_b : errorProb m B σ enc' dec' ≤
            errorProb m A σ (enc_k j m) (dec_k j m) +
              blockMSE m A σ (enc_k j m) (dec_k j m) / ((j : ℝ) + 1) := by
          have hmul := herr'.trans ((le_div_iff₀' hj_pos).mpr (hpart_err.trans havg_score))
          refine hmul.trans_eq ?_; field_simp [hj_pos.ne']
        calc errorProb m B σ enc' dec'
            ≤ errorProb m A σ (enc_k j m) (dec_k j m) +
                blockMSE m A σ (enc_k j m) (dec_k j m) / ((j : ℝ) + 1) := herr_b
          _ ≤ 1 / ((j : ℝ) + 1) + (C.toReal + 1) / ((j : ℝ) + 1) :=
              add_le_add (hj_spec.2.2.1.trans hj1_le)
                (div_le_div_of_nonneg_right hmse_j_le1 hj_pos.le)
          _ = (C.toReal + 2) / ((j : ℝ) + 1) := by ring
      · rw [blockMSEENNReal_eq_ofReal hm1 hintB, ← ENNReal.ofReal_toReal hC_top,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [hmseB_eq]
        have hterm1 : ((j : ℝ) + 1) * errorProb m A σ (enc_k j m) (dec_k j m) ≤
            1 / ((j : ℝ) + 1) := by
          calc ((j : ℝ) + 1) * errorProb m A σ (enc_k j m) (dec_k j m)
              ≤ ((j : ℝ) + 1) * (1 / (((j : ℝ) + 1) ^ 2)) :=
                mul_le_mul_of_nonneg_left hj_spec.2.2.1 hj_pos.le
            _ = 1 / ((j : ℝ) + 1) := by field_simp [hj_pos.ne']
        have h2 : 1 / ((j : ℝ) + 1) + 1 / ((j : ℝ) + 1) = 2 / ((j : ℝ) + 1) := by ring
        linarith [hpart_dist.trans havg_score]
  have hrate : ∀ N : ℕ → ℕ, (∀ k, N k < N (k + 1)) → (∀ k, N₀ k ≤ N k) →
      R ≤ Filter.liminf (fun m : ℕ ↦ (m : ℝ)⁻¹ * Real.logb 2 (M_of N m)) atTop := by
    intro N hN_mono hN₀_le_N
    have hrate_le : ∀ m : ℕ, (m : ℝ)⁻¹ * Real.logb 2 (M_of N m) ≤ R + 1 := by
      intro m
      rcases eq_or_ne m 0 with rfl | hm0
      · simp only [Nat.cast_zero, inv_zero, zero_mul]; linarith
      · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        have hM_le : (M_of N m : ℝ) ≤ (messageCount m R : ℝ) := by
          exact_mod_cast Nat.min_le_right _ _
        have hceil : (messageCount m R : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * R + 1) := by
          have h1 := messageCount_le_rpow_add_one m R
          have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * R) :=
            Real.one_le_rpow one_le_two (mul_nonneg hm_pos.le hR.le)
          calc (messageCount m R : ℝ)
              ≤ (2 : ℝ) ^ ((m : ℝ) * R) + 1 := h1
            _ ≤ (2 : ℝ) ^ ((m : ℝ) * R) + (2 : ℝ) ^ ((m : ℝ) * R) := by linarith
            _ = (2 : ℝ) ^ ((m : ℝ) * R) * (2 : ℝ) ^ (1 : ℝ) := by ring
            _ = (2 : ℝ) ^ ((m : ℝ) * R + 1) := (Real.rpow_add zero_lt_two ((m : ℝ) * R) 1).symm
        have hlog : Real.logb 2 (M_of N m) ≤ (m : ℝ) * R + 1 := by
          have hle := Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr (M_of N m).2)
            (hM_le.trans hceil)
          rwa [Real.logb_rpow zero_lt_two one_lt_two.ne'] at hle
        calc (m : ℝ)⁻¹ * Real.logb 2 (M_of N m)
            ≤ (m : ℝ)⁻¹ * ((m : ℝ) * R + 1) := mul_le_mul_of_nonneg_left hlog (by positivity)
          _ = R + (m : ℝ)⁻¹ := by field_simp [hm_pos.ne']
          _ ≤ R + 1 := by linarith [inv_le_one_of_one_le₀ (Nat.one_le_cast (α := ℝ).mpr hm)]
    have hbdd_cob : IsCoboundedUnder (· ≥ ·) atTop
        (fun m : ℕ ↦ (m : ℝ)⁻¹ * Real.logb 2 (M_of N m)) := by
      refine ⟨R + 1, fun a ha ↦ ?_⟩
      rw [Filter.eventually_map] at ha
      obtain ⟨m, hm⟩ := ha.exists
      exact hm.trans (hrate_le m)
    have hbdd_lo : IsBoundedUnder (· ≥ ·) atTop
        (fun m : ℕ ↦ (m : ℝ)⁻¹ * Real.logb 2 (M_of N m)) :=
      ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun m : ℕ ↦
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
          (Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr (M_of N m).2)))⟩
    rw [le_liminf_iff' hbdd_cob hbdd_lo]
    intro y hy
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by linarith : 0 < (R - y) / 2)
    refine Filter.eventually_atTop.mpr ⟨N k, fun m hm ↦ ?_⟩
    obtain ⟨hk_le_j, hNj_le_m⟩ := stageOf_bounds hN_mono hm
    let j := stageOf N m
    have hj_spec := hN₀_spec j m ((hN₀_le_N j).trans hNj_le_m)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hj_spec.1
    have hj_le_k : 1 / ((j : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by linarith [(Nat.cast_le (α := ℝ)).mpr hk_le_j])
    have hRk_ge : R - 1 / ((j : ℝ) + 1) ≤ Rk j := le_max_right _ _
    have h2div : 2 / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by ring
    have hrate1 : R - 2 / ((k : ℝ) + 1) ≤ (m : ℝ)⁻¹ * Real.logb 2 (M_k j m) := by
      linarith [hj_spec.2.1]
    have hrate2 : R ≤ (m : ℝ)⁻¹ * Real.logb 2 (messageCountPNat m R) := by
      have hlog := Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos zero_lt_two _)
        (rpow_le_messageCount m R)
      rw [Real.logb_rpow zero_lt_two one_lt_two.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hm_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul] at hmul
    have hy_le : y ≤ R - 2 / ((k : ℝ) + 1) := by linarith
    dsimp only [M_of]
    rcases (min_cases (M_k j m) (messageCountPNat m R)).imp And.left And.left with hmin | hmin
    · rw [hmin]; exact hy_le.trans hrate1
    · rw [hmin]; exact hy_le.trans (by linarith [show (0 : ℝ) < 2 / ((k : ℝ) + 1) by positivity])
  obtain ⟨N, enc, dec, hrel, hmse⟩ :=
    exists_diag_from_N₀ M_of N₀ (if C = ⊤ then 1 else C.toReal + 2) 2 h_c_err zero_lt_two
      hstep hrate
  exact ⟨M_of N, enc, dec, hrel, hmse⟩

end SelectionAndDiagonalization

end Papers.arxiv_1003_0520
