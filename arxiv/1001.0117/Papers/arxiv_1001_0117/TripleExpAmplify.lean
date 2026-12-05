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

public import Papers.arxiv_1001_0117.TripleExpAmpHelpers
import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.Generator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder

/-!
# Worst-case to average-case amplification in `NEEE ∩ coNEEE` (Lemma `\label{lm:3_4}`, Section 4)

Formalizes **Lemma `\label{lm:3_4}`** (`tm.tex:159-164`): if `(NEEE ∩ coNEEE) \ EEE/log ≠ ∅`, then
there exists a language `L ∈ NTIME(2 ^ 2 ^ 2 ^ n) ∩ coNTIME(2 ^ 2 ^ 2 ^ n)` such that every
`EEE/log` algorithm agrees with `L` on at most a `1 / 2 + 1 / n` fraction of inputs for infinitely
many input lengths `n`.

## Quantifier note

The theorem is proved in the exact quantifier form used in the proof of Lemma `\label{lm:3_4}`
(`tm.tex:182-184`) and its application in Lemma `\label{lm:3_5}` (`tm.tex:209-215`): for every
`EEE/log` algorithm `(adv, g)`, there exist infinitely many `n` where agreement is at most
`1 / 2 + 1 / n`.

## Main results

* `lemma_3_4`: Lemma `\label{lm:3_4}` (`tm.tex:159-164`).
-/

public section

namespace Papers.arxiv_1001_0117

open Cslib Cslib.Complexity Finset Filter
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private lemma length_filter_range_getD {α : Type*} (l : List α) (d : α) (P : α → Bool) :
    ((List.range l.length).filter fun i => P (l.getD i d)).length = (l.filter P).length := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton xs a ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
      List.filter_append, List.length_append, List.length_append]
    have hpre : (List.range xs.length).filter (fun i => P ((xs ++ [a]).getD i d)) =
        (List.range xs.length).filter (fun i => P (xs.getD i d)) := by
      refine List.filter_congr fun i hi => ?_
      have hlt : i < xs.length := List.mem_range.1 hi
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    have hlast : (xs ++ [a]).getD xs.length d = a := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
      simp
    rw [hpre, ih, List.filter_cons, List.filter_nil, List.filter_cons, List.filter_nil, hlast]
    cases P a <;> simp

private lemma length_unframe_le (s : List Bool) :
    (Turing.MultiTapeTM.unframe s).length ≤ s.length := by
  match s with
  | [] => simp [Turing.MultiTapeTM.unframe]
  | [true] => simp [Turing.MultiTapeTM.unframe]
  | false :: w => simp [Turing.MultiTapeTM.unframe]
  | true :: b :: w =>
    have ih := length_unframe_le w
    simp only [Turing.MultiTapeTM.unframe, List.length_cons]
    omega

private lemma computableInPolyTime_to_inO {α β : Type*} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (h : ComputableInPolyTime f encIn encOut) :
    ∃ c d : ℕ, ComputableInO f encIn encOut
      (fun a => c * ((encIn a).length + 1) ^ d) (fun a => c * ((encIn a).length + 1) ^ d) := by
  obtain ⟨t, s, ht, hs, hts⟩ := h
  obtain ⟨ct, dt, hct⟩ := polynomiallyBounded_iff_le.1 ht
  obtain ⟨cs, ds, hcs⟩ := polynomiallyBounded_iff_le.1 hs
  let c := max ct cs
  let d := max dt ds
  have hle_t (a : α) : t (encIn a).length ≤ c * ((encIn a).length + 1) ^ d :=
    (hct _).trans (Nat.mul_le_mul (le_max_left _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
  have hle_s (a : α) : s (encIn a).length ≤ c * ((encIn a).length + 1) ^ d :=
    (hcs _).trans (Nat.mul_le_mul (le_max_right _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
  have hts' : ComputableInTimeAndSpace f encIn encOut
      (fun a => 1 * (c * ((encIn a).length + 1) ^ d + 1))
      (fun a => 1 * (c * ((encIn a).length + 1) ^ d + 1)) :=
    hts.mono (fun a => by have := hle_t a; omega) (fun a => by have := hle_s a; omega)
  obtain ⟨_, _, _, _, htm⟩ := hts
  refine ⟨c, d, 1, hts', fun a => ?_⟩
  have h1 : (encOut (f a)).length ≤ t (encIn a).length := (htm a).length_output_le
  have h2 := hle_t a
  dsimp only
  omega

private lemma sum_boolSign_mul_eq_ag {n : ℕ} (f₁ f₂ : BitString n → Bool) :
    ∑ z : BitString n, boolSign (f₁ z) * boolSign (f₂ z) =
      2 * (#(univ.filter fun z : BitString n => f₁ z = f₂ z) : ℝ) - (2 : ℝ) ^ n := by
  let S := univ.filter fun z : BitString n => f₁ z = f₂ z
  let T := univ.filter fun z : BitString n => f₁ z ≠ f₂ z
  have hpart : S.card + T.card = 2 ^ n := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (BitString n)))
      (p := fun z => f₁ z = f₂ z)
    simpa [S, T, BitString.card] using h
  have hsum : ∑ z : BitString n, boolSign (f₁ z) * boolSign (f₂ z) =
      ∑ z : BitString n, (if f₁ z = f₂ z then (1 : ℝ) else -1) :=
    Finset.sum_congr rfl fun z _ => boolSign_mul (f₁ z) (f₂ z)
  rw [hsum, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hpart_r : (S.card : ℝ) + (T.card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hpart
  dsimp only [S, T] at hpart_r ⊢
  linarith

private lemma goodList_card_le {m n q w : ℕ} (hn_pos : 0 < n) (hq : q.Prime)
    (hw : w = Nat.log 2 q + 1) (h3w : 3 * w ≤ n)
    (h2ρ : 2 * ((2 : ℝ) ^ m * ((1 : ℝ) / (q : ℝ) + 1 / (2 : ℝ) ^ (2 * w))) ≤
      (2 / (n : ℝ)) ^ 2)
    (gVal : BitString n → Bool) :
    #(univ.filter fun T : BitString (2 ^ m) =>
      2 ^ n * (n + 2) ≤
        2 * n * #(univ.filter fun z : BitString n =>
          rsHadamardBit q w (List.ofFn T) (List.ofFn z) = gVal z)) ≤ n ^ 2 := by
  classical
  set S : Finset (BitString (2 ^ m)) := univ.filter fun T =>
    2 ^ n * (n + 2) ≤
      2 * n * #(univ.filter fun z : BitString n =>
        rsHadamardBit q w (List.ofFn T) (List.ofFn z) = gVal z)
  have hη : (0 : ℝ) < 2 / (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
    positivity
  set ρ : ℝ := (2 : ℝ) ^ m * ((1 : ℝ) / (q : ℝ) + 1 / (2 : ℝ) ^ (2 * w))
  have hρ : 0 ≤ ρ := by positivity
  have hjohnson := johnson_list_card_le S gVal
    (fun T z => rsHadamardBit q w (List.ofFn T) (List.ofFn z)) hη hρ h2ρ
    (fun T hT => by
      have hcond : 2 ^ n * (n + 2) ≤
          2 * n * #(univ.filter fun z : BitString n =>
            rsHadamardBit q w (List.ofFn T) (List.ofFn z) = gVal z) :=
        (mem_filter.1 hT).2
      have hsum_eq : ∑ z : BitString n,
          boolSign (gVal z) * boolSign (rsHadamardBit q w (List.ofFn T) (List.ofFn z)) =
          2 * (#(univ.filter fun z : BitString n =>
            rsHadamardBit q w (List.ofFn T) (List.ofFn z) = gVal z) : ℝ) - (2 : ℝ) ^ n := by
        rw [sum_boolSign_mul_eq_ag]
        have hflt : (univ.filter fun z : BitString n =>
            gVal z = rsHadamardBit q w (List.ofFn T) (List.ofFn z)) =
            (univ.filter fun z : BitString n =>
              rsHadamardBit q w (List.ofFn T) (List.ofFn z) = gVal z) := by
          ext z; simp [eq_comm]
        rw [hflt]
      rw [hsum_eq, BitString.card, Nat.cast_pow, Nat.cast_ofNat]
      have hcond_r : (2 : ℝ) ^ n * ((n : ℝ) + 2) ≤ 2 * (n : ℝ) *
          (#(univ.filter fun z : BitString n =>
            rsHadamardBit q w (List.ofFn T) (List.ofFn z) = gVal z) : ℝ) := by
        exact_mod_cast hcond
      have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
      rw [div_le_div_iff₀ hn_r (by positivity)]
      linarith)
    (fun T₁ _ T₂ _ hne => by
      have hlist_ne : List.ofFn T₁ ≠ List.ofFn T₂ := fun h => hne (List.ofFn_injective h)
      have hinner := rsHadamard_inner_le (m := m) hq hw h3w
        List.length_ofFn List.length_ofFn hlist_ne
      rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat]
      exact hinner)
  have hcard_r : (#S : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
    have h2 : 2 / (2 / (n : ℝ)) ^ 2 = (n : ℝ) ^ 2 / 2 := by field_simp
    linarith
  exact_mod_cast hcard_r

private noncomputable def ampHardLang (H : Set (List Bool)) (c m₀ : ℕ) : Set (List Bool) :=
  {z | ampValidLen c m₀ z = true ∧
    let m := z.length / (c + 20) - 1
    let q := leastPrimeGe (16 * (2 ^ m) ^ 4)
    rsHadamardBit q (Nat.log 2 q + 1)
      ((List.range (2 ^ m)).map fun j =>
        @decide (bitsOfLexVal m j ∈ H) (Classical.propDecidable _)) z = true}

private lemma ampHardLang_hard_against_eeelog {H : Set (List Bool)} {c m₀ : ℕ}
    (hH_not : H ∉ EEELog) (adv : ℕ → List Bool) (g : List Bool × List Bool → Bool)
    (hadv : IsLogAdvice adv) (hg : IsEEEComputablePair g) :
    ∃ᶠ n : ℕ in atTop,
      (#(@Finset.filter (BitString n) (fun z =>
        g (adv n, List.ofFn z) = true ↔ List.ofFn z ∈ ampHardLang H c m₀)
        (fun _ => Classical.propDecidable _) univ) : ℝ) / (2 : ℝ) ^ n ≤
        1 / 2 + 1 / (n : ℝ) := by
  classical
  let C_step : ℕ := c + 20
  let truthH (m : ℕ) : List Bool := (List.range (2 ^ m)).map fun j => decide (bitsOfLexVal m j ∈ H)
  have htruthH_len (m : ℕ) : (truthH m).length = 2 ^ m := by simp [truthH]
  let L : Set (List Bool) := ampHardLang H c m₀
  suffices h : ∃ᶠ n : ℕ in atTop,
      (#(univ.filter fun z : BitString n =>
        g (adv n, List.ofFn z) = true ↔ List.ofFn z ∈ L) : ℝ) / (2 : ℝ) ^ n ≤
        1 / 2 + 1 / (n : ℝ) by
    refine h.mono fun n hn => ?_
    have hfe : (@Finset.filter (BitString n) (fun z =>
        g (adv n, List.ofFn z) = true ↔ List.ofFn z ∈ ampHardLang H c m₀)
        (fun _ => Classical.propDecidable _) univ) =
        (univ.filter fun z : BitString n =>
          g (adv n, List.ofFn z) = true ↔ List.ofFn z ∈ L) := by
      ext z; simp [L]
    rwa [hfe]
  by_contra hnot_io
  rw [Filter.not_frequently] at hnot_io
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hnot_io
  obtain ⟨c_a, hc_a⟩ := hadv
  obtain ⟨c_g, hg_dt⟩ := hg
  have hg_dt' : {p : List Bool × List Bool | g p = true} ∈
      DTIME (encPair encBits encBits) (fun N => 2 ^ (2 ^ (2 ^ ((c_g + 1) * N)))) :=
    DTIME_mono (fun N => tower3_mono (Nat.mul_le_mul_right N (Nat.le_succ c_g))) hg_dt
  let gRaw : List Bool → Bool := fun s => g ((Decoder.pair Decoder.bits Decoder.bits).decode s)
  have hgRaw_eq : ∀ p : List Bool × List Bool, gRaw (encPair encBits encBits p) = g p := by
    intro p; dsimp only [gRaw]; rw [(Decoder.pair Decoder.bits Decoder.bits).decode_enc]
  let c_g' : ℕ := 5 * (c_g + 1) + 4
  have hgRaw_dt : {s : List Bool | gRaw s = true} ∈
      DTIME encBits (fun N => 2 ^ (2 ^ (2 ^ ((c_g' + 1) * N)))) := by
    have hDpoly := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
    obtain ⟨cd, dd, hDO⟩ := computableInPolyTime_to_inO hDpoly
    have hpre : ((Decoder.pair Decoder.bits Decoder.bits).decode) ⁻¹'
        {p : List Bool × List Bool | g p = true} ∈
        DTIME encBits (fun N => cd * (N + 1) ^ dd + 2 ^ (2 ^ (2 ^ ((c_g + 1) * (3 * N + 2))))) := by
      refine preimage_mem_DTIME hg_dt' hDO (C := 1) fun s => ?_
      have hlen_dec : (encPair encBits encBits
          ((Decoder.pair Decoder.bits Decoder.bits).decode s)).length ≤ 3 * s.length + 2 := by
        have h1 := length_unframe_le s
        have h2 := length_dropFrame_le s
        change (encPair encBits encBits (Turing.MultiTapeTM.unframe s, dropFrame s)).length ≤
          3 * s.length + 2
        simp only [length_encPair, encBits_apply]
        omega
      have h2 : 2 ^ (2 ^ (2 ^ ((c_g + 1) * (encPair encBits encBits
          ((Decoder.pair Decoder.bits Decoder.bits).decode s)).length))) ≤
          2 ^ (2 ^ (2 ^ ((c_g + 1) * (3 * s.length + 2)))) :=
        tower3_mono (Nat.mul_le_mul_left _ hlen_dec)
      simp only [encBits_apply, one_mul]
      omega
    have hev : ∀ᶠ N : ℕ in atTop,
        cd * (N + 1) ^ dd + 2 ^ (2 ^ (2 ^ ((c_g + 1) * (3 * N + 2)))) ≤
          2 ^ (2 ^ (2 ^ ((c_g' + 1) * N))) := by
      set B_d := Nat.log 2 (cd + 2) + 1 + dd
      refine eventually_atTop.2 ⟨B_d + 4, fun N hN => ?_⟩
      have hM : 2 ≤ (c_g' + 1) * N := by dsimp [c_g']; nlinarith
      have h1 : cd * (N + 1) ^ dd ≤ 2 ^ (2 ^ (2 ^ ((c_g' + 1) * N - 2))) := by
        have hp := poly_le_two_pow_lin cd dd N
        have hlog : Nat.log 2 (cd + 1) ≤ Nat.log 2 (cd + 2) := Nat.log_mono_right (by omega)
        have hle1 : Nat.log 2 (cd + 1) + 1 + dd ≤ B_d := by dsimp [B_d]; omega
        have hle2 : B_d * (N + 1) ≤ N * (N + 1) := Nat.mul_le_mul_right _ (by omega)
        have hN_pow : N + 1 ≤ 2 ^ N := by
          have : N < 2 ^ N := Nat.lt_two_pow_self
          omega
        have hle3 : (Nat.log 2 (cd + 1) + 1 + dd) * (N + 1) ≤ 2 ^ (2 * N) := by
          calc (Nat.log 2 (cd + 1) + 1 + dd) * (N + 1)
              ≤ N * (N + 1) := (Nat.mul_le_mul_right _ hle1).trans hle2
            _ ≤ (N + 1) * (N + 1) := Nat.mul_le_mul_right _ (Nat.le_succ N)
            _ ≤ 2 ^ N * 2 ^ N := Nat.mul_le_mul hN_pow hN_pow
            _ = 2 ^ (2 * N) := by rw [← pow_add, two_mul]
        have hle4 : 2 * N ≤ 2 ^ ((c_g' + 1) * N - 2) := by
          have hsub : 2 * N + 2 ≤ (c_g' + 1) * N := by dsimp [c_g']; nlinarith
          exact (by omega : 2 * N ≤ (c_g' + 1) * N - 2).trans Nat.lt_two_pow_self.le
        exact hp.trans (Nat.pow_le_pow_right (by norm_num)
          (hle3.trans (Nat.pow_le_pow_right (by norm_num) hle4)))
      have h2 : 2 ^ (2 ^ (2 ^ ((c_g + 1) * (3 * N + 2)))) ≤
          2 ^ (2 ^ (2 ^ ((c_g' + 1) * N - 2))) := by
        have hsub : (c_g + 1) * (3 * N + 2) + 2 ≤ (c_g' + 1) * N := by dsimp [c_g']; nlinarith
        exact tower3_mono (by omega)
      have hsum4 := four_mul_tower3_le hM
      omega
    exact DTIME_mono_of_eventually_le hev hpre
  have hgRaw'O := computableInO_indicator_of_mem_DTIME hgRaw_dt
  have hgRawO : ComputableInO gRaw encBits encBool
      (fun y => 2 ^ (2 ^ (2 ^ ((c_g' + 1) * y.length))))
      (fun y => 2 ^ (2 ^ (2 ^ ((c_g' + 1) * y.length)))) := by
    refine hgRaw'O.of_enc_eq fun y => congrArg encBool ?_
    have hiff := (indicator_eq_iff (A := {s : List Bool | gRaw s = true})).1 rfl y
    simp only [Set.mem_ofPred_eq] at hiff
    cases hg1 : gRaw y <;> cases hg2 : indicator {s : List Bool | gRaw s = true} y <;> simp_all
  let nOf (m : ℕ) : ℕ := C_step * (m + 1)
  let m₁ : ℕ := max m₀ (max N₁ (max (10 * C_step + 10) (max (c_a + 10) 16)))
  let goodList (m : ℕ) : List (List Bool) :=
    let n := nOf m
    let zs := BitString.enumList n
    let gVals := zs.map fun z => g (adv n, z)
    let q := leastPrimeGe (16 * (2 ^ m) ^ 4)
    let w := Nat.log 2 q + 1
    (BitString.enumList (2 ^ m)).filter fun T =>
      let ag := ((List.range zs.length).filter fun i =>
        decide (rsHadamardBit q w T (zs.getD i []) = gVals.getD i false)).length
      decide (zs.length * (n + 2) ≤ 2 * n * ag)
  have hgood_ag (m : ℕ) (T : List Bool) :
      let n := nOf m
      let zs := BitString.enumList n
      let gVals := zs.map fun z => g (adv n, z)
      let q := leastPrimeGe (16 * (2 ^ m) ^ 4)
      let w := Nat.log 2 q + 1
      ((List.range zs.length).filter fun i =>
        decide (rsHadamardBit q w T (zs.getD i []) = gVals.getD i false)).length =
        #(univ.filter fun z : BitString n =>
          rsHadamardBit q w T (List.ofFn z) = g (adv n, List.ofFn z)) := by
    intro n zs gVals q w
    have hcongr : ((List.range zs.length).filter fun i =>
        decide (rsHadamardBit q w T (zs.getD i []) = gVals.getD i false)) =
        ((List.range zs.length).filter fun i =>
        decide (rsHadamardBit q w T (zs.getD i []) = g (adv n, zs.getD i []))) := by
      refine List.filter_congr fun i hi => ?_
      have hlt : i < zs.length := List.mem_range.1 hi
      have hgi : gVals.getD i false = g (adv n, zs.getD i []) := by
        dsimp only [gVals]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some, Option.getD_some]
      rw [hgi]
    rw [hcongr,
      length_filter_range_getD zs [] (fun z => decide (rsHadamardBit q w T z = g (adv n, z))),
      ← List.countP_eq_length_filter]
    simpa [zs] using BitString.countP_enumList n
      (fun z => decide (rsHadamardBit q w T z = g (adv n, z)))
  have hgood_spec (m : ℕ) (hm : m₁ ≤ m) :
      truthH m ∈ goodList m ∧ (goodList m).length ≤ (nOf m) ^ 2 := by
    set n := nOf m
    set q := leastPrimeGe (16 * (2 ^ m) ^ 4)
    set w := Nat.log 2 q + 1
    have hq_spec := leastPrimeGe_spec (16 * (2 ^ m) ^ 4)
    have hq_prime : q.Prime := hq_spec.1
    have hq_ge : 16 * (2 ^ m) ^ 4 ≤ q := hq_spec.2.1
    have hq_le : q ≤ 32 * (2 ^ m) ^ 4 := by
      have h2m4 : 1 ≤ (2 ^ m) ^ 4 := Nat.one_le_pow 4 (2 ^ m) (Nat.two_pow_pos m)
      have hmax : max (16 * (2 ^ m) ^ 4) 2 = 16 * (2 ^ m) ^ 4 := max_eq_left (by omega)
      have := hq_spec.2.2
      rw [hmax] at this
      omega
    have h3w : 3 * w ≤ n := by
      have hpow : 32 * (2 ^ m) ^ 4 = 2 ^ (4 * m + 5) := by
        rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul, ← pow_add]; ring_nf
      have hlogq : Nat.log 2 q ≤ 4 * m + 5 := by
        calc Nat.log 2 q ≤ Nat.log 2 (2 ^ (4 * m + 5)) := Nat.log_mono_right (by omega)
          _ = 4 * m + 5 := Nat.log_pow one_lt_two _
      dsimp only [w, n, nOf, C_step]; nlinarith
    have hvalid (z : BitString n) : ampValidLen c m₀ (List.ofFn z) = true ∧
        (List.ofFn z).length / C_step - 1 = m := by
      have hlen : (List.ofFn z).length = (c + 20) * (m + 1) := by
        rw [List.length_ofFn]
      have hdiv : (List.ofFn z).length / (c + 20) = m + 1 := by
        rw [hlen, Nat.mul_div_right _ (by omega)]
      have hmod : (List.ofFn z).length % (c + 20) = 0 := by
        rw [hlen]; exact Nat.mul_mod_right _ _
      have hm0 : m₀ ≤ m := le_trans (le_max_left _ _) hm
      refine ⟨?_, ?_⟩
      · rw [ampValidLen_eq_true_iff]
        refine ⟨by rw [hlen]; exact Nat.mul_ne_zero (by omega) (by omega),
          hmod, by rw [hdiv]; omega⟩
      · change (List.ofFn z).length / (c + 20) - 1 = m
        rw [hdiv]; omega
    have hn_pos_nat : 0 < n := by dsimp [n, nOf, C_step]; positivity
    have hmem_truth : truthH m ∈ goodList m := by
      rw [List.mem_filter]
      refine ⟨BitString.mem_enumList.2 (htruthH_len m), ?_⟩
      rw [hgood_ag m (truthH m), BitString.length_enumList, decide_eq_true_eq]
      have hn_ge : N₁ ≤ n := by
        have hmN : N₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
        have : m + 1 ≤ C_step * (m + 1) := Nat.le_mul_of_pos_left _ (by dsimp [C_step]; omega)
        dsimp [n, nOf]; omega
      have hgt := hN₁ n hn_ge
      push Not at hgt
      have hfilt_eq : (univ.filter fun z : BitString n =>
          rsHadamardBit q w (truthH m) (List.ofFn z) = g (adv n, List.ofFn z)) =
          (univ.filter fun z : BitString n =>
            g (adv n, List.ofFn z) = true ↔ List.ofFn z ∈ L) := by
        ext z
        simp only [mem_filter, mem_univ, true_and]
        have hv := hvalid z
        have hdiv : (List.ofFn z).length / (c + 20) - 1 = m := hv.2
        have hLiff : List.ofFn z ∈ L ↔ rsHadamardBit q w (truthH m) (List.ofFn z) = true := by
          simp only [L, ampHardLang, Set.mem_ofPred_eq, hv.1, hdiv, true_and, q, w, truthH]
        rw [hLiff]
        cases rsHadamardBit q w (truthH m) (List.ofFn z) <;> cases g (adv n, List.ofFn z) <;> simp
      rw [hfilt_eq]
      set ag := #(univ.filter fun z : BitString n =>
        g (adv n, List.ofFn z) = true ↔ List.ofFn z ∈ L)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos_nat
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hgt' : (1 / 2 + 1 / (n : ℝ)) * (2 : ℝ) ^ n < (ag : ℝ) :=
        (lt_div_iff₀ h2n_pos).1 (by simpa [ag] using hgt)
      have hreal : (2 : ℝ) ^ n * ((n : ℝ) + 2) < 2 * (n : ℝ) * (ag : ℝ) := by
        have hmul := mul_lt_mul_of_pos_left hgt' (by positivity : (0 : ℝ) < 2 * (n : ℝ))
        have hrew : 2 * (n : ℝ) * ((1 / 2 + 1 / (n : ℝ)) * (2 : ℝ) ^ n) =
            (2 : ℝ) ^ n * ((n : ℝ) + 2) := by field_simp
        linarith
      exact_mod_cast hreal.le
    refine ⟨hmem_truth, ?_⟩
    rw [← List.countP_eq_length_filter, BitString.countP_enumList]
    have h2ρ : 2 * ((2 : ℝ) ^ m * ((1 : ℝ) / (q : ℝ) + 1 / (2 : ℝ) ^ (2 * w))) ≤
        (2 / (n : ℝ)) ^ 2 := by
      have hm16 : 16 ≤ m :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))) hm
      have hmC : 10 * C_step + 10 ≤ m :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm
      have hmsq : m ^ 2 ≤ 2 ^ m := by
        have hsub : ∀ k ≥ 4, k ^ 2 ≤ 2 ^ k := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => norm_num
          | succ k hk ih =>
            have hpow2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
            have : 2 * k + 1 ≤ k ^ 2 := by nlinarith
            nlinarith
        exact hsub m (by omega)
      have hn_le : n ≤ 2 * 2 ^ m := by
        have h1 : n ≤ m * (m + 1) := by dsimp [n, nOf]; nlinarith
        have h2 : m * (m + 1) ≤ 2 * m ^ 2 := by nlinarith
        omega
      have hnsq_le : n ^ 2 ≤ 16 * 2 ^ (3 * m) := by
        have h1 : n ^ 2 ≤ 4 * (2 ^ m) ^ 2 := by nlinarith
        have h2 : (2 ^ m) ^ 2 = 2 ^ (2 * m) := by rw [← pow_mul, mul_comm]
        have h3 : 2 ^ (2 * m) ≤ 2 ^ (3 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hq_lt_2w : q < 2 ^ w := Nat.lt_pow_succ_log_self one_lt_two q
      have hq_le_22w : q ≤ 2 ^ (2 * w) := by
        have h1 : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hq_pos_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq_prime.pos
      have h2m4_pos : (0 : ℝ) < 16 * ((2 : ℝ) ^ m) ^ 4 := by positivity
      have hq_ge_r : 16 * ((2 : ℝ) ^ m) ^ 4 ≤ (q : ℝ) := by exact_mod_cast hq_ge
      have h1_22w : (1 : ℝ) / (2 : ℝ) ^ (2 * w) ≤ 1 / (q : ℝ) :=
        one_div_le_one_div_of_le hq_pos_r (by exact_mod_cast hq_le_22w)
      have h1_q : (1 : ℝ) / (q : ℝ) ≤ 1 / (16 * ((2 : ℝ) ^ m) ^ 4) :=
        one_div_le_one_div_of_le h2m4_pos hq_ge_r
      have h2ρ_le :
          2 * ((2 : ℝ) ^ m * ((1 : ℝ) / (q : ℝ) + 1 / (2 : ℝ) ^ (2 * w))) ≤
            1 / (4 * (2 : ℝ) ^ (3 * m)) := by
        have hsum : (1 : ℝ) / (q : ℝ) + 1 / (2 : ℝ) ^ (2 * w) ≤ 2 / (16 * ((2 : ℝ) ^ m) ^ 4) := by
          rw [show (2 : ℝ) / (16 * ((2 : ℝ) ^ m) ^ 4) =
            1 / (16 * ((2 : ℝ) ^ m) ^ 4) + 1 / (16 * ((2 : ℝ) ^ m) ^ 4) by ring]
          linarith
        have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ m)
        have hrew : 2 * (2 : ℝ) ^ m * (2 / (16 * ((2 : ℝ) ^ m) ^ 4)) =
            1 / (4 * (2 : ℝ) ^ (3 * m)) := by
          rw [show (2 : ℝ) ^ (3 * m) = ((2 : ℝ) ^ m) ^ 3 by rw [← pow_mul, mul_comm]]
          field_simp; ring
        linarith
      have hnsq_r : ((n : ℝ) ^ 2) ≤ 16 * (2 : ℝ) ^ (3 * m) := by exact_mod_cast hnsq_le
      have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos_nat
      have hrhs : 1 / (4 * (2 : ℝ) ^ (3 * m)) ≤ (2 / (n : ℝ)) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      exact h2ρ_le.trans hrhs
    have hfilt_eq :
        (univ.filter fun T : BitString (2 ^ m) =>
          (let zs := BitString.enumList n
           let gVals := zs.map fun z => g (adv n, z)
           let ag := ((List.range zs.length).filter fun i =>
             decide (rsHadamardBit q w (List.ofFn T) (zs.getD i []) = gVals.getD i false)).length
           decide (zs.length * (n + 2) ≤ 2 * n * ag)) = true) =
        (univ.filter fun T : BitString (2 ^ m) =>
          2 ^ n * (n + 2) ≤
            2 * n * #(univ.filter fun z : BitString n =>
              rsHadamardBit q w (List.ofFn T) (List.ofFn z) = g (adv n, List.ofFn z))) := by
      ext T
      simp only [mem_filter, mem_univ, true_and]
      have hag := hgood_ag m (List.ofFn T)
      dsimp only at hag ⊢
      rw [hag, BitString.length_enumList, decide_eq_true_eq]
    rw [hfilt_eq]
    exact goodList_card_le hn_pos_nat hq_prime rfl h3w h2ρ (fun z => g (adv n, List.ofFn z))
  let idxOf (m : ℕ) : ℕ :=
    if hm : m₁ ≤ m then (List.mem_iff_getElem.1 (hgood_spec m hm).1).choose else 0
  have hidx_spec (m : ℕ) (hm : m₁ ≤ m) :
      idxOf m < (goodList m).length ∧ (goodList m).getD (idxOf m) [] = truthH m := by
    have hchoose := (List.mem_iff_getElem.1 (hgood_spec m hm).1).choose_spec
    have heq : idxOf m = (List.mem_iff_getElem.1 (hgood_spec m hm).1).choose := by
      dsimp only [idxOf]; rw [dite_eq_left hm]
    rw [heq]
    refine ⟨hchoose.1, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hchoose.1, Option.getD_some]
    exact hchoose.2
  let advH (m : ℕ) : List Bool :=
    if m₁ ≤ m then encPair encBool (encPair encBits encNat) (true, (adv (nOf m), idxOf m))
    else encPair encBool (encPair encBits encNat) (false, (truthH m, 0))
  have hadvH_log : IsLogAdvice advH := by
    let C_adv : ℕ :=
      2 * (2 ^ m₁) + 2 * c_a * (Nat.log 2 C_step + 6) + 2 * (Nat.log 2 C_step + 6) + 20
    refine ⟨C_adv, fun m => ?_⟩
    by_cases hm : m₁ ≤ m
    · dsimp only [advH]; rw [ite_eq_left hm]
      simp only [length_encPair, encBool_apply, List.length_singleton, encBits_apply]
      have hlog_n : Nat.log 2 (nOf m) ≤ Nat.log 2 C_step + Nat.log 2 (m + 2) + 3 := by
        have h1 : nOf m ≤ 2 ^ (Nat.log 2 C_step + 1) * 2 ^ (Nat.log 2 (m + 2) + 1) := by
          have hC : C_step ≤ 2 ^ (Nat.log 2 C_step + 1) :=
            (Nat.lt_pow_succ_log_self one_lt_two C_step).le
          have hm1 : m + 1 ≤ 2 ^ (Nat.log 2 (m + 2) + 1) :=
            (by omega : m + 1 ≤ m + 2).trans (Nat.lt_pow_succ_log_self one_lt_two (m + 2)).le
          exact Nat.mul_le_mul hC hm1
        rw [← pow_add] at h1
        calc Nat.log 2 (nOf m) ≤ Nat.log 2 (2 ^ (Nat.log 2 C_step + 1 + (Nat.log 2 (m + 2) + 1))) :=
              Nat.log_mono_right h1
          _ = Nat.log 2 C_step + 1 + (Nat.log 2 (m + 2) + 1) := Nat.log_pow one_lt_two _
          _ ≤ Nat.log 2 C_step + Nat.log 2 (m + 2) + 3 := by omega
      have hn_ge2 : 2 ≤ nOf m := by dsimp [nOf, C_step]; nlinarith
      have hlog_n2 : Nat.log 2 (nOf m + 2) ≤ Nat.log 2 C_step + Nat.log 2 (m + 2) + 4 := by
        have h1 : nOf m + 2 ≤ 2 * nOf m := by omega
        have h2 : Nat.log 2 (nOf m + 2) ≤ Nat.log 2 (2 * nOf m) := Nat.log_mono_right h1
        have h3 : Nat.log 2 (2 * nOf m) = Nat.log 2 (nOf m) + 1 := by
          rw [mul_comm]; exact Nat.log_mul_base one_lt_two (by omega)
        omega
      have ha_len : (adv (nOf m)).length ≤ c_a * (Nat.log 2 C_step + Nat.log 2 (m + 2) + 5) :=
        (hc_a (nOf m)).trans (by nlinarith)
      have hidx_len :
          (encNat (idxOf m)).length ≤ 2 * (Nat.log 2 C_step + Nat.log 2 (m + 2) + 4) := by
        rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
        have hlt : idxOf m < (nOf m) ^ 2 := (hidx_spec m hm).1.trans_le (hgood_spec m hm).2
        have hn_lt : nOf m < 2 ^ (Nat.log 2 (nOf m) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
        have hsq : (nOf m) ^ 2 < 2 ^ (2 * (Nat.log 2 (nOf m) + 1)) := by
          calc (nOf m) ^ 2 < (2 ^ (Nat.log 2 (nOf m) + 1)) ^ 2 :=
                Nat.pow_lt_pow_left hn_lt (by omega)
            _ = 2 ^ (2 * (Nat.log 2 (nOf m) + 1)) := by rw [← pow_mul, mul_comm]
        exact hlt.trans (hsq.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have hlog_pos : 1 ≤ Nat.log 2 (m + 2) :=
        (Nat.le_log_iff_pow_le one_lt_two (by omega)).2 (by omega)
      have hle_sum : 2 * (adv (nOf m)).length + (encNat (idxOf m)).length + 5 ≤
          C_adv * Nat.log 2 (m + 2) + C_adv := by
        have hA : 2 * (adv (nOf m)).length ≤
            2 * c_a * (Nat.log 2 C_step + 6) + 2 * c_a * Nat.log 2 (m + 2) := by nlinarith
        have hB : (encNat (idxOf m)).length ≤
            2 * (Nat.log 2 C_step + 6) + 2 * Nat.log 2 (m + 2) := by omega
        have hC1 : 2 * c_a + 2 ≤ C_adv := by
          have hmul : 2 * c_a ≤ 2 * c_a * (Nat.log 2 C_step + 6) :=
            Nat.le_mul_of_pos_right _ (by omega)
          dsimp [C_adv]; omega
        have hC2 : 2 * c_a * (Nat.log 2 C_step + 6) + 2 * (Nat.log 2 C_step + 6) + 5 ≤ C_adv := by
          dsimp [C_adv]; omega
        have hC3 : (2 * c_a + 2) * Nat.log 2 (m + 2) ≤ C_adv * Nat.log 2 (m + 2) :=
          Nat.mul_le_mul_right _ hC1
        linarith
      omega
    · dsimp only [advH]; rw [ite_eq_right hm]
      have h0len : (encNat 0).length = 0 := by decide
      simp only [length_encPair, encBool_apply, List.length_singleton, encBits_apply, htruthH_len,
        h0len]
      have h2m : 2 ^ m ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hC_ge : 2 * 2 ^ m + 4 ≤ C_adv := by dsimp [C_adv]; omega
      have hle_mul : C_adv ≤ C_adv * Nat.log 2 (m + 2) + C_adv := Nat.le_add_left _ _
      omega
  let c_P : ℕ := (c_g' + 1) * (2 * c_a + 2) * (C_step + 2) + 4
  let gH : List Bool × List Bool → Bool := fun p =>
    ampDecodePad C_step c_g' gRaw
      (p, 2 ^ (2 ^ (2 ^ (c_P * ((encPair encBits encBits p).length + 1)))))
  obtain ⟨kH, hgHO⟩ := exists_computableInO_eee_pad
    (computableInPolyTime_ampDecodePad C_step c_g' hgRawO) c_P
  have hgH_eee : IsEEEComputablePair gH := by
    refine ⟨2 * kH + 1, ?_⟩
    have hdt1 : {p : List Bool × List Bool | gH p = true} ∈
        DTIME (encPair encBits encBits) (fun N => 2 ^ (2 ^ (2 ^ (kH * (N + 1))))) :=
      setOf_mem_DTIME_of_computableInO hgHO fun _ => le_rfl
    exact DTIME_mono_of_eventually_le
      (eventually_atTop.2 ⟨1, fun N hN => tower3_mono (by nlinarith)⟩) hdt1
  have hgH_dec : ∀ x : List Bool, x ∈ H ↔ gH (advH x.length, x) = true := by
    intro x
    set m := x.length
    have hlex_lt : lexVal x < 2 ^ m := lexVal_lt x
    have htruth_get : (truthH m).getD (lexVal x) false = decide (x ∈ H) := by
      have hlt : lexVal x < (truthH m).length := by rw [htruthH_len]; exact hlex_lt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      simp only [truthH, List.getElem_map, List.getElem_range]
      rw [bitsOfLexVal_lexVal]
    by_cases hm : m₁ ≤ m
    · set P := 2 ^ (2 ^ (2 ^ (c_P * ((encPair encBits encBits (advH m, x)).length + 1))))
      set E := c_P * ((encPair encBits encBits (advH m, x)).length + 1)
      have hlogP : Nat.log 2 P = 2 ^ (2 ^ E) := Nat.log_pow one_lt_two _
      have hlog2P : Nat.log 2 (Nat.log 2 P) = 2 ^ E := by rw [hlogP]; exact Nat.log_pow one_lt_two _
      have hlog3P : Nat.log 2 (Nat.log 2 (Nat.log 2 P)) = E := by
        rw [hlog2P]; exact Nat.log_pow one_lt_two _
      have hE_ge : c_P * (m + 1) ≤ E := by
        have hlen : m ≤ (encPair encBits encBits (advH m, x)).length := by
          simp only [length_encPair, encBits_apply]; omega
        exact Nat.mul_le_mul_left c_P (by omega)
      have hcP_ge_Cstep : C_step ≤ c_P := by
        have hpos : 1 ≤ (c_g' + 1) * (2 * c_a + 2) := Nat.mul_pos (by omega) (by omega)
        have h1 : C_step + 2 ≤ (c_g' + 1) * (2 * c_a + 2) * (C_step + 2) :=
          Nat.le_mul_of_pos_left _ hpos
        dsimp [c_P]; omega
      have hm_le_E : m ≤ E :=
        (by omega : m ≤ m + 1).trans
          ((Nat.le_mul_of_pos_left _ (by dsimp [c_P]; omega)).trans hE_ge)
      have hmCap : min m (Nat.log 2 (Nat.log 2 (Nat.log 2 P))) = m := by
        rw [hlog3P]; exact Nat.min_eq_left hm_le_E
      have hK : minTwoPow m (Nat.log 2 P) = 2 ^ m := by
        rw [hlogP]
        exact minTwoPow_eq (Nat.pow_le_pow_right (by norm_num)
          (hm_le_E.trans Nat.lt_two_pow_self.le))
      have hnCap : min (C_step * (m + 1)) (Nat.log 2 P) = nOf m := by
        rw [hlogP]
        have hle : C_step * (m + 1) ≤ E := (Nat.mul_le_mul_right _ hcP_ge_Cstep).trans hE_ge
        exact Nat.min_eq_left (hle.trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
      have hcut_le : 2 * (adv (nOf m)).length + 1 + nOf m ≤ E / (c_g' + 1) := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        have hlog_le : Nat.log 2 (nOf m + 2) ≤ nOf m + 2 := Nat.log_le_self 2 (nOf m + 2)
        have ha_le : (adv (nOf m)).length ≤ c_a * (nOf m + 3) := by
          have h1 := hc_a (nOf m)
          have h2 : c_a * Nat.log 2 (nOf m + 2) ≤ c_a * (nOf m + 2) :=
            Nat.mul_le_mul_left c_a hlog_le
          have h3 : c_a * (nOf m + 2) + c_a = c_a * (nOf m + 3) := by ring
          omega
        have h1 : 2 * (adv (nOf m)).length + 1 + nOf m ≤ (2 * c_a + 1) * (nOf m + 3) := by
          have hmul : 2 * (adv (nOf m)).length ≤ 2 * (c_a * (nOf m + 3)) :=
            Nat.mul_le_mul_left 2 ha_le
          have hring : 2 * (c_a * (nOf m + 3)) + (nOf m + 3) = (2 * c_a + 1) * (nOf m + 3) := by
            ring
          omega
        have h2 : nOf m + 3 ≤ (C_step + 2) * (m + 1) := by
          have h1m : 1 ≤ m := by
            have : 16 ≤ m :=
              ((le_max_right _ _).trans ((le_max_right _ _).trans
                ((le_max_right _ _).trans (le_max_right _ _)))).trans hm
            omega
          have hring : (C_step + 2) * (m + 1) = C_step * (m + 1) + 2 * (m + 1) := by ring
          dsimp [nOf]; omega
        have h3 : (2 * c_a + 1) * (nOf m + 3) ≤ (2 * c_a + 2) * (C_step + 2) * (m + 1) := by
          calc (2 * c_a + 1) * (nOf m + 3)
              ≤ (2 * c_a + 2) * ((C_step + 2) * (m + 1)) := Nat.mul_le_mul (by omega) h2
            _ = (2 * c_a + 2) * (C_step + 2) * (m + 1) := (mul_assoc _ _ _).symm
        calc (2 * (adv (nOf m)).length + 1 + nOf m) * (c_g' + 1)
            ≤ ((2 * c_a + 2) * (C_step + 2) * (m + 1)) * (c_g' + 1) :=
              Nat.mul_le_mul_right _ (h1.trans h3)
          _ = ((c_g' + 1) * (2 * c_a + 2) * (C_step + 2)) * (m + 1) := by ring
          _ ≤ c_P * (m + 1) := Nat.mul_le_mul_right _ (by dsimp [c_P]; omega)
          _ ≤ E := hE_ge
      have hcut : min (2 * (adv (nOf m)).length + 1 + nOf m)
          (Nat.log 2 (Nat.log 2 (Nat.log 2 P)) / (c_g' + 1)) =
          2 * (adv (nOf m)).length + 1 + nOf m := by
        rw [hlog3P]; exact Nat.min_eq_left hcut_le
      have hgVals_eq : (BitString.enumList (nOf m)).map
          (fun z => gRaw ((encPair encBits encBits (adv (nOf m), z)).take
            (2 * (adv (nOf m)).length + 1 + nOf m))) =
          (BitString.enumList (nOf m)).map (fun z => g (adv (nOf m), z)) := by
        refine List.map_congr_left fun z hz => ?_
        have hzl : z.length = nOf m := BitString.mem_enumList.1 hz
        have hplen : (encPair encBits encBits (adv (nOf m), z)).length =
            2 * (adv (nOf m)).length + 1 + nOf m := by
          simp only [length_encPair, encBits_apply, hzl]
        rw [← hplen, List.take_length, hgRaw_eq]
      have hdec : decodeAdvDec.decode (advH m) = (true, (adv (nOf m), idxOf m)) := by
        dsimp only [advH]; rw [ite_eq_left hm]; exact decodeAdvDec.decode_enc _
      have hTsel : (goodList m).getD (min (idxOf m) (goodList m).length) [] = truthH m := by
        rw [Nat.min_eq_left (hidx_spec m hm).1.le]
        exact (hidx_spec m hm).2
      have hval : gH (advH m, x) = decide (x ∈ H) := by
        have h1 : gH (advH m, x) = ampDecodePad C_step c_g' gRaw ((advH m, x), P) := rfl
        rw [h1, ampDecodePad_of_decode_true hdec hmCap hK hnCap hcut]
        dsimp only
        rw [hgVals_eq]
        change ((goodList m).getD (min (idxOf m) (goodList m).length) []).getD
          (min (lexVal x) ((goodList m).getD (min (idxOf m) (goodList m).length) []).length) false =
          decide (x ∈ H)
        rw [hTsel, Nat.min_eq_left (by rw [htruthH_len]; exact hlex_lt.le), htruth_get]
      rw [hval, decide_eq_true_eq]
    · have hdec : decodeAdvDec.decode (advH m) = (false, (truthH m, 0)) := by
        dsimp only [advH]; rw [ite_eq_right hm]; exact decodeAdvDec.decode_enc _
      have hval : gH (advH m, x) = decide (x ∈ H) := by
        dsimp only [gH]
        rw [ampDecodePad_of_decode_false hdec, htruth_get]
      rw [hval, decide_eq_true_eq]
  exact hH_not ⟨advH, gH, hadvH_log, hgH_eee, hgH_dec⟩

/-- **Lemma `\label{lm:3_4}`** (`tm.tex:159-164`):
If `(NEEE ∩ coNEEE) \ EEE/log ≠ ∅`, then there exists a language
`L ∈ NTIME(2 ^ 2 ^ 2 ^ n) ∩ coNTIME(2 ^ 2 ^ 2 ^ n)` such that every `EEE/log` algorithm agrees
with `L` on at most a `1 / 2 + 1 / n` fraction of strings for infinitely many input lengths `n`. -/
theorem lemma_3_4 (hHyp : ∃ H ∈ NEEE ∩ coNEEE, H ∉ EEELog) :
    ∃ L : Set (List Bool),
      L ∈ NTIME encBits (fun n => 2 ^ (2 ^ (2 ^ n))) ∧
      Lᶜ ∈ NTIME encBits (fun n => 2 ^ (2 ^ (2 ^ n))) ∧
      ∀ (adv : ℕ → List Bool) (g : List Bool × List Bool → Bool),
        IsLogAdvice adv → IsEEEComputablePair g →
        ∃ᶠ n : ℕ in atTop,
          (#(@Finset.filter (BitString n) (fun z =>
            g (adv n, List.ofFn z) = true ↔ List.ofFn z ∈ L)
            (fun _ => Classical.propDecidable _) univ) : ℝ) / (2 : ℝ) ^ n ≤
            1 / 2 + 1 / (n : ℝ) := by
  classical
  obtain ⟨H, ⟨hH_neee, hH_coneee⟩, hH_not⟩ := hHyp
  obtain ⟨c₁, hc₁⟩ := Set.mem_iUnion.1 hH_neee
  obtain ⟨c₂, hc₂⟩ := Set.mem_iUnion.1 hH_coneee
  let c : ℕ := max c₁ c₂ + 1
  have hH_nt : H ∈ NTIME encBits (fun m => 2 ^ (2 ^ (2 ^ (c * m)))) :=
    NTIME_mono (fun m => tower3_mono (Nat.mul_le_mul_right m (by dsimp [c]; omega))) hc₁
  have hHc_nt : Hᶜ ∈ NTIME encBits (fun m => 2 ^ (2 ^ (2 ^ (c * m)))) :=
    NTIME_mono (fun m => tower3_mono (Nat.mul_le_mul_right m (by dsimp [c]; omega))) hc₂
  obtain ⟨V₁, C₁, hV₁O, hV₁_iff⟩ := exists_verifier_of_mem_NTIME hH_nt
  obtain ⟨V₀, C₀, hV₀O, hV₀_iff⟩ := exists_verifier_of_mem_NTIME hHc_nt
  have hV₁_poly : ComputableInPolyTime V₁ (encPair encBits encBits) encBool :=
    hV₁O.computableInPolyTime (id' (encIn := encPair encBits encBits)).polyBounded_length
      (id' (encIn := encPair encBits encBits)).polyBounded_length
  have hV₀_poly : ComputableInPolyTime V₀ (encPair encBits encBits) encBool :=
    hV₀O.computableInPolyTime (id' (encIn := encPair encBits encBits)).polyBounded_length
      (id' (encIn := encPair encBits encBits)).polyBounded_length
  let C_step : ℕ := c + 20
  let m₀ : ℕ := Nat.log 2 (C₁ + C₀ + 4) + 2
  let truthH (m : ℕ) : List Bool := (List.range (2 ^ m)).map fun j => decide (bitsOfLexVal m j ∈ H)
  have htruthH_len (m : ℕ) : (truthH m).length = 2 ^ m := by simp [truthH]
  have hcert_suff (m : ℕ) (hm : m₀ ≤ m) :
      C₁ * 2 ^ (2 ^ (2 ^ (c * m))) + C₁ ≤ ampCertLen c m ∧
      C₀ * 2 ^ (2 ^ (2 ^ (c * m))) + C₀ ≤ ampCertLen c m := by
    have hC_le : C₁ + C₀ + 4 ≤ 2 ^ m := by
      have h1 : C₁ + C₀ + 4 < 2 ^ (Nat.log 2 (C₁ + C₀ + 4) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) _
      have h2 : 2 ^ (Nat.log 2 (C₁ + C₀ + 4) + 1) ≤ 2 ^ m :=
        Nat.pow_le_pow_right (by norm_num) (by dsimp [m₀] at hm; omega)
      omega
    have haux : ∀ C ≤ 2 ^ m, C * 2 ^ (2 ^ (2 ^ (c * m))) + C ≤ ampCertLen c m := by
      intro C hCm
      have hc1 : 1 ≤ c := by dsimp [c]; omega
      have h2m_le_T : 2 ^ m ≤ 2 ^ (2 ^ (2 ^ (c * m))) := by
        have hm_le : m ≤ c * m := Nat.le_mul_of_pos_left m hc1
        exact Nat.pow_le_pow_right (by norm_num)
          (hm_le.trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
      have h1 : C * 2 ^ (2 ^ (2 ^ (c * m))) + C ≤ (2 ^ m + 1) * 2 ^ (2 ^ (2 ^ (c * m))) := by
        have hCT : C ≤ 2 ^ (2 ^ (2 ^ (c * m))) := hCm.trans h2m_le_T
        have hmul : C * 2 ^ (2 ^ (2 ^ (c * m))) ≤ 2 ^ m * 2 ^ (2 ^ (2 ^ (c * m))) :=
          Nat.mul_le_mul_right _ hCm
        calc C * 2 ^ (2 ^ (2 ^ (c * m))) + C
            ≤ 2 ^ m * 2 ^ (2 ^ (2 ^ (c * m))) + 2 ^ (2 ^ (2 ^ (c * m))) :=
              Nat.add_le_add hmul hCT
          _ = (2 ^ m + 1) * 2 ^ (2 ^ (2 ^ (c * m))) := by ring
      have h2 : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        rw [pow_succ, mul_two]; omega
      have h3 : m + 1 ≤ 2 ^ (2 ^ (c * m)) := by
        have hm2 : m + 1 ≤ 2 ^ (c * m) := by
          rcases Nat.eq_zero_or_pos m with rfl | hmpos
          · simp
          · have : m + 1 ≤ 2 ^ m := by
              have : m < 2 ^ m := Nat.lt_two_pow_self
              omega
            exact this.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left m hc1))
        exact hm2.trans Nat.lt_two_pow_self.le
      have h4 : (2 ^ m + 1) * 2 ^ (2 ^ (2 ^ (c * m))) ≤ 2 ^ (2 ^ (2 ^ (c * m) + 1)) := by
        calc (2 ^ m + 1) * 2 ^ (2 ^ (2 ^ (c * m)))
            ≤ 2 ^ (m + 1) * 2 ^ (2 ^ (2 ^ (c * m))) := Nat.mul_le_mul_right _ h2
          _ = 2 ^ ((m + 1) + 2 ^ (2 ^ (c * m))) := (pow_add _ _ _).symm
          _ ≤ 2 ^ (2 ^ (2 ^ (c * m)) + 2 ^ (2 ^ (c * m))) :=
              Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right h3 _)
          _ = 2 ^ (2 ^ (2 ^ (c * m) + 1)) := by rw [pow_succ, mul_two]
      have h5 : 2 ^ (c * m) + 1 ≤ 2 ^ ((c + 1) * m + 3) := by
        have : 1 ≤ 2 ^ (c * m) := Nat.one_le_two_pow
        have hle : 2 ^ (c * m) + 1 ≤ 2 ^ (c * m + 1) := by rw [pow_succ, mul_two]; omega
        exact hle.trans (Nat.pow_le_pow_right (by norm_num) (by
          have : c * m ≤ (c + 1) * m := Nat.mul_le_mul_right m (Nat.le_succ c)
          omega))
      exact h1.trans (h4.trans (Nat.pow_le_pow_right (by norm_num)
        (Nat.pow_le_pow_right (by norm_num) h5)))
    exact ⟨haux C₁ (by omega), haux C₀ (by omega)⟩
  let L : Set (List Bool) := ampHardLang H c m₀
  -- Equivalence of `ampVerifier` with `L` (`targetBit = true`) and `Lᶜ` (`targetBit = false`)
  have hver_iff (targetBit : Bool) (z : List Bool) :
      (if targetBit then z ∈ L else z ∈ Lᶜ) ↔
        ∃ W : List Bool, W.length = ampWitLen c m₀ z ∧
          ampVerifier c m₀ V₁ V₀ targetBit (z, W) = true := by
    by_cases hv : ampValidLen c m₀ z = true
    · set m := z.length / (c + 20) - 1
      have hm_ge : m₀ ≤ m := ((ampValidLen_eq_true_iff c m₀ z).1 hv).2.2
      have hK_le : 2 ^ m ≤ ampWitLen c m₀ z := by
        rw [ampWitLen_of_valid hv]; exact Nat.le_add_right _ _
      have hK_pos : 0 < 2 ^ m := Nat.two_pow_pos m
      have hCL_eq (W : List Bool) (hW : W.length = ampWitLen c m₀ z) :
          minTwoPow m W.length = 2 ^ m ∧ (W.length - 2 ^ m) / 2 ^ m = ampCertLen c m := by
        have h1 : minTwoPow m W.length = 2 ^ m := minTwoPow_eq (hW ▸ hK_le)
        refine ⟨h1, ?_⟩
        rw [hW, ampWitLen_of_valid hv, Nat.add_sub_cancel_left, Nat.mul_div_right _ hK_pos]
      constructor
      · intro hz_mem
        have hcert_exists (j : ℕ) (hj : j < 2 ^ m) :
            ∃ cert : List Bool, cert.length = ampCertLen c m ∧
              (if (truthH m).getD j false then V₁ (bitsOfLexVal m j, cert)
                else V₀ (bitsOfLexVal m j, cert)) = true := by
          have hjlen : j < (truthH m).length := by rw [htruthH_len]; exact hj
          have hget : (truthH m).getD j false = decide (bitsOfLexVal m j ∈ H) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlen, Option.getD_some]
            simp [truthH]
          rw [hget]
          by_cases hxH : bitsOfLexVal m j ∈ H
          · simp only [decide_eq_true hxH, ↓reduceIte]
            exact (hV₁_iff (bitsOfLexVal m j) (ampCertLen c m) (by
              simpa [length_bitsOfLexVal] using (hcert_suff m hm_ge).1)).1 hxH
          · simp only [decide_eq_false hxH, Bool.false_eq_true, ↓reduceIte]
            exact (hV₀_iff (bitsOfLexVal m j) (ampCertLen c m) (by
              simpa [length_bitsOfLexVal] using (hcert_suff m hm_ge).2)).1 hxH
        let certOf (j : ℕ) : List Bool :=
          if hj : j < 2 ^ m then (hcert_exists j hj).choose
          else List.replicate (ampCertLen c m) false
        let bs : List (List Bool) := (List.range (2 ^ m)).map certOf
        have hbs_len : ∀ b ∈ bs, b.length = ampCertLen c m := by
          intro b hb
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
          have hjlt : j < 2 ^ m := List.mem_range.1 hj
          dsimp only [certOf]; rw [dite_eq_left hjlt]; exact (hcert_exists j hjlt).choose_spec.1
        let W : List Bool := truthH m ++ bs.flatten
        have hWlen : W.length = ampWitLen c m₀ z := by
          dsimp only [W]
          rw [ampWitLen_of_valid hv, List.length_append, htruthH_len,
            length_flatten_const bs _ hbs_len]
          simp [bs, m]
        refine ⟨W, hWlen, ?_⟩
        obtain ⟨hK_eq, hCL_eq'⟩ := hCL_eq W hWlen
        have hT_eq : W.take (2 ^ m) = truthH m := by
          dsimp only [W]; exact List.take_left' (htruthH_len m)
        have hallOk : ((List.range (2 ^ m)).filter fun j =>
            !(if (truthH m).getD j false then
                V₁ (bitsOfLexVal m j, (W.drop (2 ^ m + j * ampCertLen c m)).take (ampCertLen c m))
              else
                V₀ (bitsOfLexVal m j,
                  (W.drop (2 ^ m + j * ampCertLen c m)).take (ampCertLen c m)))).isEmpty =
            true := by
          rw [List.isEmpty_iff_length_eq_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro j hj
          have hjlt : j < 2 ^ m := List.mem_range.1 hj
          have hdrop : (W.drop (2 ^ m + j * ampCertLen c m)).take (ampCertLen c m) = certOf j := by
            have hflat := flat_blocks_drop_take (truthH m) bs (ampCertLen c m) hbs_len j
              (by simpa [bs] using hjlt)
            rw [htruthH_len] at hflat
            simpa [W, bs] using hflat
          rw [hdrop]
          have hspec : (if (truthH m).getD j false then V₁ (bitsOfLexVal m j, certOf j)
              else V₀ (bitsOfLexVal m j, certOf j)) = true := by
            dsimp only [certOf]; rw [dite_eq_left hjlt]; exact (hcert_exists j hjlt).choose_spec.2
          rw [hspec]; simp
        rw [ampVerifier_of_valid hv hK_eq hCL_eq']
        rw [hT_eq, hallOk]
        cases targetBit
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.not_eq_true']
          simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff, L, ampHardLang,
            Set.mem_ofPred_eq, hv, true_and] at hz_mem
          exact Bool.eq_false_iff.2 hz_mem
        · simp only [↓reduceIte, Bool.true_and]
          simp only [↓reduceIte, L, ampHardLang, Set.mem_ofPred_eq] at hz_mem
          exact hz_mem.2
      · rintro ⟨W, hWlen, hVok⟩
        obtain ⟨hK_eq, hCL_eq'⟩ := hCL_eq W hWlen
        rw [ampVerifier_of_valid hv hK_eq hCL_eq'] at hVok
        have hallOk : ∀ j < 2 ^ m,
            (if (W.take (2 ^ m)).getD j false then
              V₁ (bitsOfLexVal m j, (W.drop (2 ^ m + j * ampCertLen c m)).take (ampCertLen c m))
            else
              V₀ (bitsOfLexVal m j, (W.drop (2 ^ m + j * ampCertLen c m)).take (ampCertLen c m))) =
              true := by
          have hfilt_empty : ((List.range (2 ^ m)).filter fun j =>
              !(if (W.take (2 ^ m)).getD j false then
                  V₁ (bitsOfLexVal m j,
                    (W.drop (2 ^ m + j * ampCertLen c m)).take (ampCertLen c m))
                else
                  V₀ (bitsOfLexVal m j,
                    (W.drop (2 ^ m + j * ampCertLen c m)).take (ampCertLen c m)))).isEmpty =
              true := by
            cases targetBit
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hVok
              exact hVok.1
            · simp only [↓reduceIte, Bool.and_eq_true] at hVok
              exact hVok.1
          rw [List.isEmpty_iff_length_eq_zero, List.length_eq_zero_iff,
            List.filter_eq_nil_iff] at hfilt_empty
          intro j hjlt
          have hok := hfilt_empty j (List.mem_range.2 hjlt)
          cases hval : (if (W.take (2 ^ m)).getD j false then
              V₁ (bitsOfLexVal m j, (W.drop (2 ^ m + j * ampCertLen c m)).take (ampCertLen c m))
            else
              V₀ (bitsOfLexVal m j, (W.drop (2 ^ m + j * ampCertLen c m)).take (ampCertLen c m)))
          · rw [hval] at hok; simp at hok
          · rfl
        have hT_eq : W.take (2 ^ m) = truthH m := by
          have hlen1 : (W.take (2 ^ m)).length = 2 ^ m :=
            List.length_take_of_le (hWlen ▸ hK_le)
          refine List.ext_getElem (by rw [hlen1, htruthH_len]) fun j hj1 hj2 => ?_
          have hjlt : j < 2 ^ m := by omega
          have hok' := hallOk j hjlt
          have hcert_len : ((W.drop (2 ^ m + j * ampCertLen c m)).take (ampCertLen c m)).length =
              ampCertLen c m := by
            rw [List.length_take, List.length_drop, hWlen, ampWitLen_of_valid hv]
            have hmul : (j + 1) * ampCertLen c m ≤ 2 ^ m * ampCertLen c m :=
              Nat.mul_le_mul_right _ (by omega)
            rw [add_mul, one_mul] at hmul
            change min (ampCertLen c m)
              (2 ^ m + 2 ^ m * ampCertLen c m - (2 ^ m + j * ampCertLen c m)) = ampCertLen c m
            exact Nat.min_eq_left (by omega)
          have hgetW : (W.take (2 ^ m)).getD j false = (W.take (2 ^ m))[j] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some]
          have hgetH : (truthH m)[j] = decide (bitsOfLexVal m j ∈ H) := by simp [truthH]
          rw [hgetW] at hok'
          rw [hgetH]
          cases hbitW : (W.take (2 ^ m))[j]
          · rw [hbitW] at hok'
            simp only [Bool.false_eq_true, ↓reduceIte] at hok'
            have hnotH : bitsOfLexVal m j ∉ H :=
              (hV₀_iff (bitsOfLexVal m j) (ampCertLen c m) (by
                simpa [length_bitsOfLexVal] using (hcert_suff m hm_ge).2)).2
                ⟨_, hcert_len, hok'⟩
            simp [hnotH]
          · rw [hbitW] at hok'
            simp only [↓reduceIte] at hok'
            have hinH : bitsOfLexVal m j ∈ H :=
              (hV₁_iff (bitsOfLexVal m j) (ampCertLen c m) (by
                simpa [length_bitsOfLexVal] using (hcert_suff m hm_ge).1)).2
                ⟨_, hcert_len, hok'⟩
            simp [hinH]
        rw [hT_eq] at hVok
        cases targetBit
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hVok
          simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff, L, ampHardLang,
            Set.mem_ofPred_eq, hv, true_and]
          rw [hVok.2]; exact Bool.false_ne_true
        · simp only [↓reduceIte, Bool.and_eq_true] at hVok
          exact ⟨hv, hVok.2⟩
    · have hvf : ampValidLen c m₀ z = false := Bool.eq_false_iff.2 hv
      have hwl0 : ampWitLen c m₀ z = 0 := ampWitLen_of_invalid hvf
      cases targetBit
      · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff, L, ampHardLang,
          Set.mem_ofPred_eq, hvf, Bool.false_eq_true, false_and, not_false_eq_true, true_iff]
        refine ⟨[], by simp [hwl0], ?_⟩
        rw [ampVerifier_of_invalid hvf]; rfl
      · simp only [↓reduceIte, L, ampHardLang, Set.mem_ofPred_eq, hvf, Bool.false_eq_true,
          false_and, false_iff, not_exists, not_and]
        intro W _
        rw [ampVerifier_of_invalid hvf]; simp
  -- Show both `L` and `Lᶜ` belong to `NTIME encBits (fun n => 2 ^ 2 ^ 2 ^ n)`
  have hmem_NTIME (targetBit : Bool) :
      (if targetBit then L else Lᶜ) ∈ NTIME encBits (fun n => 2 ^ (2 ^ (2 ^ n))) := by
    obtain ⟨Cℓ, Dℓ, hℓO⟩ := exists_computableInO_ampWitLen c m₀
    obtain ⟨cv, dv, hVO⟩ :=
      computableInPolyTime_to_inO
        (computableInPolyTime_ampVerifier c m₀ hV₁_poly hV₀_poly targetBit)
    let D_tot : ℕ := max Dℓ dv + 2
    let C_tot : ℕ := (Cℓ + cv + 4) * 16 ^ D_tot + 8
    have hset_eq : (if targetBit then L else Lᶜ) =
        {z | ∃ W : List Bool, W.length = ampWitLen c m₀ z ∧
          ampVerifier c m₀ V₁ V₀ targetBit (z, W) = true} := by
      cases targetBit
      · ext z; simpa using hver_iff false z
      · ext z; simpa using hver_iff true z
    rw [hset_eq]
    have hnt_big :
        {z | ∃ W : List Bool, W.length = ampWitLen c m₀ z ∧
          ampVerifier c m₀ V₁ V₀ targetBit (z, W) = true} ∈
        NTIME encBits (fun n =>
          C_tot * (2 ^ (2 ^ (2 ^ ((c + 1) * (n / (c + 20) - 1) + 5))) + n + 1) ^ D_tot) := by
      refine setOf_exists_mem_NTIME hℓO hVO (C := 1) fun z W hWlen => ?_
      set m := z.length / (c + 20) - 1
      set U := 2 ^ (2 ^ (2 ^ ((c + 1) * m + 5)))
      set B := U + z.length + 1
      have hU1 : 1 ≤ U := Nat.one_le_two_pow
      have hB1 : 1 ≤ B := by omega
      have hW_le : W.length ≤ 2 * U := by
        rw [hWlen]
        cases hv : ampValidLen c m₀ z
        · rw [ampWitLen_of_invalid hv]; omega
        · rw [ampWitLen_of_valid hv]
          have hmul : 2 ^ m * ampCertLen c m ≤ U := two_pow_mul_ampCertLen_le c m
          have h2mU : 2 ^ m ≤ U := by
            have : m ≤ (c + 1) * m + 5 := by
              have : m ≤ (c + 1) * m := Nat.le_mul_of_pos_left m (by omega)
              omega
            exact Nat.pow_le_pow_right (by norm_num)
              (this.trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
          change 2 ^ m + 2 ^ m * ampCertLen c m ≤ 2 * U
          omega
      have hpair_len : (encPair encBits encBits (z, W)).length + 1 ≤ 4 * B := by
        simp only [length_encPair, encBits_apply]; omega
      have h1 : z.length ≤ B ^ D_tot :=
        (by omega : z.length ≤ B).trans (Nat.le_self_pow (by dsimp [D_tot]; omega) B)
      have h2 : Cℓ * B ^ Dℓ ≤ Cℓ * B ^ D_tot :=
        Nat.mul_le_mul_left Cℓ (Nat.pow_le_pow_right hB1 (by dsimp [D_tot]; omega))
      have h3 : cv * ((encPair encBits encBits (z, W)).length + 1) ^ dv ≤
          cv * 16 ^ D_tot * B ^ D_tot := by
        calc cv * ((encPair encBits encBits (z, W)).length + 1) ^ dv
            ≤ cv * (4 * B) ^ dv :=
              Nat.mul_le_mul_left cv (Nat.pow_le_pow_left hpair_len dv)
          _ ≤ cv * (16 * B) ^ D_tot := by
              refine Nat.mul_le_mul_left cv ?_
              calc (4 * B) ^ dv ≤ (16 * B) ^ dv := Nat.pow_le_pow_left (by omega) dv
                _ ≤ (16 * B) ^ D_tot := Nat.pow_le_pow_right (by omega) (by dsimp [D_tot]; omega)
          _ = cv * 16 ^ D_tot * B ^ D_tot := by rw [mul_pow, mul_assoc]
      have h16_ge : 1 ≤ 16 ^ D_tot := Nat.one_le_pow _ _ (by norm_num)
      have hCℓ_le : Cℓ ≤ Cℓ * 16 ^ D_tot := Nat.le_mul_of_pos_right Cℓ h16_ge
      have htot : (1 + Cℓ + cv * 16 ^ D_tot) ≤ C_tot := by
        have : Cℓ + cv * 16 ^ D_tot ≤ (Cℓ + cv) * 16 ^ D_tot := by rw [add_mul]; omega
        have : (Cℓ + cv) * 16 ^ D_tot ≤ (Cℓ + cv + 4) * 16 ^ D_tot :=
          Nat.mul_le_mul_right _ (by omega)
        dsimp [C_tot]; omega
      have hsum : z.length + Cℓ * B ^ Dℓ +
          cv * ((encPair encBits encBits (z, W)).length + 1) ^ dv ≤
          (1 + Cℓ + cv * 16 ^ D_tot) * B ^ D_tot := by
        calc z.length + Cℓ * B ^ Dℓ +
              cv * ((encPair encBits encBits (z, W)).length + 1) ^ dv
            ≤ B ^ D_tot + Cℓ * B ^ D_tot + cv * 16 ^ D_tot * B ^ D_tot := by omega
          _ = (1 + Cℓ + cv * 16 ^ D_tot) * B ^ D_tot := by ring
      have hfinal := hsum.trans (Nat.mul_le_mul_right _ htot)
      simpa only [one_mul, encBits_apply] using hfinal.trans (Nat.le_add_right _ 1)
    exact NTIME_mono_of_eventually_le (eventually_amp_bound_le_tower3 c C_tot D_tot) hnt_big
  exact ⟨L, by simpa using hmem_NTIME true, by simpa using hmem_NTIME false,
    ampHardLang_hard_against_eeelog hH_not⟩

end Papers.arxiv_1001_0117
