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
public import Papers.arxiv_1001_0117.TripleExpRSHadamard
import Papers.arxiv_1001_0117.TripleExpAmpHelpers
import CslibFrontier.Computability.Circuit.Boolean.ShannonSynthesis
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Synthesis
import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# One-way permutation hard language in `E` and tagged Blum–Micali–Goldreich–Levin PRG definition

Constructs the hard language in `E` and the tagged Blum–Micali–Goldreich–Levin generator from a
`2 ^ (n ^ ε)`-secure one-way permutation `π` for Section 4.1 (`SparseManyOne.lean` and
`BlumMicaliPRG.lean`):

* `eps_le_one_of_owp`: any `2 ^ (n ^ ε)`-secure one-way permutation (`0 < ε`) satisfies `ε ≤ 1`.
* `owpHardLang`: hard language in `E` (`owpHardLang_mem_E`) with De Morgan circuit complexity
  eventually at least `2 ^ (m ^ (ε / 2))` (`owpHardLang_circuitComplexity`).
* `bmTag`: tagged two-bit-stretch generator
  `bmTag π tag x = π(π(s)) ++ r ++ extra ++ [⟨π(s), r⟩ ^^ tag.1, ⟨s, r⟩ ^^ tag.2]`, with
  `length_bmTag`, `computableInPolyTime_bmTag`, and `bmTag_injective_with_tag`.

## Main definitions

* `owpHardLang`: hard language in `E` extracting bits of `π⁻¹`.
* `bmTag`: tagged Blum–Micali–Goldreich–Levin PRG with 2-bit stretch.

## Main results

* `eps_le_one_of_owp`, `owpHardLang_mem_E`, `owpHardLang_circuitComplexity`.
* `length_bmTag`, `computableInPolyTime_bmTag`, `bmTag_injective_with_tag`.
-/

public section

namespace Papers.arxiv_1001_0117

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean
open Finset Filter Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private lemma ofFn_ofList_eq_owp {n : ℕ} {l : List Bool} (hl : l.length = n) :
    List.ofFn (BitString.ofList n l) = l := by
  refine List.ext_getElem (by simp [hl]) fun i hi1 hi2 => ?_
  rw [List.getElem_ofFn]
  dsimp only [BitString.ofList]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]

private lemma invFun_length_of_owp' {π : List Bool → List Bool}
    (hbij : Function.Bijective π) (hlen : ∀ x, (π x).length = x.length) (y : List Bool) :
    (Function.invFun π y).length = y.length := by
  have h1 := Function.rightInverse_invFun hbij.2 y
  have h2 := hlen (Function.invFun π y)
  rw [h1] at h2
  exact h2.symm

/-! ### Exponent bound `ε ≤ 1` from finite Shannon synthesis -/

/-- Any `2 ^ (n ^ ε)`-secure one-way permutation satisfies `ε ≤ 1`. -/
theorem eps_le_one_of_owp {π : List Bool → List Bool} {ε : ℝ}
    (hπ : IsSecureOneWayPermutation (fun n => (2 : ℝ) ^ ((n : ℝ) ^ ε)) π) :
    ε ≤ 1 := by
  classical
  by_contra hgt
  push Not at hgt
  have hgap : 0 < ε - 1 := by linarith
  have hsec := hπ.2.2.2.2
  have hbig : ∀ᶠ n : ℕ in atTop, (max (27 * 2 ^ n) 1 : ℝ) ≤
      (1 / 4 : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ ε) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (ε - 1)) atTop atTop :=
      (tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (eventually_ge_atTop (2 : ℝ)), eventually_ge_atTop 16] with
        n hn h16
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hpow_ge : (n : ℝ) + 8 ≤ (n : ℝ) ^ ε := by
      have hsplit : (n : ℝ) ^ (ε - 1) * (n : ℝ) = (n : ℝ) ^ ε := by
        have := (Real.rpow_add hn_pos (ε - 1) 1).symm
        rw [sub_add_cancel, Real.rpow_one] at this
        exact this
      have hmul : 2 * (n : ℝ) ≤ (n : ℝ) ^ ε := by
        rw [← hsplit]; exact mul_le_mul_of_nonneg_right hn hn_pos.le
      have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast h16
      linarith
    have h2 : (2 : ℝ) ^ ((n : ℝ) + 8) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow_ge
    have hsplit2 : (2 : ℝ) ^ ((n : ℝ) + 8) = 256 * (2 : ℝ) ^ n := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      norm_num; ring
    rw [hsplit2] at h2
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hmax : (max (27 * 2 ^ n) 1 : ℝ) = (27 * 2 ^ n : ℝ) :=
      max_eq_left (by linarith)
    rw [hmax]; linarith
  obtain ⟨n, ⟨hsec_n, hbig_n⟩, hn16⟩ :=
    ((hsec.and hbig).and (eventually_ge_atTop 16)).exists
  let invF : BitString n → BitString n :=
    fun x => BitString.ofList n (Function.invFun π (List.ofFn x))
  have hsyn : Synthesis interpretation (inputs n) (Set.range fun j x => invF x j)
      (n * (27 * 2 ^ n / n)) := by
    have hall := Synthesis.iUnion (I := interpretation) (s := inputs n)
      (fun j : Fin n => {fun x => invF x j}) (fun _ => 27 * 2 ^ n / n) fun j => by
        obtain ⟨c, hc, hsize⟩ := ShannonSynthesis.exists_circuit hn16 (fun x => invF x j)
        refine (Synthesis.circuit (s := inputs n) c (fun i x => x i) fun i => ⟨i, rfl⟩).mono
          Set.Subset.rfl (Set.singleton_subset_iff.2 ⟨0, funext fun x => congrFun (hc x) 0⟩) hsize
    refine hall.mono Set.Subset.rfl
      (Set.range_subset_iff.2 fun j => Set.mem_iUnion.2 ⟨j, rfl⟩) ?_
    simp
  obtain ⟨C, hCcomp, hCsize⟩ := hsyn.exists_circuit_outputs
  have hC_le : C.size ≤ max (27 * 2 ^ n) 1 :=
    (hCsize.trans (Nat.mul_div_le (27 * 2 ^ n) n)).trans (le_max_left _ _)
  have hbound := hsec_n (1 / 4) (by norm_num) (by norm_num) (max (27 * 2 ^ n) 1)
    (le_max_right _ _) (by exact_mod_cast hbig_n) C hC_le
  dsimp only [id] at hbound
  have hall_eq : (univ.filter fun x : BitString n => C.eval interpretation x = invF x) = univ := by
    ext x; simp [hCcomp x]
  change (#(univ.filter fun x : BitString n => C.eval interpretation x = invF x) : ℝ) / 2 ^ n ≤
    (2 : ℝ)⁻¹ ^ n + 1 / 4 at hbound
  rw [hall_eq, card_univ, BitString.card, Nat.cast_pow, Nat.cast_ofNat,
    div_self (by positivity : (2 : ℝ) ^ n ≠ 0)] at hbound
  have hinv_le : ((2 : ℝ)⁻¹) ^ n ≤ 1 / 2 := by
    have h1 : ((2 : ℝ)⁻¹) ^ n ≤ ((2 : ℝ)⁻¹) ^ (1 : ℕ) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    simpa using h1
  linarith

/-! ### Hard language `owpHardLang π ∈ E` with subexponential circuit complexity -/

/-- Hard language in `E` associated with a one-way permutation `π`: given `w` of length `m`,
let `k = m / 2`; accept iff `0 < k` and the `(lexVal (w.drop k) % k)`-th bit of `π⁻¹ (w.take k)`
is `true`. -/
@[expose] def owpHardLang (π : List Bool → List Bool) : Set (List Bool) :=
  {w | let k := w.length / 2
       0 < k ∧ (Function.invFun π (w.take k)).getD (lexVal (w.drop k) % k) false = true}

/-- Membership characterization for `owpHardLang π`. -/
theorem mem_owpHardLang {π : List Bool → List Bool} {w : List Bool} :
    w ∈ owpHardLang π ↔
      0 < w.length / 2 ∧
        (Function.invFun π (w.take (w.length / 2))).getD
          (lexVal (w.drop (w.length / 2)) % (w.length / 2)) false = true :=
  Iff.rfl

private def owpDecPad (π : List Bool → List Bool) (q : List Bool × ℕ) : Bool :=
  let k := min (q.1.length / 2) (Nat.log 2 q.2)
  if k = 0 then false
  else
    let y := q.1.take k
    let idx := lexVal (q.1.drop k) % k
    let cands := (BitString.enumList k).filter fun u => decide (π u = y)
    let u := cands.getD 0 []
    u.getD (min idx u.length) false

private lemma computableInPolyTime_owpDecPad {π : List Bool → List Bool}
    (hπ : ComputableInPolyTime π encBits encBits) :
    ComputableInPolyTime (owpDecPad π) (encPair encBits encUnary) encBool := by
  let encQ := encPair encBits encUnary
  have hw : ComputableInPolyTime (fun q : List Bool × ℕ => q.1) encQ encBits :=
    fst encBits encUnary
  have hP : ComputableInPolyTime (fun q : List Bool × ℕ => q.2) encQ encUnary :=
    snd encBits encUnary
  have hhalf : ComputableInPolyTime (fun q : List Bool × ℕ => q.1.length / 2) encQ encUnary :=
    ((hw.trans length_bits).prod (const 2)).trans computableInPolyTime_unaryDiv
  have hlogP : ComputableInPolyTime (fun q : List Bool × ℕ => Nat.log 2 q.2) encQ encUnary :=
    hP.trans unary_log_two
  have hk : ComputableInPolyTime
      (fun q : List Bool × ℕ => min (q.1.length / 2) (Nat.log 2 q.2)) encQ encUnary :=
    (hhalf.prod hlogP).trans unary_min
  have hpowK : PolyBounded (fun q : List Bool × ℕ => (encQ q).length)
      (fun q => 2 ^ min (q.1.length / 2) (Nat.log 2 q.2)) := by
    have hP_pb : PolyBounded (fun q : List Bool × ℕ => (encQ q).length) (fun q => q.2 + 1) :=
      hP.polyBounded.add (.const 1)
    refine hP_pb.mono fun q => ?_
    calc 2 ^ min (q.1.length / 2) (Nat.log 2 q.2)
        ≤ 2 ^ Nat.log 2 q.2 := Nat.pow_le_pow_right (by norm_num) (Nat.min_le_right _ _)
      _ ≤ q.2 + 1 := by
          rcases Nat.eq_zero_or_pos q.2 with h0 | hpos
          · simp [h0]
          · exact (Nat.pow_log_le_self 2 hpos.ne').trans (Nat.le_succ _)
  have henum := bitsEnumList_of_polyBounded hk hpowK
  have hy := bitsTakeWithInput hw hk
  have hdrop := bitsDropWithInput hw hk
  have hidx_bin : ComputableInPolyTime
      (fun q : List Bool × ℕ => lexVal (q.1.drop (min (q.1.length / 2) (Nat.log 2 q.2))) %
        min (q.1.length / 2) (Nat.log 2 q.2)) encQ encNat :=
    ((hdrop.trans computableInPolyTime_lexVal_binary).prod (hk.trans unary_to_binary)).trans
      binary_mod
  have hfilt := filterWithInput
    (test := fun (q : List Bool × ℕ) (u : List Bool) =>
      decide (π u = q.1.take (min (q.1.length / 2) (Nat.log 2 q.2))))
    henum
    (decide_eq' ((snd encQ encBits).trans hπ) ((fst encQ encBits).trans hy))
  have hu : ComputableInPolyTime
      (fun q : List Bool × ℕ =>
        ((BitString.enumList (min (q.1.length / 2) (Nat.log 2 q.2))).filter fun u =>
          decide (π u = q.1.take (min (q.1.length / 2) (Nat.log 2 q.2)))).getD 0 [])
      encQ encBits :=
    listGetDWithInput hfilt (const 0) []
  have hminIdx := computableInPolyTime_min_binary_unary hidx_bin (hu.trans length_bits)
  have hbit := bitsGetDWithInput hu hminIdx false
  have hk0 := decide_eq' hk (const 0)
  exact (ite_decide hk0 (const false) hbit).of_enc_eq fun _ => rfl

/-- `owpHardLang π` belongs to `E = DTIME(2 ^ O(n))` for every one-way permutation `π`. -/
theorem owpHardLang_mem_E {π : List Bool → List Bool} {s : ℕ → ℝ}
    (hπ : IsSecureOneWayPermutation s π) :
    owpHardLang π ∈ E encBits := by
  obtain ⟨hπ_poly, hbij, hlen, _⟩ := hπ
  have hpad := computableInPolyTime_owpDecPad hπ_poly
  obtain ⟨C, D, hO⟩ := hpad.exists_computableInO_pad length_bits
  have hset : owpHardLang π = {w : List Bool | owpDecPad π (w, 2 ^ w.length) = true} := by
    ext w
    have hlog : Nat.log 2 (2 ^ w.length) = w.length := Nat.log_pow one_lt_two _
    have hk : min (w.length / 2) (Nat.log 2 (2 ^ w.length)) = w.length / 2 := by
      rw [hlog]; exact Nat.min_eq_left (Nat.div_le_self _ _)
    simp only [owpHardLang, Set.mem_ofPred_eq, owpDecPad, hk]
    by_cases h0 : w.length / 2 = 0
    · simp [h0]
    · have hpos : 0 < w.length / 2 := Nat.pos_of_ne_zero h0
      simp only [hpos, true_and, h0, ↓reduceIte]
      set k := w.length / 2
      set u0 := Function.invFun π (w.take k)
      have hu0_len : u0.length = k := by
        rw [invFun_length_of_owp' hbij hlen, List.length_take]; omega
      have hu0_pi : π u0 = w.take k := Function.rightInverse_invFun hbij.2 _
      have hget0 : ((BitString.enumList k).filter fun u => decide (π u = w.take k)).getD 0 [] =
          u0 := by
        have hmem : u0 ∈ (BitString.enumList k).filter fun u => decide (π u = w.take k) :=
          List.mem_filter.2 ⟨BitString.mem_enumList.2 hu0_len, decide_eq_true hu0_pi⟩
        have huniq : ∀ u ∈ (BitString.enumList k).filter fun u => decide (π u = w.take k),
            u = u0 := by
          intro u hu
          have hpi : π u = w.take k := of_decide_eq_true (List.mem_filter.1 hu).2
          exact hbij.1 (hpi.trans hu0_pi.symm)
        rcases hfl : ((BitString.enumList k).filter fun u => decide (π u = w.take k)) with
          _ | ⟨a, l⟩
        · rw [hfl] at hmem; cases hmem
        · exact huniq a (by rw [hfl]; simp)
      have hidx_lt : lexVal (w.drop k) % k < u0.length := by
        rw [hu0_len]; exact Nat.mod_lt _ hpos
      change u0.getD (lexVal (w.drop k) % k) false = true ↔ _
      rw [hget0, Nat.min_eq_left hidx_lt.le]
  have hdt : {w : List Bool | owpDecPad π (w, 2 ^ w.length) = true} ∈
      DTIME encBits (fun m => C * 2 ^ (D * m) * (m + 1) ^ D) :=
    setOf_mem_DTIME_of_computableInO hO fun w => le_rfl
  let cE : ℕ := D + Nat.log 2 (C + 1) + 2 + D
  refine Set.mem_iUnion.2 ⟨cE, ?_⟩
  rw [hset]
  refine DTIME_mono_of_eventually_le ?_ hdt
  refine eventually_atTop.2 ⟨1, fun m hm => ?_⟩
  have hC : C ≤ 2 ^ (Nat.log 2 (C + 1) + 1) :=
    (Nat.le_succ C).trans (Nat.lt_pow_succ_log_self one_lt_two (C + 1)).le
  have hm1 : m + 1 ≤ 2 ^ m := by
    have : m < 2 ^ m := Nat.lt_two_pow_self
    omega
  calc C * 2 ^ (D * m) * (m + 1) ^ D
      ≤ 2 ^ (Nat.log 2 (C + 1) + 1) * 2 ^ (D * m) * (2 ^ m) ^ D :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) (Nat.pow_le_pow_left hm1 D)
    _ = 2 ^ (Nat.log 2 (C + 1) + 1 + D * m + m * D) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ 2 ^ (cE * m) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        dsimp [cE]
        have : Nat.log 2 (C + 1) + 1 ≤ (Nat.log 2 (C + 1) + 2) * m := by nlinarith
        nlinarith

/-- For a `2 ^ (n ^ ε)`-secure one-way permutation `π` (`0 < ε`), `owpHardLang π` has
De Morgan circuit complexity eventually at least `2 ^ (m ^ (ε / 2))`. -/
theorem owpHardLang_circuitComplexity {π : List Bool → List Bool} {ε : ℝ}
    (hε : 0 < ε) (hπ : IsSecureOneWayPermutation (fun n => (2 : ℝ) ^ ((n : ℝ) ^ ε)) π) :
    ∀ᶠ m : ℕ in atTop,
      (2 : ℝ) ^ ((m : ℝ) ^ (ε / 2)) ≤ (circuitComplexity (owpHardLang π) m : ℝ) := by
  classical
  obtain ⟨_, hbij, hlen, _, hsec⟩ := hπ
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hsec
  have hgrowth : ∀ᶠ m : ℕ in atTop,
      ((m / 2 : ℕ) : ℝ) * ((2 : ℝ) ^ ((m : ℝ) ^ (ε / 2)) + 2) ≤
        (1 / 4 : ℝ) * (2 : ℝ) ^ (((m / 2 : ℕ) : ℝ) ^ ε) := by
    have ht1 : Tendsto (fun m : ℕ => (m : ℝ) ^ (ε / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity : 0 < ε / 2)).comp tendsto_natCast_atTop_atTop
    have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < ε / 2 by positivity)).bound
      (show (0 : ℝ) < 1 by norm_num)
    have ht_nat : ∀ᶠ m : ℕ in atTop, Real.log (m : ℝ) ≤ (m : ℝ) ^ (ε / 2) := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog, eventually_ge_atTop 2] with
          m hm h2
      have hln : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
      have hrn : 0 ≤ (m : ℝ) ^ (ε / 2) := by positivity
      simpa [Real.norm_of_nonneg hln, Real.norm_of_nonneg hrn] using hm
    have hbig : ∀ᶠ m : ℕ in atTop,
        (2 + 1 / Real.log 2 + 8 : ℝ) * (3 : ℝ) ^ ε ≤ (m : ℝ) ^ (ε / 2) :=
      ht1.eventually (eventually_ge_atTop _)
    filter_upwards [ht_nat, hbig, eventually_ge_atTop 16] with m hlm hbm hm16
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hm_div : (m : ℝ) / 3 ≤ ((m / 2 : ℕ) : ℝ) := by
      have : m ≤ 3 * (m / 2) := by omega
      have : (m : ℝ) ≤ 3 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hk_rpow : (m : ℝ) ^ ε / (3 : ℝ) ^ ε ≤ ((m / 2 : ℕ) : ℝ) ^ ε := by
      rw [← Real.div_rpow hm_pos.le (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.rpow_le_rpow (by positivity) hm_div hε.le
    have hsplit : (m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (ε / 2) = (m : ℝ) ^ ε := by
      rw [← Real.rpow_add hm_pos]; congr 1; ring
    have hexp : (m : ℝ) ^ (ε / 2) + Real.log (m : ℝ) / Real.log 2 + 4 ≤
        ((m / 2 : ℕ) : ℝ) ^ ε := by
      have h3pos : (0 : ℝ) < (3 : ℝ) ^ ε := by positivity
      have h1 : (2 + 1 / Real.log 2 + 8 : ℝ) * (m : ℝ) ^ (ε / 2) ≤ (m : ℝ) ^ ε / (3 : ℝ) ^ ε := by
        rw [le_div_iff₀ h3pos, ← hsplit]
        have := mul_le_mul_of_nonneg_right hbm (by positivity : 0 ≤ (m : ℝ) ^ (ε / 2))
        linarith
      have h2 : Real.log (m : ℝ) / Real.log 2 ≤ (1 / Real.log 2) * (m : ℝ) ^ (ε / 2) := by
        rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hlm hlog2.le
      have hge1 : (1 : ℝ) ≤ (m : ℝ) ^ (ε / 2) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ m)) (by positivity)
      linarith
    have hpow2 : (2 : ℝ) ^ ((m : ℝ) ^ (ε / 2) + Real.log (m : ℝ) / Real.log 2 + 4) ≤
        (2 : ℝ) ^ (((m / 2 : ℕ) : ℝ) ^ ε) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have h2log : (2 : ℝ) ^ (Real.log (m : ℝ) / Real.log 2) = (m : ℝ) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        mul_div_cancel₀ _ hlog2.ne', Real.exp_log hm_pos]
    have h2split : (2 : ℝ) ^ ((m : ℝ) ^ (ε / 2) + Real.log (m : ℝ) / Real.log 2 + 4) =
        16 * (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) ^ (ε / 2)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), h2log]
      norm_num; ring
    rw [h2split] at hpow2
    have h2ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ (ε / 2)) := by
      have hge1 : (1 : ℝ) ≤ (m : ℝ) ^ (ε / 2) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ m)) (by positivity)
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ ((m : ℝ) ^ (ε / 2)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hge1
    have hdiv_le : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.div_le_self m 2
    nlinarith
  filter_upwards [hgrowth, eventually_ge_atTop (max (2 * k₀ + 4) 16)] with m hgr hm_ge
  set k := m / 2
  have hk_ge : k₀ ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hmk : k ≤ m - k := by omega
  have hsum_m : k + (m - k) = m := Nat.add_sub_cancel' (by omega)
  by_contra hlt
  push Not at hlt
  set S := circuitComplexity (owpHardLang π) m
  let invF : BitString k → BitString k :=
    fun x => BitString.ofList k (Function.invFun π (List.ofFn x))
  have hbit (j : Fin k) :
      complexity interpretation (single fun y : BitString k => invF y j) ≤ S + 2 := by
    let suf : List Bool := bitsOfLexVal (m - k) j.val
    let sufVec : BitString (m - k) := BitString.ofList (m - k) suf
    have hsuf_ofFn : List.ofFn sufVec = suf := ofFn_ofList_eq_owp (length_bitsOfLexVal _ _)
    let L : Language Bool := owpHardLang π
    let ρ : Fin m → Fin k ⊕ Bool := fun i => appendInputs sufVec (Fin.cast hsum_m.symm i)
    have hsub := complexity_substitute_le ρ (L.slice m)
    have heq : (fun y : BitString k =>
        L.slice m (substitute ρ y)) = fun y => invF y j := by
      funext y
      rw [Language.slice, Bool.eq_iff_iff, decide_eq_true_eq]
      have hof : List.ofFn (substitute ρ y) = List.ofFn y ++ suf := by
        have h1 : List.ofFn (substitute ρ y) = List.ofFn (Fin.append y sufVec) := by
          refine List.ext_getElem (by simp [hsum_m]) fun t ht1 ht2 => ?_
          rw [List.getElem_ofFn, List.getElem_ofFn]
          have := congrFun (substitute_appendInputs sufVec y)
            (Fin.cast hsum_m.symm ⟨t, by simpa using ht1⟩)
          exact this
        rw [h1, List.ofFn_fin_append, hsuf_ofFn]
      rw [hof]
      have hlen_app : (List.ofFn y ++ suf).length = m := by
        simp [suf, length_bitsOfLexVal]; omega
      have htake : (List.ofFn y ++ suf).take k = List.ofFn y := List.take_left' List.length_ofFn
      have hdrop : (List.ofFn y ++ suf).drop k = suf := List.drop_left' List.length_ofFn
      have hj_lt_pow : j.val < 2 ^ (m - k) :=
        j.isLt.trans (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) hmk))
      have hlex : lexVal suf % k = j.val := by
        rw [lexVal_bitsOfLexVal hj_lt_pow, Nat.mod_eq_of_lt j.isLt]
      change (let k' := (List.ofFn y ++ suf).length / 2;
        0 < k' ∧ (Function.invFun π ((List.ofFn y ++ suf).take k')).getD
          (lexVal ((List.ofFn y ++ suf).drop k') % k') false = true) ↔
        (BitString.ofList k (Function.invFun π (List.ofFn y)) j) = true
      dsimp only
      rw [hlen_app]
      change (0 < k ∧ (Function.invFun π ((List.ofFn y ++ suf).take k)).getD
          (lexVal ((List.ofFn y ++ suf).drop k) % k) false = true) ↔ _
      rw [htake, hdrop, hlex]
      simp [BitString.ofList, show 0 < k by omega]
    rw [heq] at hsub
    exact hsub
  have hsyn : Synthesis interpretation (inputs k) (Set.range fun j y => invF y j)
      (k * (S + 2)) := by
    have hall := Synthesis.iUnion (I := interpretation) (s := inputs k)
      (fun j : Fin k => {fun y => invF y j}) (fun _ => S + 2) fun j => by
        obtain ⟨c, hc, hsize⟩ := complexity_le_iff.1 (hbit j)
        refine (Synthesis.circuit (s := inputs k) c (fun i x => x i) fun i => ⟨i, rfl⟩).mono
          Set.Subset.rfl (Set.singleton_subset_iff.2 ⟨0, funext fun x => congrFun (hc x) 0⟩) hsize
    refine hall.mono Set.Subset.rfl
      (Set.range_subset_iff.2 fun j => Set.mem_iUnion.2 ⟨j, rfl⟩) ?_
    simp
  obtain ⟨C, hCcomp, hCsize⟩ := hsyn.exists_circuit_outputs
  have hC_pos : 1 ≤ k * (S + 2) := by nlinarith
  have hC_le_r : ((k * (S + 2) : ℕ) : ℝ) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ ((k : ℝ) ^ ε) := by
    have h1 : ((k * (S + 2) : ℕ) : ℝ) ≤ (k : ℝ) * ((2 : ℝ) ^ ((m : ℝ) ^ (ε / 2)) + 2) := by
      push_cast; nlinarith
    exact h1.trans hgr
  have hbound := hk₀ k hk_ge (1 / 4) (by norm_num) (by norm_num) (k * (S + 2)) hC_pos hC_le_r
    C hCsize
  dsimp only [id] at hbound
  have hall_eq : (univ.filter fun x : BitString k => C.eval interpretation x = invF x) = univ := by
    ext x; simp [hCcomp x]
  change (#(univ.filter fun x : BitString k => C.eval interpretation x = invF x) : ℝ) / 2 ^ k ≤
    (2 : ℝ)⁻¹ ^ k + 1 / 4 at hbound
  rw [hall_eq, card_univ, BitString.card, Nat.cast_pow, Nat.cast_ofNat,
    div_self (by positivity : (2 : ℝ) ^ k ≠ 0)] at hbound
  have hinv_le : ((2 : ℝ)⁻¹) ^ k ≤ 1 / 2 := by
    have h1 : ((2 : ℝ)⁻¹) ^ k ≤ ((2 : ℝ)⁻¹) ^ (1 : ℕ) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    simpa using h1
  linarith

/-! ### Tagged Blum–Micali–Goldreich–Levin PRG (`bmTag`) -/

/-- Tagged two-bit-stretch Blum–Micali–Goldreich–Levin generator: for `x` of length `n = 2k + e`
(`e ∈ {0, 1}`), splits `x = s ++ r ++ extra` and outputs
`π(π(s)) ++ r ++ extra ++ [⟨π(s), r⟩ ^^ tag.1, ⟨s, r⟩ ^^ tag.2]` of length `n + 2`. -/
@[expose] def bmTag (π : List Bool → List Bool) (tag : Bool × Bool) (x : List Bool) : List Bool :=
  let k := x.length / 2
  let s := x.take k
  let r := (x.drop k).take k
  let extra := x.drop (2 * k)
  let s1 := π s
  let s2 := π s1
  s2 ++ r ++ extra ++ [xor (bitInnerProd s1 r) tag.1, xor (bitInnerProd s r) tag.2]

/-- Block decomposition of `bmTag π tag x` for an input of length `n`. -/
theorem bmTag_eq_append {π : List Bool → List Bool} {tag : Bool × Bool} {x : List Bool}
    {n : ℕ} (hn : x.length = n) :
    bmTag π tag x =
      π (π (x.take (n / 2))) ++ (x.drop (n / 2)).take (n / 2) ++ x.drop (2 * (n / 2)) ++
        [xor (bitInnerProd (π (x.take (n / 2))) ((x.drop (n / 2)).take (n / 2))) tag.1,
         xor (bitInnerProd (x.take (n / 2)) ((x.drop (n / 2)).take (n / 2))) tag.2] := by
  subst hn; rfl

/-- `bmTag π tag` stretches every input by exactly 2 bits when `π` is length-preserving. -/
theorem length_bmTag {π : List Bool → List Bool} (hlen : ∀ x, (π x).length = x.length)
    (tag : Bool × Bool) (x : List Bool) :
    (bmTag π tag x).length = x.length + 2 := by
  dsimp only [bmTag]
  simp only [List.length_append, hlen, List.length_take, List.length_drop, List.length_cons,
    List.length_nil]
  omega

/-- `bmTag π tag` is polynomial-time computable whenever `π` is polynomial-time computable. -/
theorem computableInPolyTime_bmTag {π : List Bool → List Bool}
    (hπ : ComputableInPolyTime π encBits encBits) (tag : Bool × Bool) :
    ComputableInPolyTime (bmTag π tag) encBits encBits := by
  have hk : ComputableInPolyTime (fun x : List Bool => x.length / 2) encBits encUnary :=
    (length_bits.prod (const 2)).trans computableInPolyTime_unaryDiv
  have h2k : ComputableInPolyTime (fun x : List Bool => 2 * (x.length / 2)) encBits encUnary :=
    unary_mul' (const 2) hk
  have hs := bitsTakeWithInput id' hk
  have hr := bitsTakeWithInput (bitsDropWithInput id' hk) hk
  have hextra := bitsDropWithInput id' h2k
  have hs1 := hs.trans hπ
  have hs2 := hs1.trans hπ
  have hb1 : ComputableInPolyTime
      (fun x : List Bool => xor (bitInnerProd (π (x.take (x.length / 2)))
        ((x.drop (x.length / 2)).take (x.length / 2))) tag.1) encBits encBool :=
    ((hs1.prod hr).trans computableInPolyTime_bitInnerProd).trans
      (of_finite (encOut := encBool) fun b => xor b tag.1)
  have hb2 : ComputableInPolyTime
      (fun x : List Bool => xor (bitInnerProd (x.take (x.length / 2))
        ((x.drop (x.length / 2)).take (x.length / 2))) tag.2) encBits encBool :=
    ((hs.prod hr).trans computableInPolyTime_bitInnerProd).trans
      (of_finite (encOut := encBool) fun b => xor b tag.2)
  have htail : ComputableInPolyTime
      (fun x : List Bool => [xor (bitInnerProd (π (x.take (x.length / 2)))
          ((x.drop (x.length / 2)).take (x.length / 2))) tag.1,
        xor (bitInnerProd (x.take (x.length / 2))
          ((x.drop (x.length / 2)).take (x.length / 2))) tag.2]) encBits encBits :=
    (hb1.prod hb2).trans (of_finite (encOut := encBits) fun p => [p.1, p.2])
  exact bitsAppend (bitsAppend (bitsAppend hs2 hr) hextra) htail

/-- Injectivity and pairwise disjointness across tags: `bmTag π t₁ x₁ = bmTag π t₂ x₂` forces
both `t₁ = t₂` and `x₁ = x₂`. -/
theorem bmTag_injective_with_tag {π : List Bool → List Bool}
    (hbij : Function.Bijective π) (hlen : ∀ x, (π x).length = x.length)
    {t₁ t₂ : Bool × Bool} {x₁ x₂ : List Bool}
    (heq : bmTag π t₁ x₁ = bmTag π t₂ x₂) :
    t₁ = t₂ ∧ x₁ = x₂ := by
  have hlen_eq : x₁.length = x₂.length := by
    have h := congrArg List.length heq
    rw [length_bmTag hlen, length_bmTag hlen] at h
    omega
  set n := x₁.length
  set k := n / 2
  have hk2 : x₂.length / 2 = k := by rw [← hlen_eq]
  have hs1_len : (π (π (x₁.take k))).length = k := by rw [hlen, hlen, List.length_take]; omega
  have hs2_len : (π (π (x₂.take k))).length = k := by rw [hlen, hlen, List.length_take]; omega
  have hr1_len : ((x₁.drop k).take k).length = k := by
    rw [List.length_take, List.length_drop]; omega
  have hr2_len : ((x₂.drop k).take k).length = k := by
    rw [List.length_take, List.length_drop]; omega
  have he1_len : (x₁.drop (2 * k)).length = n - 2 * k := by rw [List.length_drop]
  have he2_len : (x₂.drop (2 * k)).length = n - 2 * k := by rw [List.length_drop, ← hlen_eq]
  dsimp only [bmTag] at heq
  rw [hk2] at heq
  change π (π (x₁.take k)) ++ (x₁.drop k).take k ++ x₁.drop (2 * k) ++
      [xor (bitInnerProd (π (x₁.take k)) ((x₁.drop k).take k)) t₁.1,
       xor (bitInnerProd (x₁.take k) ((x₁.drop k).take k)) t₁.2] =
    π (π (x₂.take k)) ++ (x₂.drop k).take k ++ x₂.drop (2 * k) ++
      [xor (bitInnerProd (π (x₂.take k)) ((x₂.drop k).take k)) t₂.1,
       xor (bitInnerProd (x₂.take k) ((x₂.drop k).take k)) t₂.2] at heq
  have hpref_len : (π (π (x₁.take k)) ++ (x₁.drop k).take k ++ x₁.drop (2 * k)).length =
      (π (π (x₂.take k)) ++ (x₂.drop k).take k ++ x₂.drop (2 * k)).length := by
    simp [hs1_len, hs2_len, hr1_len, hr2_len, he1_len, he2_len]
  have ⟨hpref, hbits⟩ := List.append_inj heq hpref_len
  have hsr_len : (π (π (x₁.take k)) ++ (x₁.drop k).take k).length =
      (π (π (x₂.take k)) ++ (x₂.drop k).take k).length := by
    simp [hs1_len, hs2_len, hr1_len, hr2_len]
  have ⟨hsr, hextra⟩ := List.append_inj hpref hsr_len
  have ⟨hs_pi, hr⟩ := List.append_inj hsr (hs1_len.trans hs2_len.symm)
  have hs : x₁.take k = x₂.take k := hbij.1 (hbij.1 hs_pi)
  have hx_eq : x₁ = x₂ := by
    have hdecomp (x : List Bool) :
        x = x.take k ++ (x.drop k).take k ++ x.drop (2 * k) := by
      rw [List.append_assoc, show 2 * k = k + k by omega, ← List.drop_drop,
        List.take_append_drop, List.take_append_drop]
    rw [hdecomp x₁, hdecomp x₂, hs, hr, hextra]
  subst hx_eq
  simp only [List.cons.injEq, and_true] at hbits
  exact ⟨Prod.ext (by rcases t₁ with ⟨a, b⟩; rcases t₂ with ⟨c, d⟩; simp_all)
    (by rcases t₁ with ⟨a, b⟩; rcases t₂ with ⟨c, d⟩; simp_all), rfl⟩

end Papers.arxiv_1001_0117
