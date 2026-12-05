module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navin Goyal and Michael Saks, "Rounds vs.
   Queries Tradeoff in Noisy Computation", toc-v006a006, DOI:
   https://doi.org/10.4086/toc.2010.v006a006. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v006a006.WhpReduction
import CslibFrontier.Probability.PMF.Chebyshev
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Round Elimination Lemma for `WHP_n^U` (Lemma 4.4)

This module formalizes **Lemma 4.4** of Goyal and Saks (*Rounds vs. Queries Tradeoff in Noisy
Computation*, Theory of Computing 6(6), 2010, doi:10.4086/toc.2010.v006a006):

* `lemma_4_4_round_elimination_ge` and `lemma_4_4_round_elimination`: single-round elimination
  inequality `whpErr ε n' (r - 1) Q * (1 - 5 / θ) ≤ whpErr ε n r Q`, proved via augmented round-1
  likelihood symmetry, cyclic-shift subtree restriction (`sum_err_ge_min_whpErr`), and Chebyshev's
  inequality.

## Main results

* `Papers.toc_v006a006.lemma_4_4_round_elimination_ge`: non-strict dominance form of Lemma 4.4.
* `Papers.toc_v006a006.lemma_4_4_round_elimination`: Lemma 4.4.
-/

public section

namespace Papers.toc_v006a006

open Cslib.Probability.PMF
open scoped ENNReal

/-! ### Elementary Exponential and Product Helpers -/

private theorem two_lt_three_mul_log_two : (2 : ℝ) < 3 * Real.log 2 := by
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : Real.exp 2 < 8 := by
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hlog : (2 : ℝ) < Real.log 8 := by
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) he2
  have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [this, Real.log_pow]; norm_num
  linarith

private theorem four_theta_cube_le_two_pow_three_theta {θ : ℝ} (hθ : 10 ≤ θ) :
    4 * θ ^ 3 ≤ (9 / 10 : ℝ) * (2 : ℝ) ^ (3 * θ) := by
  have hlog := two_lt_three_mul_log_two
  have hexp_ge : Real.exp (2 * θ) ≤ (2 : ℝ) ^ (3 * θ) := by
    rw [Real.rpow_def_of_pos two_pos]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have htaylor : (2 * θ) ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp (2 * θ) :=
    Real.pow_div_factorial_le_exp (2 * θ) (by linarith) 4
  have hfact : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfact] at htaylor
  have hpoly : 4 * θ ^ 3 ≤ (9 / 10 : ℝ) * ((2 * θ) ^ 4 / 24) := by
    have hθ_nn : 0 ≤ θ ^ 3 := by positivity
    nlinarith
  linarith

private theorem prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hga : 0 ≤ g a := le_trans (hf a (Finset.mem_insert_self a s))
      (hfg a (Finset.mem_insert_self a s))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hfs hga

private theorem fiber_orderIso_symm_val_inj {q_root m : ℕ} {qs : Fin q_root → Fin m}
    {i₁ i₂ : Fin m} {u₁ u₂ : Fin q_root} (h1 : qs u₁ = i₁) (h2 : qs u₂ = i₂) (hi : i₁ = i₂)
    (hval : ((Finset.univ.filter fun u' : Fin q_root => qs u' = i₁).orderIsoOfFin rfl |>.symm
      ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, h1⟩⟩).val =
      ((Finset.univ.filter fun u' : Fin q_root => qs u' = i₂).orderIsoOfFin rfl |>.symm
      ⟨u₂, Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, h2⟩⟩).val) : u₁ = u₂ := by
  subst hi
  have hsub := ((Finset.univ.filter fun u' : Fin q_root =>
    qs u' = i₁).orderIsoOfFin rfl).symm.injective (Fin.ext hval)
  exact congrArg Subtype.val hsub

/-! ### Factored Sub-Lemmas for Lemma 4.4 -/

/-- Balance algebra: when both `s₁` and `s₂` lie in `[w(1 - 1/θ), w(1 + 1/θ)]`, we have
`(1 - 2/θ) * (s₁ + s₂) ≤ 2 * min(s₁, s₂)`. -/
private theorem balance_min_bound {θ w : ℝ} (hθ : 10 ≤ θ) (hw : 0 ≤ w) {s₁ s₂ : ℕ}
    (hs₁_lo : w * (1 - 1 / θ) ≤ (s₁ : ℝ)) (hs₁_hi : (s₁ : ℝ) ≤ w * (1 + 1 / θ))
    (hs₂_lo : w * (1 - 1 / θ) ≤ (s₂ : ℝ)) (hs₂_hi : (s₂ : ℝ) ≤ w * (1 + 1 / θ)) :
    (1 - 2 / θ) * ((s₁ + s₂ : ℕ) : ℝ) ≤ 2 * (min s₁ s₂ : ℝ) := by
  have h12θ : 0 ≤ 1 - 2 / θ := by
    have : 2 / θ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hmid : (1 - 2 / θ) * (w * (1 + 1 / θ)) ≤ (1 + 2 / θ) * (w * (1 - 1 / θ)) := by
    have hEq : (1 + 2 / θ) * (w * (1 - 1 / θ)) -
        (1 - 2 / θ) * (w * (1 + 1 / θ)) = (2 / θ) * w := by ring
    have : 0 ≤ (2 / θ) * w := by positivity
    linarith
  rcases le_total s₁ s₂ with hle | hle
  · rw [min_eq_left (Nat.cast_le.mpr hle)]
    push_cast
    have hA := mul_le_mul_of_nonneg_left hs₁_lo (by positivity : 0 ≤ 1 + 2 / θ)
    have hB := mul_le_mul_of_nonneg_left hs₂_hi h12θ
    linarith
  · rw [min_eq_right (Nat.cast_le.mpr hle)]
    push_cast
    have hA := mul_le_mul_of_nonneg_left hs₂_lo (by positivity : 0 ≤ 1 + 2 / θ)
    have hB := mul_le_mul_of_nonneg_left hs₁_hi h12θ
    linarith

/-- Chebyshev concentration bound for the count of coordinates in `H'` sharing the same
augmented round-1 ones-count as a fixed coordinate `k : A`. -/
private theorem cheb_half_bound {ε θ : ℝ} (hθ : 10 ≤ θ) {n n_rem m : ℕ}
    (A : Finset (Fin (2 * n))) (H' : Finset A) (hH'_card : H'.card = n_rem) (k : A)
    (pProb : ℕ → ℝ)
    (hpProb_def : ∀ t_val, pProb t_val =
      ∑ v : Fin m → Bool,
        if (Finset.univ.filter fun j : Fin m => v j = true).card = t_val then
          (randomDist (Fin m) ε v).toReal
        else 0)
    (hp_nonneg : ∀ t_val, 0 ≤ pProb t_val) (hp_le_one : ∀ t_val, pProb t_val ≤ 1)
    (hw_lower : ∀ t_val ≤ m, 4 * θ ^ 3 ≤ (n_rem : ℝ) * pProb t_val) :
    let pA : A → PMF (Fin m → Bool) := fun i =>
      pi fun _ : Fin m => bitPMF (whpInput n k.1 i.1) ε
    let cntA : (A → (Fin m → Bool)) → A → ℕ := fun f i =>
      (Finset.univ.filter fun j : Fin m => f i j = true).card
    (∑ f : A → (Fin m → Bool), (pi pA f).toReal *
      if (n_rem : ℝ) * pProb (cntA f k) / θ <
          |(((H'.filter fun i => cntA f i = cntA f k).card : ℝ) -
            (n_rem : ℝ) * pProb (cntA f k))|
      then (1 : ℝ) else 0) ≤ 1 / θ := by
  classical
  intro pA cntA
  rw [← pi_bind_update pA k, sum_bind_mul]
  refine sum_mul_le (pA k) _ (1 / θ) fun v => ?_
  let t_val := (Finset.univ.filter fun j : Fin m => v j = true).card
  let w := (n_rem : ℝ) * pProb t_val
  have ht_le : t_val ≤ m := by
    calc t_val ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
      _ = m := by simp
  have hw_ge : 4 * θ ^ 3 ≤ w := hw_lower t_val ht_le
  have hw_pos : 0 < w := lt_of_lt_of_le (by positivity) hw_ge
  let μv : PMF (A → (Fin m → Bool)) := pi (Function.update pA k (PMF.pure v))
  let H_rest : Finset A := H'.erase k
  let ind : (Fin m → Bool) → ℝ := fun u =>
    if (Finset.univ.filter fun j : Fin m => u j = true).card = t_val then 1 else 0
  have hpi_rest : ∀ i ∈ H_rest, Function.update pA k (PMF.pure v) i = randomDist (Fin m) ε := by
    intro i hi
    have hne : i ≠ k := (Finset.mem_erase.mp hi).1
    rw [Function.update_of_ne hne]
    have hne_val : i.1 ≠ k.1 := fun h => hne (Subtype.ext h)
    have hrand : randomDist (Fin m) ε = pi (fun _ : Fin m => bernoulliPMF ε) := by
      ext u; rw [randomDist_apply, pi_apply]
    rw [hrand]
    dsimp only [pA]
    congr 1; funext _
    have hwf : whpInput n k.1 i.1 = false := whpInput_ne hne_val
    rw [hwf, bitPMF_false]
  have hind_mean : ∀ i ∈ H_rest,
      ∑ u : Fin m → Bool, (Function.update pA k (PMF.pure v) i u).toReal * ind u =
        pProb t_val := fun i hi => by
    rw [hpi_rest i hi, hpProb_def t_val]
    refine Finset.sum_congr rfl fun u _ => by dsimp only [ind]; split_ifs <;> ring
  have hind_var : ∀ i ∈ H_rest,
      ∑ u : Fin m → Bool,
        (Function.update pA k (PMF.pure v) i u).toReal * (ind u - pProb t_val) ^ 2 ≤
        pProb t_val := fun i hi => by
    have hts := (Function.update pA k (PMF.pure v) i).tsum_coe
    rw [tsum_fintype] at hts
    have hsum1 : ∑ u : Fin m → Bool, (Function.update pA k (PMF.pure v) i u).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun u _ => PMF.apply_ne_top _ _), hts, ENNReal.toReal_one]
    have hsq : ∀ u, (ind u - pProb t_val) ^ 2 =
        ind u * (1 - 2 * pProb t_val) + (pProb t_val) ^ 2 := fun u => by
      dsimp only [ind]; split_ifs <;> ring
    simp_rw [hsq, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul,
      hind_mean i hi, hsum1, one_mul]
    nlinarith [hp_nonneg t_val]
  have hvar_Z :
      (∑ f : A → (Fin m → Bool), (μv f).toReal *
        ((∑ i ∈ H_rest, ind (f i)) - (H_rest.card : ℝ) * pProb t_val) ^ 2) ≤ w := by
    have hrew : ∀ f : A → (Fin m → Bool),
        (∑ i ∈ H_rest, ind (f i)) - (H_rest.card : ℝ) * pProb t_val =
          ∑ i ∈ H_rest, (ind (f i) - pProb t_val) := fun f => by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    simp_rw [hrew]
    rw [sum_pi_sq_sum_sub (Function.update pA k (PMF.pure v)) H_rest (fun _ => ind)
      (fun _ => pProb t_val) hind_mean]
    calc ∑ i ∈ H_rest, ∑ u : Fin m → Bool,
            (Function.update pA k (PMF.pure v) i u).toReal * (ind u - pProb t_val) ^ 2
        ≤ ∑ _i ∈ H_rest, pProb t_val := Finset.sum_le_sum hind_var
      _ = (H_rest.card : ℝ) * pProb t_val := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ w := by
          refine mul_le_mul_of_nonneg_right ?_ (hp_nonneg t_val)
          have hle : H_rest.card ≤ H'.card := Finset.card_erase_le
          rw [hH'_card] at hle; exact_mod_cast hle
  have hc_pos : 0 < w / (2 * θ) := by positivity
  have hsub_ev : ∀ f : A → (Fin m → Bool),
      (μv f).toReal *
        (if (n_rem : ℝ) * pProb (cntA f k) / θ <
            |(((H'.filter fun i => cntA f i = cntA f k).card : ℝ) -
              (n_rem : ℝ) * pProb (cntA f k))|
         then (1 : ℝ) else 0) ≤
      (μv f).toReal *
        (if w / (2 * θ) ≤
            |(∑ i ∈ H_rest, ind (f i)) - (H_rest.card : ℝ) * pProb t_val|
         then (1 : ℝ) else 0) := by
    intro f
    by_cases hfk : f k = v
    · have hck : cntA f k = t_val := by simp [cntA, t_val, hfk]
      rw [hck]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        have hsum_rest : ∑ i ∈ H_rest, ind (f i) =
            ((H_rest.filter fun i => cntA f i = t_val).card : ℝ) := by
          simp only [ind, cntA, Finset.sum_boole]
        have hdiff_le1 :
            |(((H'.filter fun i => cntA f i = t_val).card : ℝ) - w) -
              ((∑ i ∈ H_rest, ind (f i)) - (H_rest.card : ℝ) * pProb t_val)| ≤ 1 := by
          rw [hsum_rest]
          by_cases hkH : k ∈ H'
          · have hcard_er : (H_rest.card : ℝ) = (n_rem : ℝ) - 1 := by
              have h1' : H_rest.card + 1 = H'.card := Finset.card_erase_add_one hkH
              rw [hH'_card] at h1'
              have : (H_rest.card : ℝ) + 1 = (n_rem : ℝ) := by exact_mod_cast h1'
              linarith
            have hfilt_eq : (H'.filter fun i => cntA f i = t_val).card =
                (H_rest.filter fun i => cntA f i = t_val).card + 1 := by
              have : H'.filter (fun i => cntA f i = t_val) =
                  insert k (H_rest.filter fun i => cntA f i = t_val) := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_insert, H_rest, Finset.mem_erase]
                by_cases hik : i = k
                · subst hik; simp [hkH, hck]
                · simp [hik]
              rw [this, Finset.card_insert_of_notMem]; simp [H_rest]
            rw [hfilt_eq, Nat.cast_add, Nat.cast_one, hcard_er]
            have heq : (((H_rest.filter fun i => cntA f i = t_val).card : ℝ) + 1 - w) -
                (((H_rest.filter fun i => cntA f i = t_val).card : ℝ) -
                  ((n_rem : ℝ) - 1) * pProb t_val) = 1 - pProb t_val := by
              simp only [w]; ring
            rw [heq, abs_le]
            constructor <;> linarith [hp_nonneg t_val, hp_le_one t_val]
          · have hH_eq : H_rest = H' := Finset.erase_eq_of_notMem hkH
            rw [hH_eq, hH'_card]; simp only [w, sub_self, abs_zero]; norm_num
        have htri := abs_sub_abs_le_abs_sub
          (((H'.filter fun i => cntA f i = t_val).card : ℝ) - w)
          ((∑ i ∈ H_rest, ind (f i)) - (H_rest.card : ℝ) * pProb t_val)
        have h1_le : (1 : ℝ) ≤ w / (2 * θ) := by
          rw [le_div_iff₀ (by positivity)]
          have hθ2 : (100 : ℝ) ≤ θ ^ 2 := by nlinarith
          have hθ3 : 100 * θ ≤ θ ^ 3 := by nlinarith
          linarith
        have hhalf : (n_rem : ℝ) * pProb t_val / θ = 2 * ((n_rem : ℝ) * pProb t_val / (2 * θ)) := by
          ring
        dsimp only [w] at h1 htri hdiff_le1 h1_le ⊢
        linarith
      · exact zero_le_one
      · exact le_rfl
    · have hzero : μv f = 0 := by
        rw [pi_apply]
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        simp [Function.update_self, PMF.pure_apply, hfk]
      simp [hzero]
  have hcheb := sum_mul_ite_le_sum_mul_sq_div μv (fun f => ∑ i ∈ H_rest, ind (f i))
    ((H_rest.card : ℝ) * pProb t_val) hc_pos
    (fun f => w / (2 * θ) ≤ |(∑ i ∈ H_rest, ind (f i)) - (H_rest.card : ℝ) * pProb t_val|)
    (fun _ hf => hf)
  calc _ ≤ ∑ f : A → (Fin m → Bool), (μv f).toReal *
          if w / (2 * θ) ≤
              |(∑ i ∈ H_rest, ind (f i)) - (H_rest.card : ℝ) * pProb t_val|
          then (1 : ℝ) else 0 := Finset.sum_le_sum fun f _ => hsub_ev f
    _ ≤ (∑ f : A → (Fin m → Bool), (μv f).toReal *
          ((∑ i ∈ H_rest, ind (f i)) - (H_rest.card : ℝ) * pProb t_val) ^ 2) /
        (w / (2 * θ)) ^ 2 := hcheb
    _ ≤ w / (w / (2 * θ)) ^ 2 := div_le_div_of_nonneg_right hvar_Z (sq_nonneg _)
    _ ≤ 1 / θ := by
        have hsimp : w / (w / (2 * θ)) ^ 2 = 4 * θ ^ 2 / w := by
          field_simp [hw_pos.ne', (by linarith : θ ≠ 0)]
          ring
        rw [hsimp, div_le_div_iff₀ hw_pos (by linarith)]
        nlinarith

/-- Final algebraic step combining `(1 - 2/θ)^2 * (1 - 1/θ) ≥ 1 - 5/θ` with the error sum. -/
private theorem round_elim_final_step {θ whpVal totErr : ℝ} {n b_sz : ℕ}
    (hθ : 10 ≤ θ) (hn : 0 < n) (hb_lt : b_sz < n) (hb_le : (b_sz : ℝ) ≤ (n : ℝ) / θ)
    (hwhp_nn : 0 ≤ whpVal)
    (hsum : (1 - 2 / θ) * whpVal * (2 * ((n - b_sz : ℕ) : ℝ) * (1 - 2 / θ)) ≤ totErr) :
    whpVal * (1 - 5 / θ) ≤ totErr / (2 * n : ℝ) := by
  have hnb_ge : (n : ℝ) * (1 - 1 / θ) ≤ ((n - b_sz : ℕ) : ℝ) := by
    rw [Nat.cast_sub hb_lt.le]
    have : (n : ℝ) * (1 - 1 / θ) = (n : ℝ) - (n : ℝ) / θ := by ring
    linarith
  have hfac_alg : 1 - 5 / θ ≤ (1 - 2 / θ) ^ 2 * (1 - 1 / θ) := by
    have hdiff : (1 - 2 / θ) ^ 2 * (1 - 1 / θ) - (1 - 5 / θ) = (8 * θ - 4) / θ ^ 3 := by
      field_simp [(by linarith : θ ≠ 0)]; ring
    have hpos : 0 ≤ (8 * θ - 4) / θ ^ 3 := div_nonneg (by linarith) (by positivity)
    linarith
  have h2n_pos : (0 : ℝ) < (2 * n : ℝ) := by positivity
  rw [le_div_iff₀ h2n_pos]
  calc whpVal * (1 - 5 / θ) * (2 * (n : ℝ))
      ≤ whpVal * ((1 - 2 / θ) ^ 2 * (1 - 1 / θ)) * (2 * (n : ℝ)) := by
        have : 0 ≤ whpVal * (2 * (n : ℝ)) := by positivity
        nlinarith
    _ = (1 - 2 / θ) ^ 2 * whpVal * (2 * ((n : ℝ) * (1 - 1 / θ))) := by ring
    _ ≤ (1 - 2 / θ) ^ 2 * whpVal * (2 * ((n - b_sz : ℕ) : ℝ)) := by
        have : 0 ≤ (1 - 2 / θ) ^ 2 * whpVal := by positivity
        nlinarith
    _ = (1 - 2 / θ) * whpVal * (2 * ((n - b_sz : ℕ) : ℝ) * (1 - 2 / θ)) := by ring
    _ ≤ totErr := hsum

/-- Likelihood ratio formula on augmented round-1 queries: `(ν k ω).toReal` depends on `k ∈ A`
solely through the count of `true` replies among the `m` augmented queries to `k`. -/
private theorem aug_likelihood_ratio {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    {n m : ℕ} {U : Type} [Fintype U] (A : Finset (Fin (2 * n)))
    (coordOf : (U ⊕ (A × Fin m)) → Fin (2 * n))
    (h_inl : ∀ u : U, coordOf (.inl u) ∉ A) (h_inr : ∀ p : A × Fin m, coordOf (.inr p) = p.1.1)
    (k : A) (ω : (U ⊕ (A × Fin m)) → Bool) :
    ((pi fun s : U ⊕ (A × Fin m) => bitPMF (whpInput n k.1 (coordOf s)) ε) ω).toReal =
      (randomDist (U ⊕ (A × Fin m)) ε ω).toReal *
        ((1 - ε) / ε) ^ (Finset.univ.filter fun j : Fin m => ω (.inr (k, j)) = true).card *
        (ε / (1 - ε)) ^
          (m - (Finset.univ.filter fun j : Fin m => ω (.inr (k, j)) = true).card) := by
  classical
  let t_val := (Finset.univ.filter fun j : Fin m => ω (.inr (k, j)) = true).card
  change ((pi fun s => bitPMF (whpInput n k.1 (coordOf s)) ε) ω).toReal =
    (randomDist (U ⊕ (A × Fin m)) ε ω).toReal *
      ((1 - ε) / ε) ^ t_val * (ε / (1 - ε)) ^ (m - t_val)
  have hε1 : ε ≤ 1 := by linarith
  have h1mε : 0 < 1 - ε := by linarith
  simp only [randomDist_apply, pi_apply, ENNReal.toReal_prod]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s => coordOf s = k.1),
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s => coordOf s = k.1)]
  have hrest :
      (∏ s ∈ Finset.univ.filter (fun s => ¬ coordOf s = k.1),
        (bitPMF (whpInput n k.1 (coordOf s)) ε (ω s)).toReal) =
      ∏ s ∈ Finset.univ.filter (fun s => ¬ coordOf s = k.1),
        (bernoulliPMF ε (ω s)).toReal := by
    refine Finset.prod_congr rfl fun s hs => ?_
    have hne : coordOf s ≠ k.1 := (Finset.mem_filter.mp hs).2
    have hwf : whpInput n k.1 (coordOf s) = false := whpInput_ne hne
    rw [hwf, bitPMF_false]
  have hK_bij : ∀ g : Bool → ℝ,
      (∏ s ∈ Finset.univ.filter (fun s => coordOf s = k.1), g (ω s)) =
        ∏ j : Fin m, g (ω (.inr (k, j))) := by
    intro g
    symm
    refine Finset.prod_bij (fun j _ => Sum.inr (k, j))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_inr (k, j)⟩)
      (fun j₁ _ j₂ _ h => (Prod.mk.inj (Sum.inr.inj h)).2) ?_ (fun _ _ => rfl)
    intro s hs
    have hcs : coordOf s = k.1 := (Finset.mem_filter.mp hs).2
    cases s with
    | inl u =>
      exact absurd (hcs.symm ▸ k.2) (h_inl u)
    | inr p =>
      rw [h_inr p] at hcs
      have hp : p.1 = k := Subtype.ext hcs
      refine ⟨p.2, Finset.mem_univ _, ?_⟩
      cases p; dsimp only at hp; subst hp; rfl
  have hcard_neg : (Finset.univ.filter (fun j : Fin m => ¬ ω (.inr (k, j)) = true)).card =
      m - t_val := by
    have htot := card_filter_add_card_filter_not (fun j : Fin m => ω (.inr (k, j)) = true)
    simp only [Fintype.card_fin] at htot
    dsimp only [t_val]
    omega
  have hK_true :
      (∏ s ∈ Finset.univ.filter (fun s => coordOf s = k.1),
        (bitPMF (whpInput n k.1 (coordOf s)) ε (ω s)).toReal) =
      (1 - ε) ^ t_val * ε ^ (m - t_val) := by
    have h1 : (∏ s ∈ Finset.univ.filter (fun s => coordOf s = k.1),
        (bitPMF (whpInput n k.1 (coordOf s)) ε (ω s)).toReal) =
        ∏ s ∈ Finset.univ.filter (fun s => coordOf s = k.1),
          (bitPMF true ε (ω s)).toReal := by
      refine Finset.prod_congr rfl fun s hs => ?_
      have heq : coordOf s = k.1 := (Finset.mem_filter.mp hs).2
      rw [heq, whpInput_self]
    rw [h1, hK_bij (fun b => (bitPMF true ε b).toReal),
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun j : Fin m => ω (.inr (k, j)) = true)]
    have hP1 : (∏ j ∈ Finset.univ.filter (fun j : Fin m => ω (.inr (k, j)) = true),
        (bitPMF true ε (ω (.inr (k, j)))).toReal) = (1 - ε) ^ t_val := by
      calc _ = ∏ _j ∈ Finset.univ.filter (fun j : Fin m => ω (.inr (k, j)) = true),
              (1 - ε) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            rw [(Finset.mem_filter.mp hj).2, bitPMF_true_apply_toReal hε0.le hε1]; rfl
        _ = (1 - ε) ^ t_val := by rw [Finset.prod_const]
    have hP2 : (∏ j ∈ Finset.univ.filter (fun j : Fin m => ¬ ω (.inr (k, j)) = true),
        (bitPMF true ε (ω (.inr (k, j)))).toReal) = ε ^ (m - t_val) := by
      calc _ = ∏ _j ∈ Finset.univ.filter (fun j : Fin m => ¬ ω (.inr (k, j)) = true), ε := by
            refine Finset.prod_congr rfl fun j hj => ?_
            have hf : ω (.inr (k, j)) = false :=
              Bool.eq_false_iff.mpr (Finset.mem_filter.mp hj).2
            rw [hf, bitPMF_true_apply_toReal hε0.le hε1]; rfl
        _ = ε ^ (m - t_val) := by rw [Finset.prod_const, hcard_neg]
    rw [hP1, hP2]
  have hK_false :
      (∏ s ∈ Finset.univ.filter (fun s => coordOf s = k.1),
        (bernoulliPMF ε (ω s)).toReal) =
      ε ^ t_val * (1 - ε) ^ (m - t_val) := by
    rw [hK_bij (fun b => (bernoulliPMF ε b).toReal),
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun j : Fin m => ω (.inr (k, j)) = true)]
    have hP1 : (∏ j ∈ Finset.univ.filter (fun j : Fin m => ω (.inr (k, j)) = true),
        (bernoulliPMF ε (ω (.inr (k, j)))).toReal) = ε ^ t_val := by
      calc _ = ∏ _j ∈ Finset.univ.filter (fun j : Fin m => ω (.inr (k, j)) = true), ε := by
            refine Finset.prod_congr rfl fun j hj => ?_
            rw [(Finset.mem_filter.mp hj).2, bernoulliPMF_apply_true hε0.le hε1]
        _ = ε ^ t_val := by rw [Finset.prod_const]
    have hP2 : (∏ j ∈ Finset.univ.filter (fun j : Fin m => ¬ ω (.inr (k, j)) = true),
        (bernoulliPMF ε (ω (.inr (k, j)))).toReal) = (1 - ε) ^ (m - t_val) := by
      calc _ = ∏ _j ∈ Finset.univ.filter (fun j : Fin m => ¬ ω (.inr (k, j)) = true),
              (1 - ε) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            have hf : ω (.inr (k, j)) = false :=
              Bool.eq_false_iff.mpr (Finset.mem_filter.mp hj).2
            rw [hf, bernoulliPMF_apply_false hε0.le hε1]
        _ = (1 - ε) ^ (m - t_val) := by rw [Finset.prod_const, hcard_neg]
    rw [hP1, hP2]
  rw [hrest, hK_true, hK_false]
  simp only [div_pow]
  field_simp [hε0.ne', h1mε.ne']

/-- Lower bound `ε^m ≤ Pr[Bin(m, ε) = t_val]` for every `t_val ≤ m`. -/
private theorem binom_prob_ge_pow {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    {m t_val : ℕ} (ht_le : t_val ≤ m) :
    ε ^ m ≤ ∑ v : Fin m → Bool,
      if (Finset.univ.filter fun j : Fin m => v j = true).card = t_val then
        (randomDist (Fin m) ε v).toReal
      else 0 := by
  classical
  let v₀ : Fin m → Bool := fun j => decide (j.val < t_val)
  have hv₀_card : (Finset.univ.filter fun j : Fin m => v₀ j = true).card = t_val := by
    have hbij : (Finset.univ.filter fun j : Fin m => v₀ j = true).card =
        (Finset.univ : Finset (Fin t_val)).card := by
      refine Finset.card_bij (fun j hj => ⟨j.val, by
          simpa [v₀] using (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := t_val)) h))
        (fun j _ => ⟨⟨j.val, by omega⟩, by simp [v₀], Fin.ext rfl⟩)
    simpa using hbij
  have hterm_le : (randomDist (Fin m) ε v₀).toReal ≤
      ∑ v : Fin m → Bool,
        if (Finset.univ.filter fun j : Fin m => v j = true).card = t_val then
          (randomDist (Fin m) ε v).toReal
        else 0 := by
    have := Finset.single_le_sum (f := fun v : Fin m → Bool =>
      if (Finset.univ.filter fun j : Fin m => v j = true).card = t_val then
        (randomDist (Fin m) ε v).toReal
      else 0)
      (fun v _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (Finset.mem_univ v₀)
    simpa [hv₀_card] using this
  have hmass : ε ^ m ≤ (randomDist (Fin m) ε v₀).toReal := by
    rw [randomDist_apply, ENNReal.toReal_prod]
    calc ε ^ m = ∏ _j : Fin m, ε := by simp
      _ ≤ ∏ j : Fin m, (bernoulliPMF ε (v₀ j)).toReal := by
          refine prod_le_prod_real Finset.univ _ _ (fun _ _ => hε0.le) fun j _ => ?_
          rw [bernoulliPMF_apply_toReal hε0.le (by linarith)]
          split_ifs <;> linarith
  exact le_trans hmass hterm_le

/-- Lower bound `4 θ^3 ≤ (n - b_sz) * pProb` from the dominance hypothesis. -/
private theorem wVal_ge_four_theta_cube {ε θ pVal : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (hθ : 10 ≤ θ) {n Q b_sz m : ℕ} (hn : 0 < n) (hQn : n ≤ Q)
    (hb_lt : b_sz < n) (hb_le : (b_sz : ℝ) ≤ (n : ℝ) / θ) (hm_le : (m : ℝ) ≤ θ * (Q : ℝ) / (n : ℝ))
    (hdom : (1 / ε) ^ (4 * θ * (Q : ℝ) / (n : ℝ)) ≤ (n : ℝ)) (hp_ge : ε ^ m ≤ pVal) :
    4 * θ ^ 3 ≤ ((n - b_sz : ℕ) : ℝ) * pVal := by
  have hsub_ge : (9 / 10 : ℝ) * (n : ℝ) ≤ ((n - b_sz : ℕ) : ℝ) := by
    rw [Nat.cast_sub hb_lt.le]
    have h1 : (n : ℝ) / θ ≤ (n : ℝ) / 10 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by norm_num) hθ
    linarith
  have hε_m_ge : ε ^ (θ * (Q : ℝ) / (n : ℝ)) ≤ ε ^ m := by
    rw [← Real.rpow_natCast ε m]
    exact Real.rpow_le_rpow_of_exponent_ge hε0 (by linarith) hm_le
  have h2pow : (2 : ℝ) ^ (3 * θ) ≤ (n : ℝ) * ε ^ (θ * (Q : ℝ) / (n : ℝ)) := by
    have hQn_r : (n : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQn
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hq_ge1 : (1 : ℝ) ≤ (Q : ℝ) / (n : ℝ) := (one_le_div hn_r).mpr hQn_r
    have hinv2 : (2 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
    have hpow_split : (1 / ε) ^ (4 * θ * (Q : ℝ) / (n : ℝ)) * ε ^ (θ * (Q : ℝ) / (n : ℝ)) =
        (1 / ε) ^ (3 * θ * (Q : ℝ) / (n : ℝ)) := by
      rw [one_div, Real.inv_rpow hε0.le, Real.inv_rpow hε0.le, ← Real.rpow_neg hε0.le,
        ← Real.rpow_neg hε0.le, ← Real.rpow_add hε0]
      congr 1; ring
    calc (2 : ℝ) ^ (3 * θ)
        ≤ (1 / ε) ^ (3 * θ) := Real.rpow_le_rpow (by norm_num) hinv2 (by linarith)
      _ ≤ (1 / ε) ^ (3 * θ * (Q : ℝ) / (n : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
          have : 3 * θ * (Q : ℝ) / (n : ℝ) = 3 * θ * ((Q : ℝ) / (n : ℝ)) := by ring
          rw [this]; nlinarith
      _ = (1 / ε) ^ (4 * θ * (Q : ℝ) / (n : ℝ)) * ε ^ (θ * (Q : ℝ) / (n : ℝ)) :=
          hpow_split.symm
      _ ≤ (n : ℝ) * ε ^ (θ * (Q : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hdom (Real.rpow_pos_of_pos hε0 _).le
  calc 4 * θ ^ 3
      ≤ (9 / 10 : ℝ) * (2 : ℝ) ^ (3 * θ) := four_theta_cube_le_two_pow_three_theta hθ
    _ ≤ (9 / 10 : ℝ) * ((n : ℝ) * ε ^ (θ * (Q : ℝ) / (n : ℝ))) := by linarith
    _ = ((9 / 10 : ℝ) * (n : ℝ)) * ε ^ (θ * (Q : ℝ) / (n : ℝ)) := by ring
    _ ≤ ((n - b_sz : ℕ) : ℝ) * ε ^ m :=
        mul_le_mul hsub_ge hε_m_ge (Real.rpow_pos_of_pos hε0 _).le (Nat.cast_nonneg _)
    _ ≤ ((n - b_sz : ℕ) : ℝ) * pVal :=
        mul_le_mul_of_nonneg_left hp_ge (Nat.cast_nonneg _)

/-! ### Lemma 4.4: Single-Round Elimination -/

/-- Strengthened version of **Lemma 4.4** allowing non-strict `n ≥ (1/ε)^(4θQ/n)` (used directly
by Lemma 4.5). -/
theorem lemma_4_4_round_elimination_ge {ε θ : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (hθ : 10 ≤ θ) {n n' Q r : ℕ} (hn : 0 < n) (hn' : 0 < n') (hr : 0 < r) (hQn : n ≤ Q)
    (hdom : (1 / ε) ^ (4 * θ * (Q : ℝ) / (n : ℝ)) ≤ (n : ℝ))
    (hn'_le : (n' : ℝ) ≤ (n : ℝ) * ε ^ (2 * θ * (Q : ℝ) / (n : ℝ))) :
    whpErr ε n' (r - 1) Q * (1 - 5 / θ) ≤ whpErr ε n r Q := by
  classical
  rw [le_whpErr_iff]
  intro t htR htQ
  cases t with
  | leaf b =>
    rw [detWhpErr_leaf ε hn b]
    have hhalf := whpErr_le_half ε hn' (r - 1) Q
    have hnn := whpErr_nonneg ε n' (r - 1) Q
    have hfac : 1 - 5 / θ ≤ 1 := by
      have : 0 < 5 / θ := by positivity
      linarith
    have hfac_nn : 0 ≤ 1 - 5 / θ := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    nlinarith
  | node q_root qs ch =>
    have hq_root_le : q_root ≤ Q := by
      rw [ParallelDecisionTree.queries_node] at htQ; omega
    have hchR : ∀ ans, (ch ans).rounds ≤ r - 1 := fun ans => by
      have := ParallelDecisionTree.le_rounds_of_child (m := q_root) (qs := qs) (ch := ch) ans
      omega
    have hchQ : ∀ ans, (ch ans).queries ≤ Q := fun ans => by
      have := ParallelDecisionTree.le_queries_of_child (m := q_root) (qs := qs) (ch := ch) ans
      omega
    let H₁ : Finset (Fin (2 * n)) := Finset.univ.filter fun i => i.val < n
    let H₂ : Finset (Fin (2 * n)) := Finset.univ.filter fun i => n ≤ i.val
    have hH₁_card : H₁.card = n := by
      have hbij : H₁.card = (Finset.univ : Finset (Fin n)).card := by
        refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := n)) h))
          (fun j _ => ⟨⟨j.val, by omega⟩, by simp [H₁], Fin.ext rfl⟩)
      simpa using hbij
    have hH₂_card : H₂.card = n := by
      have hbij : H₂.card = (Finset.univ : Finset (Fin n)).card := by
        refine Finset.card_bij (fun i hi => ⟨i.val - n, by
            have := (Finset.mem_filter.mp hi).2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            have hv := congrArg (Fin.val (n := n)) h
            dsimp only at hv
            exact Fin.ext (by omega))
          (fun j _ => ⟨⟨n + j.val, by omega⟩, by simp [H₂], Fin.ext (by dsimp only; omega)⟩)
      simpa using hbij
    let cnt : Fin (2 * n) → ℕ := fun i => (Finset.univ.filter fun u : Fin q_root => qs u = i).card
    have hsum_cnt : ∑ i : Fin (2 * n), cnt i = q_root := by
      have := Finset.card_eq_sum_card_fiberwise (f := qs) (s := Finset.univ)
        (t := (Finset.univ : Finset (Fin (2 * n)))) (fun _ _ => Finset.mem_univ _)
      simpa [cnt] using this.symm
    let b_sz : ℕ := Nat.floor ((n : ℝ) / θ)
    have hb_sz_le_r : (b_sz : ℝ) ≤ (n : ℝ) / θ := Nat.floor_le (by positivity)
    have hb_sz_lt : b_sz < n := by
      have h1 : (b_sz : ℝ) < (n : ℝ) := by
        have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hdiv : (n : ℝ) / θ < (n : ℝ) := by rw [div_lt_iff₀ (by linarith)]; nlinarith
        linarith
      exact_mod_cast h1
    obtain ⟨B₁, hB₁_sub, hB₁_card, hB₁_top⟩ := exists_top_subset H₁ cnt b_sz (by omega)
    obtain ⟨B₂, hB₂_sub, hB₂_card, hB₂_top⟩ := exists_top_subset H₂ cnt b_sz (by omega)
    let A₁ : Finset (Fin (2 * n)) := H₁ \ B₁
    let A₂ : Finset (Fin (2 * n)) := H₂ \ B₂
    let A : Finset (Fin (2 * n)) := A₁ ∪ A₂
    have hA₁_card : A₁.card = n - b_sz := by
      rw [Finset.card_sdiff_of_subset hB₁_sub, hH₁_card, hB₁_card]
    have hA₂_card : A₂.card = n - b_sz := by
      rw [Finset.card_sdiff_of_subset hB₂_sub, hH₂_card, hB₂_card]
    have hA_disj : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi₁).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi₂).1).2
      omega
    let m : ℕ := Nat.floor (θ * (Q : ℝ) / (n : ℝ))
    have hm_ge_10 : 10 ≤ m := by
      have hQn_r : (n : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQn
      have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hn_r]
      norm_num
      nlinarith
    have hm_le_r : (m : ℝ) ≤ θ * (Q : ℝ) / (n : ℝ) := Nat.floor_le (by positivity)
    have hcnt_le : ∀ i ∈ A, cnt i ≤ m := by
      intro i hi
      have hbound : ∀ (H B : Finset (Fin (2 * n))), B ⊆ H → B.card = b_sz →
          (∀ j ∈ H \ B, ∀ h ∈ B, cnt j ≤ cnt h) → i ∈ H \ B → cnt i ≤ m := by
        intro H B hBH hBc hBtop hi'
        have hiB : i ∉ B := (Finset.mem_sdiff.mp hi').2
        have hsum_le : (b_sz + 1) * cnt i ≤ q_root := by
          calc (b_sz + 1) * cnt i
              = cnt i + B.card * cnt i := by rw [hBc]; ring
            _ = cnt i + ∑ _h ∈ B, cnt i := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ cnt i + ∑ h ∈ B, cnt h :=
                Nat.add_le_add_left (Finset.sum_le_sum fun h hh => hBtop i hi' h hh) _
            _ = ∑ h ∈ insert i B, cnt h := (Finset.sum_insert hiB).symm
            _ ≤ ∑ h : Fin (2 * n), cnt h :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
            _ = q_root := hsum_cnt
        have hsum_r : ((b_sz : ℝ) + 1) * (cnt i : ℝ) ≤ (Q : ℝ) := by
          exact_mod_cast le_trans hsum_le hq_root_le
        have hlt_floor : (n : ℝ) / θ < (b_sz : ℝ) + 1 := Nat.lt_floor_add_one _
        have hcnt_le_r : (cnt i : ℝ) ≤ θ * (Q : ℝ) / (n : ℝ) := by
          have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          have h1 : ((n : ℝ) / θ) * (cnt i : ℝ) ≤ (Q : ℝ) := by
            have := mul_le_mul_of_nonneg_right hlt_floor.le (Nat.cast_nonneg (cnt i))
            linarith
          rw [le_div_iff₀ hn_r]
          have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ θ)
          have h3 : θ * ((n : ℝ) / θ * (cnt i : ℝ)) = (n : ℝ) * (cnt i : ℝ) := by field_simp
          linarith
        exact Nat.le_floor hcnt_le_r
      rcases Finset.mem_union.mp hi with hi₁ | hi₂
      · exact hbound H₁ B₁ hB₁_sub hB₁_card hB₁_top hi₁
      · exact hbound H₂ B₂ hB₂_sub hB₂_card hB₂_top hi₂
    let AugSite : Type := {u : Fin q_root // qs u ∉ A} ⊕ (A × Fin m)
    let coordOf : AugSite → Fin (2 * n)
      | .inl u => qs u.1
      | .inr p => p.1.1
    let embedRoot : Fin q_root ↪ AugSite :=
      { toFun := fun u =>
          if hu : qs u ∈ A then
            let U := Finset.univ.filter fun u' : Fin q_root => qs u' = qs u
            let eU : Fin (cnt (qs u)) ≃o U := U.orderIsoOfFin rfl
            let idx : Fin (cnt (qs u)) :=
              eU.symm ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩
            .inr (⟨qs u, hu⟩, Fin.castLE (hcnt_le (qs u) hu) idx)
          else .inl ⟨u, hu⟩
        inj' := fun u₁ u₂ heq => by
          dsimp only at heq
          by_cases h1 : qs u₁ ∈ A <;> by_cases h2 : qs u₂ ∈ A
          · simp only [h1, h2, dite_true] at heq
            have hp := Sum.inr.inj heq
            have hq : qs u₁ = qs u₂ := congrArg (fun p : A × Fin m => p.1.1) hp
            have hidx_val :
                ((Finset.univ.filter fun u' : Fin q_root => qs u' = qs u₁).orderIsoOfFin rfl
                  |>.symm ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, rfl⟩⟩).val =
                ((Finset.univ.filter fun u' : Fin q_root => qs u' = qs u₂).orderIsoOfFin rfl
                  |>.symm ⟨u₂, Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, rfl⟩⟩).val := by
              have := congrArg (fun p : A × Fin m => p.2.val) hp
              simpa using this
            exact fiber_orderIso_symm_val_inj rfl rfl hq hidx_val
          · simp only [h1, h2, dite_true, dite_false] at heq; cases heq
          · simp only [h1, h2, dite_true, dite_false] at heq; cases heq
          · simp only [h1, h2, dite_false] at heq
            exact congrArg Subtype.val (Sum.inl.inj heq) }
    have hcoord_emb : ∀ u : Fin q_root, coordOf (embedRoot u) = qs u := by
      intro u
      simp only [embedRoot, Function.Embedding.coeFn_mk]
      split_ifs <;> rfl
    let ansOf : (AugSite → Bool) → (Fin q_root → Bool) := fun ω u => ω (embedRoot u)
    let ν : Fin (2 * n) → PMF (AugSite → Bool) := fun k =>
      pi fun s : AugSite => bitPMF (whpInput n k (coordOf s)) ε
    let ν₀ : PMF (AugSite → Bool) := randomDist AugSite ε
    let errChild : (Fin q_root → Bool) → Fin (2 * n) → ℝ := fun ans k =>
      (((ch ans).evalRandom ε (whpInput n k)).toOuterMeasure {b | b ≠ whpTarget n k}).toReal
    have herr_eq_nu : ∀ k : Fin (2 * n),
        (((ParallelDecisionTree.node q_root qs ch).evalRandom ε (whpInput n k)).toOuterMeasure
          {b | b ≠ whpTarget n k}).toReal =
        ∑ ω : AugSite → Bool, (ν k ω).toReal * errChild (ansOf ω) k := by
      intro k
      have hmarg : (ν k).map ansOf =
          (randomDist (Fin q_root) ε).map (fun η u => xor (whpInput n k (qs u)) (η u)) := by
        have h1 : (ν k).map ansOf = pi fun u : Fin q_root => bitPMF (whpInput n k (qs u)) ε := by
          have := pi_map_comp_emb (fun s : AugSite => bitPMF (whpInput n k (coordOf s)) ε) embedRoot
          simpa only [ν, ansOf, hcoord_emb] using this
        have h2 : (randomDist (Fin q_root) ε).map (fun η u => xor (whpInput n k (qs u)) (η u)) =
            pi fun u : Fin q_root => bitPMF (whpInput n k (qs u)) ε := by
          have hrand : randomDist (Fin q_root) ε = pi (fun _ : Fin q_root => bernoulliPMF ε) := by
            ext v; rw [randomDist_apply, pi_apply]
          rw [hrand]
          exact (pi_map (fun _ : Fin q_root => bernoulliPMF ε)
            (fun u => xor (whpInput n k (qs u)))).symm
        rw [h1, h2]
      have hdist : (ParallelDecisionTree.node q_root qs ch).evalRandom ε (whpInput n k) =
          (ν k).bind (fun ω => (ch (ansOf ω)).evalRandom ε (whpInput n k)) := by
        rw [ParallelDecisionTree.evalRandom_node]
        have hcomp :
            ((randomDist (Fin q_root) ε).bind fun η =>
              (ch (fun u => xor (whpInput n k (qs u)) (η u))).evalRandom ε (whpInput n k)) =
            (((randomDist (Fin q_root) ε).map (fun η u => xor (whpInput n k (qs u)) (η u))).bind
              fun ans => (ch ans).evalRandom ε (whpInput n k)) := by
          rw [PMF.bind_map]; rfl
        rw [hcomp, ← hmarg, PMF.bind_map]; rfl
      rw [hdist, toOuterMeasure_bind_eq_tsum, tsum_fintype,
        ENNReal.toReal_sum (fun ω _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (toOuterMeasure_ne_top _ _))]
      refine Finset.sum_congr rfl fun ω _ => ENNReal.toReal_mul
    let onesCount : (AugSite → Bool) → A → ℕ := fun ω i =>
      (Finset.univ.filter fun j : Fin m => ω (.inr (i, j)) = true).card
    have hones_le : ∀ ω i, onesCount ω i ≤ m := fun ω i => by
      calc onesCount ω i ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
        _ = m := by simp
    let L : (AugSite → Bool) → ℕ → ℝ := fun ω t_val =>
      (ν₀ ω).toReal * ((1 - ε) / ε) ^ t_val * (ε / (1 - ε)) ^ (m - t_val)
    have hL_nonneg : ∀ ω t_val, 0 ≤ L ω t_val := fun ω t_val => by
      have h1mε : 0 < 1 - ε := by linarith
      unfold L
      exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (by positivity) _))
        (pow_nonneg (by positivity) _)
    have hlike : ∀ (k : A) (ω : AugSite → Bool),
        (ν k.1 ω).toReal = L ω (onesCount ω k) :=
      fun k ω => aug_likelihood_ratio hε0 hε_half A coordOf (fun u => u.2) (fun _ => rfl) k ω
    let pProb : ℕ → ℝ := fun t_val =>
      ∑ v : Fin m → Bool,
        if (Finset.univ.filter fun j : Fin m => v j = true).card = t_val then
          (randomDist (Fin m) ε v).toReal
        else 0
    have hp_ge : ∀ t_val ≤ m, ε ^ m ≤ pProb t_val :=
      fun _ ht_le => binom_prob_ge_pow hε0 hε_half ht_le
    have hp_le_one : ∀ t_val, pProb t_val ≤ 1 := by
      intro t_val
      have hts := (randomDist (Fin m) ε).tsum_coe
      rw [tsum_fintype] at hts
      calc pProb t_val
          ≤ ∑ v : Fin m → Bool, (randomDist (Fin m) ε v).toReal :=
            Finset.sum_le_sum fun v _ => by
              split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
        _ = 1 := by
            rw [← ENNReal.toReal_sum (fun v _ => PMF.apply_ne_top _ _), hts, ENNReal.toReal_one]
    have hp_nonneg : ∀ t_val, 0 ≤ pProb t_val := fun t_val =>
      Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    let wVal : ℕ → ℝ := fun t_val => ((n - b_sz : ℕ) : ℝ) * pProb t_val
    have hw_lower : ∀ t_val ≤ m, 4 * θ ^ 3 ≤ wVal t_val := fun t_val ht_le =>
      wVal_ge_four_theta_cube hε0 hε_half hθ hn hQn hb_sz_lt hb_sz_le_r hm_le_r hdom
        (hp_ge t_val ht_le)
    let A₁' : Finset A := Finset.univ.filter fun i : A => i.1 ∈ A₁
    let A₂' : Finset A := Finset.univ.filter fun i : A => i.1 ∈ A₂
    let S₁ : (AugSite → Bool) → ℕ → Finset A := fun ω t_val =>
      A₁'.filter fun i => onesCount ω i = t_val
    let S₂ : (AugSite → Bool) → ℕ → Finset A := fun ω t_val =>
      A₂'.filter fun i => onesCount ω i = t_val
    let BadF₁ : (AugSite → Bool) → ℕ → Prop := fun ω t_val =>
      wVal t_val / θ < |((S₁ ω t_val).card : ℝ) - wVal t_val|
    let BadF₂ : (AugSite → Bool) → ℕ → Prop := fun ω t_val =>
      wVal t_val / θ < |((S₂ ω t_val).card : ℝ) - wVal t_val|
    let BadF : (AugSite → Bool) → ℕ → Prop := fun ω t_val => BadF₁ ω t_val ∨ BadF₂ ω t_val
    have hgood_bound : ∀ (ω : AugSite → Bool) (t_val : ℕ), t_val ≤ m → ¬ BadF ω t_val →
        (1 - 2 / θ) * whpErr ε n' (r - 1) Q * (((S₁ ω t_val).card + (S₂ ω t_val).card : ℕ) : ℝ) ≤
          (∑ k ∈ S₁ ω t_val, errChild (ansOf ω) k.1) +
          (∑ k ∈ S₂ ω t_val, errChild (ansOf ω) k.1) := by
      intro ω t_val ht_le hnot
      have h1 : |((S₁ ω t_val).card : ℝ) - wVal t_val| ≤ wVal t_val / θ :=
        not_lt.mp fun h => hnot (Or.inl h)
      have h2 : |((S₂ ω t_val).card : ℝ) - wVal t_val| ≤ wVal t_val / θ :=
        not_lt.mp fun h => hnot (Or.inr h)
      have hw_sub : wVal t_val * (1 - 1 / θ) = wVal t_val - wVal t_val / θ := by ring
      have hw_add : wVal t_val * (1 + 1 / θ) = wVal t_val + wVal t_val / θ := by ring
      have hs₁_lo : wVal t_val * (1 - 1 / θ) ≤ ((S₁ ω t_val).card : ℝ) := by
        have := (abs_le.mp h1).1; linarith
      have hs₁_hi : ((S₁ ω t_val).card : ℝ) ≤ wVal t_val * (1 + 1 / θ) := by
        have := (abs_le.mp h1).2; linarith
      have hs₂_lo : wVal t_val * (1 - 1 / θ) ≤ ((S₂ ω t_val).card : ℝ) := by
        have := (abs_le.mp h2).1; linarith
      have hs₂_hi : ((S₂ ω t_val).card : ℝ) ≤ wVal t_val * (1 + 1 / θ) := by
        have := (abs_le.mp h2).2; linarith
      have hεm_small : ε ^ m ≤ (1 - 1 / θ) ^ 2 := by
        have hε_pow : ε ^ m ≤ (1 / 2 : ℝ) ^ 10 := by
          calc ε ^ m ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ hε0.le hε_half.le m
            _ ≤ (1 / 2 : ℝ) ^ 10 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_ge_10
        have h9 : (9 / 10 : ℝ) ≤ 1 - 1 / θ := by
          have : 1 / θ ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hθ
          linarith
        nlinarith
      have hn'_le_w : (n' : ℝ) ≤ wVal t_val * (1 - 1 / θ) := by
        have hsub : (n : ℝ) * (1 - 1 / θ) ≤ ((n - b_sz : ℕ) : ℝ) := by
          rw [Nat.cast_sub hb_sz_lt.le]
          have : (n : ℝ) * (1 - 1 / θ) = (n : ℝ) - (n : ℝ) / θ := by ring
          linarith
        have hε2m : ε ^ (2 * θ * (Q : ℝ) / (n : ℝ)) ≤ ε ^ m * ε ^ m := by
          rw [← pow_add, ← two_mul, ← Real.rpow_natCast ε (2 * m)]
          refine Real.rpow_le_rpow_of_exponent_ge hε0 (by linarith) ?_
          have h2eq : 2 * θ * (Q : ℝ) / (n : ℝ) = 2 * (θ * (Q : ℝ) / (n : ℝ)) := by ring
          rw [Nat.cast_mul, Nat.cast_ofNat, h2eq]
          linarith
        calc (n' : ℝ)
            ≤ (n : ℝ) * ε ^ (2 * θ * (Q : ℝ) / (n : ℝ)) := hn'_le
          _ ≤ (n : ℝ) * (ε ^ m * ε ^ m) := mul_le_mul_of_nonneg_left hε2m (Nat.cast_nonneg n)
          _ ≤ (n : ℝ) * ((1 - 1 / θ) ^ 2 * pProb t_val) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hεm_small (hp_ge t_val ht_le) (pow_nonneg hε0.le m) (sq_nonneg _))
                (Nat.cast_nonneg n)
          _ = ((n : ℝ) * (1 - 1 / θ)) * pProb t_val * (1 - 1 / θ) := by ring
          _ ≤ ((n - b_sz : ℕ) : ℝ) * pProb t_val * (1 - 1 / θ) := by
              have h1m : 0 ≤ 1 - 1 / θ := by
                have : 1 / θ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
                linarith
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hsub (hp_nonneg t_val)) h1m
      have hs₁_ge : n' ≤ (S₁ ω t_val).card := by exact_mod_cast le_trans hn'_le_w hs₁_lo
      have hs₂_ge : n' ≤ (S₂ ω t_val).card := by exact_mod_cast le_trans hn'_le_w hs₂_lo
      let U₁ : Finset (Fin (2 * n)) := (S₁ ω t_val).map ⟨Subtype.val, Subtype.val_injective⟩
      let U₂ : Finset (Fin (2 * n)) := (S₂ ω t_val).map ⟨Subtype.val, Subtype.val_injective⟩
      have hU₁_sub : ∀ i ∈ U₁, i.val < n := fun i hi => by
        rcases Finset.mem_map.mp hi with ⟨k, hk, rfl⟩
        exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2).1).2
      have hU₂_sub : ∀ i ∈ U₂, n ≤ i.val := fun i hi => by
        rcases Finset.mem_map.mp hi with ⟨k, hk, rfl⟩
        exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2).1).2
      have hcyc := sum_err_ge_min_whpErr (ε := ε) hn' (ch (ansOf ω)) (hchR (ansOf ω))
        (hchQ (ansOf ω)) U₁ U₂ hU₁_sub hU₂_sub (by simp [U₁, hs₁_ge]) (by simp [U₂, hs₂_ge])
      simp only [U₁, U₂, Finset.card_map, Finset.sum_map, Function.Embedding.coeFn_mk] at hcyc
      have hbal := balance_min_bound hθ (mul_nonneg (Nat.cast_nonneg _) (hp_nonneg t_val))
        hs₁_lo hs₁_hi hs₂_lo hs₂_hi
      have hwhp_nn := whpErr_nonneg ε n' (r - 1) Q
      calc (1 - 2 / θ) * whpErr ε n' (r - 1) Q *
              (((S₁ ω t_val).card + (S₂ ω t_val).card : ℕ) : ℝ)
          = ((1 - 2 / θ) * (((S₁ ω t_val).card + (S₂ ω t_val).card : ℕ) : ℝ)) *
              whpErr ε n' (r - 1) Q := by ring
        _ ≤ (2 * (min (S₁ ω t_val).card (S₂ ω t_val).card : ℝ)) * whpErr ε n' (r - 1) Q :=
            mul_le_mul_of_nonneg_right hbal hwhp_nn
        _ ≤ _ := by simpa only [mul_assoc, errChild] using hcyc
    have hcheb_half : ∀ (H' : Finset A), H'.card = n - b_sz → ∀ (k : A),
        (∑ ω : AugSite → Bool, (ν k.1 ω).toReal *
          if wVal (onesCount ω k) / θ <
              |(((H'.filter fun i => onesCount ω i = onesCount ω k).card : ℝ) -
                wVal (onesCount ω k))|
          then (1 : ℝ) else 0) ≤ 1 / θ := by
      intro H' hH'_card k
      let projA : (AugSite → Bool) → (A → (Fin m → Bool)) := fun ω i j => ω (.inr (i, j))
      let pA : A → PMF (Fin m → Bool) := fun i =>
        pi fun _ : Fin m => bitPMF (whpInput n k.1 i.1) ε
      have hproj_eq : (ν k.1).map projA = pi pA := by
        let emb : (A × Fin m) ↪ AugSite := ⟨Sum.inr, Sum.inr_injective⟩
        have h1 := pi_map_comp_emb (fun s : AugSite => bitPMF (whpInput n k.1 (coordOf s)) ε) emb
        ext f
        have hcurry : (ν k.1).map projA =
            ((ν k.1).map (fun ω p => ω (emb p))).map Function.curry := by
          rw [PMF.map_comp]; rfl
        rw [hcurry, h1, PMF.map_apply, tsum_fintype, pi_apply]
        simp_rw [pi_apply]
        rw [Finset.sum_eq_single (Function.uncurry f)]
        · simp only [Function.curry_uncurry, ite_true]
          rw [Fintype.prod_prod_type]; rfl
        · intro g _ hne
          exact ite_eq_right (fun h => hne (by rw [h]; rfl))
        · intro h; exact absurd (Finset.mem_univ _) h
      let cntA : (A → (Fin m → Bool)) → A → ℕ := fun f i =>
        (Finset.univ.filter fun j : Fin m => f i j = true).card
      have hsum_A :
          (∑ ω : AugSite → Bool, (ν k.1 ω).toReal *
            if wVal (onesCount ω k) / θ <
                |(((H'.filter fun i => onesCount ω i = onesCount ω k).card : ℝ) -
                  wVal (onesCount ω k))|
            then (1 : ℝ) else 0) =
          ∑ f : A → (Fin m → Bool), (pi pA f).toReal *
            if wVal (cntA f k) / θ <
                |(((H'.filter fun i => cntA f i = cntA f k).card : ℝ) -
                  wVal (cntA f k))|
            then (1 : ℝ) else 0 := by
        rw [← hproj_eq, sum_map_mul]
      rw [hsum_A]
      exact cheb_half_bound hθ A H' hH'_card k pProb (fun _ => rfl) hp_nonneg hp_le_one hw_lower
    have hA₁'_card : A₁'.card = n - b_sz := by
      have hbij : A₁'.card = A₁.card := by
        refine Finset.card_bij (fun i _ => i.1) (fun i hi => (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun x hx => ⟨⟨x, Finset.mem_union_left A₂ hx⟩, by simp [A₁', hx], rfl⟩)
      rw [hbij, hA₁_card]
    have hA₂'_card : A₂'.card = n - b_sz := by
      have hbij : A₂'.card = A₂.card := by
        refine Finset.card_bij (fun i _ => i.1) (fun i hi => (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun x hx => ⟨⟨x, Finset.mem_union_right A₁ hx⟩, by simp [A₂', hx], rfl⟩)
      rw [hbij, hA₂_card]
    have hBad_le : ∀ k : A,
        (∑ ω : AugSite → Bool, (ν k.1 ω).toReal *
          if ¬ BadF ω (onesCount ω k) then (1 : ℝ) else 0) ≥ 1 - 2 / θ := by
      intro k
      have h1 := hcheb_half A₁' hA₁'_card k
      have h2 := hcheb_half A₂' hA₂'_card k
      have hts := (ν k.1).tsum_coe
      rw [tsum_fintype] at hts
      have hsum1 : ∑ ω : AugSite → Bool, (ν k.1 ω).toReal = 1 := by
        rw [← ENNReal.toReal_sum (fun ω _ => PMF.apply_ne_top _ _), hts, ENNReal.toReal_one]
      have hpoint : ∀ ω : AugSite → Bool,
          (ν k.1 ω).toReal ≤
            (ν k.1 ω).toReal * (if ¬ BadF ω (onesCount ω k) then 1 else 0) +
            (ν k.1 ω).toReal * (if BadF₁ ω (onesCount ω k) then 1 else 0) +
            (ν k.1 ω).toReal * (if BadF₂ ω (onesCount ω k) then 1 else 0) := by
        intro ω
        have hnn : 0 ≤ (ν k.1 ω).toReal := ENNReal.toReal_nonneg
        by_cases hb1 : BadF₁ ω (onesCount ω k) <;> by_cases hb2 : BadF₂ ω (onesCount ω k) <;>
          simp only [BadF, hb1, hb2, or_true, or_false, not_true_eq_false, not_false_eq_true,
            ite_true, ite_false, mul_one, mul_zero] <;> linarith
      have h1' : (∑ ω : AugSite → Bool, (ν k.1 ω).toReal *
          if BadF₁ ω (onesCount ω k) then (1 : ℝ) else 0) ≤ 1 / θ := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)) h1
        by_cases h : BadF₁ ω (onesCount ω k) <;> simp [h, BadF₁, S₁]
      have h2' : (∑ ω : AugSite → Bool, (ν k.1 ω).toReal *
          if BadF₂ ω (onesCount ω k) then (1 : ℝ) else 0) ≤ 1 / θ := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)) h2
        by_cases h : BadF₂ ω (onesCount ω k) <;> simp [h, BadF₂, S₂]
      have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun ω _ => hpoint ω
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum1] at hsum_le
      have h2θ : 2 / θ = 1 / θ + 1 / θ := by ring
      linarith
    have hA_part : ∀ (ω : AugSite → Bool) (g : A → ℝ),
        (∑ k : A, g k) =
          ∑ t_val ∈ Finset.range (m + 1),
            ((∑ k ∈ S₁ ω t_val, g k) + (∑ k ∈ S₂ ω t_val, g k)) := by
      intro ω g
      have hdisjA : Disjoint A₁' A₂' := by
        rw [Finset.disjoint_left]
        intro i hi₁ hi₂
        exact Finset.disjoint_left.mp hA_disj (Finset.mem_filter.mp hi₁).2
          (Finset.mem_filter.mp hi₂).2
      have hunionA : A₁' ∪ A₂' = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          A₁', A₂']
        exact Finset.mem_union.mp i.2
      rw [← hunionA, Finset.sum_union hdisjA, Finset.sum_add_distrib]
      congr 1
      · exact (Finset.sum_fiberwise_of_maps_to (g := onesCount ω)
          (fun i _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hones_le ω i))) g).symm
      · exact (Finset.sum_fiberwise_of_maps_to (g := onesCount ω)
          (fun i _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hones_le ω i))) g).symm
    have hsum_A_ge :
        (1 - 2 / θ) * whpErr ε n' (r - 1) Q * (2 * ((n - b_sz : ℕ) : ℝ) * (1 - 2 / θ)) ≤
          ∑ k : A, (((ParallelDecisionTree.node q_root qs ch).evalRandom ε
            (whpInput n k.1)).toOuterMeasure {b | b ≠ whpTarget n k.1}).toReal := by
      simp_rw [herr_eq_nu]
      rw [Finset.sum_comm]
      have hper_ω : ∀ ω : AugSite → Bool,
          (1 - 2 / θ) * whpErr ε n' (r - 1) Q *
              (∑ k : A, (ν k.1 ω).toReal * if ¬ BadF ω (onesCount ω k) then 1 else 0) ≤
            ∑ k : A, (ν k.1 ω).toReal * errChild (ansOf ω) k.1 := by
        intro ω
        rw [hA_part ω (fun k => (ν k.1 ω).toReal * errChild (ansOf ω) k.1),
          hA_part ω (fun k => (ν k.1 ω).toReal * if ¬ BadF ω (onesCount ω k) then 1 else 0),
          Finset.mul_sum]
        refine Finset.sum_le_sum fun t_val ht => ?_
        have ht_le : t_val ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have hLHS_eq :
            (∑ k ∈ S₁ ω t_val, (ν k.1 ω).toReal * if ¬ BadF ω (onesCount ω k) then 1 else 0) +
            (∑ k ∈ S₂ ω t_val, (ν k.1 ω).toReal * if ¬ BadF ω (onesCount ω k) then 1 else 0) =
            L ω t_val * (if ¬ BadF ω t_val then
              (((S₁ ω t_val).card + (S₂ ω t_val).card : ℕ) : ℝ) else 0) := by
          have h1 : (∑ k ∈ S₁ ω t_val,
              (ν k.1 ω).toReal * if ¬ BadF ω (onesCount ω k) then 1 else 0) =
              L ω t_val * (if ¬ BadF ω t_val then ((S₁ ω t_val).card : ℝ) else 0) := by
            calc _ = ∑ k ∈ S₁ ω t_val, L ω t_val * (if ¬ BadF ω t_val then 1 else 0) :=
                    Finset.sum_congr rfl fun k hk => by rw [hlike k ω, (Finset.mem_filter.mp hk).2]
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; split_ifs <;> ring
          have h2 : (∑ k ∈ S₂ ω t_val,
              (ν k.1 ω).toReal * if ¬ BadF ω (onesCount ω k) then 1 else 0) =
              L ω t_val * (if ¬ BadF ω t_val then ((S₂ ω t_val).card : ℝ) else 0) := by
            calc _ = ∑ k ∈ S₂ ω t_val, L ω t_val * (if ¬ BadF ω t_val then 1 else 0) :=
                    Finset.sum_congr rfl fun k hk => by rw [hlike k ω, (Finset.mem_filter.mp hk).2]
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; split_ifs <;> ring
          rw [h1, h2]
          by_cases hbad : BadF ω t_val
          · simp [hbad]
          · simp only [hbad, not_false_eq_true, ite_true, Nat.cast_add, mul_add]
        have hRHS_eq :
            (∑ k ∈ S₁ ω t_val, (ν k.1 ω).toReal * errChild (ansOf ω) k.1) +
            (∑ k ∈ S₂ ω t_val, (ν k.1 ω).toReal * errChild (ansOf ω) k.1) =
            L ω t_val * ((∑ k ∈ S₁ ω t_val, errChild (ansOf ω) k.1) +
              (∑ k ∈ S₂ ω t_val, errChild (ansOf ω) k.1)) := by
          have h1 : (∑ k ∈ S₁ ω t_val, (ν k.1 ω).toReal * errChild (ansOf ω) k.1) =
              L ω t_val * ∑ k ∈ S₁ ω t_val, errChild (ansOf ω) k.1 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k hk => by rw [hlike k ω, (Finset.mem_filter.mp hk).2]
          have h2 : (∑ k ∈ S₂ ω t_val, (ν k.1 ω).toReal * errChild (ansOf ω) k.1) =
              L ω t_val * ∑ k ∈ S₂ ω t_val, errChild (ansOf ω) k.1 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k hk => by rw [hlike k ω, (Finset.mem_filter.mp hk).2]
          rw [h1, h2, mul_add]
        rw [hLHS_eq, hRHS_eq]
        by_cases hbad : BadF ω t_val
        · simp only [hbad, not_true_eq_false, ite_false, mul_zero]
          exact mul_nonneg (hL_nonneg ω t_val)
            (add_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
              (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
        · simp only [hbad, not_false_eq_true, ite_true]
          have hg := hgood_bound ω t_val ht_le hbad
          have hLnn := hL_nonneg ω t_val
          calc (1 - 2 / θ) * whpErr ε n' (r - 1) Q *
                  (L ω t_val * (((S₁ ω t_val).card + (S₂ ω t_val).card : ℕ) : ℝ))
              = L ω t_val * ((1 - 2 / θ) * whpErr ε n' (r - 1) Q *
                  (((S₁ ω t_val).card + (S₂ ω t_val).card : ℕ) : ℝ)) := by ring
            _ ≤ L ω t_val * ((∑ k ∈ S₁ ω t_val, errChild (ansOf ω) k.1) +
                  (∑ k ∈ S₂ ω t_val, errChild (ansOf ω) k.1)) :=
                mul_le_mul_of_nonneg_left hg hLnn
      have hsum_ω := Finset.sum_le_sum (s := Finset.univ) fun ω _ => hper_ω ω
      rw [← Finset.mul_sum, Finset.sum_comm] at hsum_ω
      have hA_card_tot : (Fintype.card A : ℝ) = 2 * ((n - b_sz : ℕ) : ℝ) := by
        rw [Fintype.card_coe, Finset.card_union_of_disjoint hA_disj, hA₁_card, hA₂_card]
        push_cast; ring
      have hsum_bad : 2 * ((n - b_sz : ℕ) : ℝ) * (1 - 2 / θ) ≤
          ∑ k : A, ∑ ω : AugSite → Bool,
            (ν k.1 ω).toReal * if ¬ BadF ω (onesCount ω k) then 1 else 0 := by
        calc 2 * ((n - b_sz : ℕ) : ℝ) * (1 - 2 / θ)
            = ∑ _k : A, (1 - 2 / θ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hA_card_tot]
          _ ≤ _ := Finset.sum_le_sum fun k _ => hBad_le k
      have hcoeff_nn : 0 ≤ (1 - 2 / θ) * whpErr ε n' (r - 1) Q := by
        have h12 : 0 ≤ 1 - 2 / θ := by
          have : 2 / θ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          linarith
        exact mul_nonneg h12 (whpErr_nonneg ε n' (r - 1) Q)
      exact le_trans (mul_le_mul_of_nonneg_left hsum_bad hcoeff_nn) hsum_ω
    have htot_ge :
        (∑ k : A, (((ParallelDecisionTree.node q_root qs ch).evalRandom ε
            (whpInput n k.1)).toOuterMeasure {b | b ≠ whpTarget n k.1}).toReal) ≤
          ∑ k : Fin (2 * n), (((ParallelDecisionTree.node q_root qs ch).evalRandom ε
            (whpInput n k)).toOuterMeasure {b | b ≠ whpTarget n k}).toReal := by
      let fErr : Fin (2 * n) → ℝ := fun k =>
        (((ParallelDecisionTree.node q_root qs ch).evalRandom ε
          (whpInput n k)).toOuterMeasure {b | b ≠ whpTarget n k}).toReal
      change (∑ k : A, fErr k.1) ≤ ∑ k : Fin (2 * n), fErr k
      rw [Finset.sum_coe_sort A fErr]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
    exact le_trans
      (round_elim_final_step hθ hn hb_sz_lt hb_sz_le_r (whpErr_nonneg ε n' (r - 1) Q)
        (le_trans hsum_A_ge htot_ge))
      (detWhpErr_ge_of_sum_ge le_rfl)

/-- **Lemma 4.4** (Round elimination): exact statement of Goyal–Saks Lemma 4.4. -/
theorem lemma_4_4_round_elimination {ε θ : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (hθ : 10 ≤ θ) {n n' Q r : ℕ} (hn : 0 < n) (hn' : 0 < n') (hr : 0 < r) (hQn : n ≤ Q)
    (hdom : (1 / ε) ^ (4 * θ * (Q : ℝ) / (n : ℝ)) < (n : ℝ))
    (hn'_le : (n' : ℝ) ≤ (n : ℝ) * ε ^ (2 * θ * (Q : ℝ) / (n : ℝ))) :
    whpErr ε n' (r - 1) Q * (1 - 5 / θ) ≤ whpErr ε n r Q :=
  lemma_4_4_round_elimination_ge hε0 hε_half hθ hn hn' hr hQn hdom.le hn'_le

end Papers.toc_v006a006
