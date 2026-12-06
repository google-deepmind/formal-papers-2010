module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Jean-Yves Le Boudec, "The Stationary Behaviour of Fluid
Limits of Reversible Processes is Concentrated on Stationary Points",
arXiv:1009.5021v4 (updated 2022-06-27; post-publication version of Networks and
Heterogeneous Media 8(2), 2014, pp. 529-540, http://dx.doi.org/10.3934/nhm.2013.8.529),
https://arxiv.org/abs/1009.5021. Original paper copyright (c) 2010 Jean-Yves Le Boudec,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1009_5021.CrowdUniformization

/-!
# Borel Measurability of Uniformized Crowd Sample Paths in Skorokhod Space

Proves Borel measurability of the càdlàg rescaled trajectory map
`crowdScaledPath N : CrowdSampleSpace V N → SkorokhodSpace (Simplex V)` and of the point
evaluations `crowdCTMCRaw N · t` by constructing piecewise-linear Skorokhod time changes on
finitely truncated step paths and passing to the pointwise Skorokhod $J_1$ limit as $K \to \infty$
(`arXiv:1009.5021v4`).

## Main declarations

- `Papers.«arxiv-1009.5021».measurable_crowdScaledPath`: Borel measurability of `crowdScaledPath N`
  into `SkorokhodSpace (Simplex V)`.
- `Papers.«arxiv-1009.5021».measurable_crowdCTMCRaw`: measurability of `crowdCTMCRaw N · t` at any
  `t : ℝ≥0`.

## Source correspondence

Corresponds to `ex.tex` (Section 5, lines 42--45, Eq. (17)) and
`assu.tex` (Section 2, lines 18--29), realizing $Y^N$ as a genuine Borel-measurable random element
in $D([0, \infty), \Delta_V)$.
-/

public section

namespace Papers.arxiv_1009_5021

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal Topology

section SkorokhodMeasurability

private theorem isCadlag_of_stepTimes {E : Type*} [TopologicalSpace E]
    {times : ℕ → ℝ} (h0 : times 0 = 0) (hsm : StrictMono times)
    (htop : Tendsto times atTop atTop) (val : ℕ → E) {f : ℝ≥0 → E}
    (hf : ∀ (k : ℕ) (t : ℝ≥0), times k ≤ (t : ℝ) → (t : ℝ) < times (k + 1) → f t = val k) :
    IsCadlag f := by
  have hcell : ∀ t : ℝ≥0, ∃ k : ℕ, times k ≤ (t : ℝ) ∧ (t : ℝ) < times (k + 1) := by
    intro t
    obtain ⟨K, hK⟩ := (tendsto_atTop.mp htop ((t : ℝ) + 1)).exists_forall_of_atTop
    have hbdd : BddAbove {j : ℕ | times j ≤ (t : ℝ)} :=
      ⟨K, fun j (hj : times j ≤ (t : ℝ)) ↦ by by_contra! hgt; linarith [hK j hgt.le]⟩
    have hj0 : 0 ∈ {j : ℕ | times j ≤ (t : ℝ)} := by simp [h0]
    set k := sSup {j : ℕ | times j ≤ (t : ℝ)}
    refine ⟨k, Nat.sSup_mem ⟨0, hj0⟩ hbdd, ?_⟩
    by_contra! hle
    exact Nat.not_succ_le_self k (le_csSup hbdd hle)
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨k, hk1, hk2⟩ := hcell t
    have hft : f t = val k := hf k t hk1 hk2
    refine tendsto_const_nhds.congr' ?_
    let tnext : ℝ≥0 := ⟨times (k + 1), (hk1.trans hk2.le).trans'
      (by simpa [h0] using hsm.monotone (Nat.zero_le k))⟩
    have hlt_nn : t < tnext := NNReal.coe_lt_coe.mp hk2
    filter_upwards [Ioo_mem_nhdsGT hlt_nn] with s hs
    have hs1 : times k ≤ (s : ℝ) := hk1.trans (NNReal.coe_le_coe.mpr hs.1.le)
    have hs2 : (s : ℝ) < times (k + 1) := NNReal.coe_lt_coe.mp hs.2
    rw [hft, hf k s hs1 hs2]
  · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
    · refine ⟨f 0, ?_⟩
      rw [show Set.Iio (0 : ℝ≥0) = ∅ by ext x; simp, nhdsWithin_empty]
      exact tendsto_bot
    · obtain ⟨k, hk1, hk2⟩ := hcell t
      rcases eq_or_lt_of_le hk1 with heq | hlt
      · have hk_pos : 0 < k := by
          by_contra! hk0
          have hk_eq : k = 0 := Nat.le_zero.mp hk0
          subst hk_eq
          rw [h0] at heq
          exact ht_pos.ne' (NNReal.coe_injective heq.symm)
        let m := k - 1
        have hm1 : m + 1 = k := Nat.sub_add_cancel hk_pos
        have hm_nn : 0 ≤ times m := by simpa [h0] using hsm.monotone (Nat.zero_le m)
        let tm : ℝ≥0 := ⟨times m, hm_nn⟩
        have hlt_m : tm < t := by
          change times m < (t : ℝ)
          rw [← heq, ← hm1]
          exact hsm (Nat.lt_succ_self m)
        refine ⟨val m, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hlt_m] with s hs
        have hs1 : times m ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hs.1.le
        have hs2 : (s : ℝ) < times (m + 1) := by
          rw [hm1, heq]; exact NNReal.coe_lt_coe.mp hs.2
        exact (hf m s hs1 hs2).symm
      · have hk_nn : 0 ≤ times k := by simpa [h0] using hsm.monotone (Nat.zero_le k)
        let tk : ℝ≥0 := ⟨times k, hk_nn⟩
        have hlt_k : tk < t := NNReal.coe_lt_coe.mp hlt
        refine ⟨val k, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hlt_k] with s hs
        have hs1 : times k ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hs.1.le
        have hs2 : (s : ℝ) < times (k + 1) := lt_trans (NNReal.coe_lt_coe.mp hs.2) hk2
        exact (hf k s hs1 hs2).symm

private def arrivalSumFin (K : ℕ) (k : ℕ) (ξ : Fin K → ℝ) : ℝ :=
  ∑ j : Fin K, if j.1 < k then ξ j else 0

@[simp]
private lemma arrivalSumFin_zero (K : ℕ) (ξ : Fin K → ℝ) : arrivalSumFin K 0 ξ = 0 := by
  simp [arrivalSumFin]

private lemma arrivalSumFin_succ (K : ℕ) (ξ : Fin K → ℝ) {k : ℕ} (hk : k < K) :
    arrivalSumFin K (k + 1) ξ = arrivalSumFin K k ξ + ξ ⟨k, hk⟩ := by
  dsimp only [arrivalSumFin]
  rw [show (∑ j : Fin K, if j.1 < k + 1 then ξ j else 0) =
      ∑ j : Fin K, ((if j.1 < k then ξ j else 0) + (if j = ⟨k, hk⟩ then ξ ⟨k, hk⟩ else 0)) by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = ⟨k, hk⟩
    · subst hj
      simp
    · have hjv : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
      have hiff : j.1 < k + 1 ↔ j.1 < k := by omega
      simp [hj, hiff]]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private lemma arrivalSumFin_eq_arrivalSum (K : ℕ) (ξ : ℕ → ℝ) {k : ℕ} (hk : k ≤ K) :
    arrivalSumFin K k (fun j ↦ ξ j.1) = arrivalSum k ξ := by
  induction k with
  | zero => simp
  | succ m ih =>
      rw [arrivalSumFin_succ K _ (by omega), arrivalSum_succ, ih (by omega)]

private lemma arrivalSumFin_nonneg (K : ℕ) (k : ℕ) {ξ : Fin K → ℝ}
    (hξ : ∀ j, 0 < ξ j) : 0 ≤ arrivalSumFin K k ξ := by
  dsimp only [arrivalSumFin]
  exact Finset.sum_nonneg fun j _ ↦ by split_ifs; exacts [(hξ j).le, le_rfl]

private lemma arrivalSumFin_mono (K : ℕ) {ξ : Fin K → ℝ} (hξ : ∀ j, 0 < ξ j)
    {a b : ℕ} (hab : a ≤ b) : arrivalSumFin K a ξ ≤ arrivalSumFin K b ξ := by
  dsimp only [arrivalSumFin]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso; omega
  · exact (hξ j).le
  · exact le_rfl

private noncomputable def gapStretchReal (t₀ u v t : ℝ) : ℝ :=
  if t ≤ t₀ then t
  else if t ≤ t₀ + u then t₀ + (v / u) * (t - t₀)
  else (t₀ + v) + (t - (t₀ + u))

private lemma gapStretchReal_strictMono {t₀ u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    StrictMono (gapStretchReal t₀ u v) := by
  intro x y hxy
  dsimp only [gapStretchReal]
  have hvu : 0 < v / u := div_pos hv hu
  split_ifs with hx1 hx2 hy1 hy2 hy1 hy2
  · exact hxy
  · have h1 : t₀ < y := lt_of_not_ge hx2
    have h2 : 0 < (v / u) * (y - t₀) := mul_pos hvu (sub_pos.mpr h1)
    linarith
  · have h1 : t₀ + u < y := lt_of_not_ge hy1
    linarith
  · exfalso; linarith
  · have h1 : t₀ < x := lt_of_not_ge hx1
    nlinarith
  · have h1 : t₀ + u < y := lt_of_not_ge hy2
    have h2 : x - t₀ ≤ u := by linarith
    have h3 : (v / u) * (x - t₀) ≤ (v / u) * u := mul_le_mul_of_nonneg_left h2 hvu.le
    have h4 : (v / u) * u = v := by field_simp [hu.ne']
    linarith
  · exfalso; linarith
  · exfalso; linarith
  · linarith

private lemma gapStretchReal_inv {t₀ u v : ℝ} (hu : 0 < u) (hv : 0 < v) (t : ℝ) :
    gapStretchReal t₀ v u (gapStretchReal t₀ u v t) = t := by
  dsimp only [gapStretchReal]
  by_cases h1 : t ≤ t₀
  · simp [h1]
  · have ht0 : t₀ < t := lt_of_not_ge h1
    by_cases h2 : t ≤ t₀ + u
    · have hf1 : ¬ t₀ + (v / u) * (t - t₀) ≤ t₀ := by
        push Not
        linarith [mul_pos (div_pos hv hu) (sub_pos.mpr ht0)]
      have hf2 : t₀ + (v / u) * (t - t₀) ≤ t₀ + v := by
        have hle : (v / u) * (t - t₀) ≤ (v / u) * u :=
          mul_le_mul_of_nonneg_left (by linarith) (div_pos hv hu).le
        have heq : (v / u) * u = v := by field_simp [hu.ne']
        linarith
      simp only [h1, h2, hf1, hf2, ↓reduceIte]
      field_simp [hu.ne', hv.ne']
      ring
    · have htu : t₀ + u < t := lt_of_not_ge h2
      have hf1 : ¬ (t₀ + v) + (t - (t₀ + u)) ≤ t₀ := by push Not; linarith
      have hf2 : ¬ (t₀ + v) + (t - (t₀ + u)) ≤ t₀ + v := by push Not; linarith
      simp only [h1, h2, hf1, hf2, ↓reduceIte]
      ring

private lemma gapStretchReal_nonneg {t₀ u v t : ℝ} (ht₀ : 0 ≤ t₀) (hu : 0 < u) (hv : 0 < v)
    (ht : 0 ≤ t) : 0 ≤ gapStretchReal t₀ u v t := by
  have h0 : gapStretchReal t₀ u v 0 = 0 := by simp [gapStretchReal, ht₀]
  rw [← h0]
  exact (gapStretchReal_strictMono hu hv).monotone ht

private lemma abs_gapStretchReal_sub_le {t₀ u v t : ℝ} (hu : 0 < u) (_hv : 0 < v) :
    |gapStretchReal t₀ u v t - t| ≤ |v - u| := by
  dsimp only [gapStretchReal]
  split_ifs with h1 h2
  · simp
  · have ht0 : t₀ < t := lt_of_not_ge h1
    have heq : t₀ + (v / u) * (t - t₀) - t = (v - u) * ((t - t₀) / u) := by
      field_simp [hu.ne']; ring
    rw [heq, abs_mul]
    have hfac_nn : 0 ≤ (t - t₀) / u := div_nonneg (sub_nonneg.mpr ht0.le) hu.le
    have hfac_le : (t - t₀) / u ≤ 1 := (div_le_one hu).mpr (by linarith)
    rw [abs_of_nonneg hfac_nn]
    exact mul_le_of_le_one_right (abs_nonneg _) hfac_le
  · have heq : (t₀ + v) + (t - (t₀ + u)) - t = v - u := by ring
    rw [heq]

private noncomputable def gapStretch (t₀ u v : ℝ≥0) (hu : 0 < u) (hv : 0 < v) :
    SkorokhodSpace.TimeChange where
  toFun t := ⟨gapStretchReal t₀ u v t, gapStretchReal_nonneg t₀.coe_nonneg hu hv t.coe_nonneg⟩
  invFun t := ⟨gapStretchReal t₀ v u t, gapStretchReal_nonneg t₀.coe_nonneg hv hu t.coe_nonneg⟩
  left_inv t := Subtype.ext (gapStretchReal_inv hu hv t)
  right_inv t := Subtype.ext (gapStretchReal_inv hv hu t)
  map_rel_iff' {a b} := by
    rw [← NNReal.coe_le_coe]
    exact (gapStretchReal_strictMono hu hv).le_iff_le

private lemma gapStretch_apply_of_le (t₀ u v : ℝ≥0) (hu : 0 < u) (hv : 0 < v) {t : ℝ≥0}
    (ht : t ≤ t₀) : gapStretch t₀ u v hu hv t = t := by
  ext
  change gapStretchReal t₀ u v t = t
  dsimp only [gapStretchReal]
  rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (NNReal.coe_le_coe.mpr ht)).elim)]

private lemma gapStretch_apply_of_ge (t₀ u v : ℝ≥0) (hu : 0 < u) (hv : 0 < v) {t : ℝ≥0}
    (ht : t₀ + u ≤ t) : (gapStretch t₀ u v hu hv t : ℝ) = (t : ℝ) + (v : ℝ) - (u : ℝ) := by
  change gapStretchReal t₀ u v t = (t : ℝ) + (v : ℝ) - (u : ℝ)
  dsimp only [gapStretchReal]
  have h1 : ¬ (t : ℝ) ≤ (t₀ : ℝ) := by
    have : (t₀ : ℝ) + (u : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr ht
    have hu' : (0 : ℝ) < (u : ℝ) := hu
    linarith
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [ite_eq_right_iff.mpr (fun hy ↦ (h1 hy).elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hn (by simp)).elim)]
    have hu_ne : (u : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hu.ne'
    simp only [NNReal.coe_add, add_sub_cancel_left]
    field_simp [hu_ne]
    ring
  · have h2 : ¬ (t : ℝ) ≤ (t₀ : ℝ) + (u : ℝ) := by
      have : (t₀ : ℝ) + (u : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.mpr hlt
      linarith
    rw [ite_eq_right_iff.mpr (fun hy ↦ (h1 hy).elim),
      ite_eq_right_iff.mpr (fun hy ↦ (h2 hy).elim)]
    ring

private lemma abs_gapStretch_sub_le (t₀ u v : ℝ≥0) (hu : 0 < u) (hv : 0 < v) (t : ℝ≥0) :
    |(gapStretch t₀ u v hu hv t : ℝ) - (t : ℝ)| ≤ |(v : ℝ) - (u : ℝ)| :=
  abs_gapStretchReal_sub_le hu hv

private noncomputable def multiGapStretch :
    ∀ (K : ℕ) (ξ ξ' : Fin K → ℝ), (∀ j, 0 < ξ j) → (∀ j, 0 < ξ' j) →
      SkorokhodSpace.TimeChange
  | 0, _, _, _, _ => OrderIso.refl ℝ≥0
  | K + 1, ξ, ξ', hξ, hξ' =>
      let γ₀ : SkorokhodSpace.TimeChange :=
        multiGapStretch K (Fin.init ξ) (Fin.init ξ')
          (fun j ↦ hξ j.castSucc) (fun j ↦ hξ' j.castSucc)
      let t₀ : ℝ≥0 :=
        ⟨arrivalSumFin K K (Fin.init ξ), arrivalSumFin_nonneg K K fun j ↦ hξ j.castSucc⟩
      let u : ℝ≥0 := ⟨ξ' (Fin.last K), (hξ' (Fin.last K)).le⟩
      let v : ℝ≥0 := ⟨ξ (Fin.last K), (hξ (Fin.last K)).le⟩
      γ₀.trans (gapStretch t₀ u v (hξ' (Fin.last K)) (hξ (Fin.last K)))

private lemma arrivalSumFin_castSucc (K : ℕ) (ξ : Fin (K + 1) → ℝ) {k : ℕ} (hk : k ≤ K) :
    arrivalSumFin (K + 1) k ξ = arrivalSumFin K k (Fin.init ξ) := by
  induction k with
  | zero => simp
  | succ m ih =>
      rw [arrivalSumFin_succ (K + 1) ξ (by omega), arrivalSumFin_succ K (Fin.init ξ) (by omega),
        ih (by omega)]
      rfl

private lemma multiGapStretch_map_ge_and_breakpoints (K : ℕ) (ξ ξ' : Fin K → ℝ)
    (hξ : ∀ j, 0 < ξ j) (hξ' : ∀ j, 0 < ξ' j) :
    (∀ {k : ℕ}, k ≤ K →
      (multiGapStretch K ξ ξ' hξ hξ'
        ⟨arrivalSumFin K k ξ', arrivalSumFin_nonneg K k hξ'⟩ : ℝ) =
        arrivalSumFin K k ξ) ∧
    (∀ t : ℝ≥0, arrivalSumFin K K ξ' ≤ (t : ℝ) →
      (multiGapStretch K ξ ξ' hξ hξ' t : ℝ) =
        (t : ℝ) + arrivalSumFin K K ξ - arrivalSumFin K K ξ') := by
  induction K with
  | zero =>
      refine ⟨fun {k} hk ↦ ?_, fun t _ ↦ ?_⟩
      · have hk0 : k = 0 := Nat.le_zero.mp hk
        subst hk0
        simp [multiGapStretch]
        rfl
      · simp [multiGapStretch]
  | succ K ih =>
      obtain ⟨ih_bp, ih_ge⟩ := ih (Fin.init ξ) (Fin.init ξ')
        (fun j ↦ hξ j.castSucc) (fun j ↦ hξ' j.castSucc)
      let γ₀ := multiGapStretch K (Fin.init ξ) (Fin.init ξ')
        (fun j ↦ hξ j.castSucc) (fun j ↦ hξ' j.castSucc)
      let t₀ : ℝ≥0 :=
        ⟨arrivalSumFin K K (Fin.init ξ), arrivalSumFin_nonneg K K fun j ↦ hξ j.castSucc⟩
      let u : ℝ≥0 := ⟨ξ' (Fin.last K), (hξ' (Fin.last K)).le⟩
      let v : ℝ≥0 := ⟨ξ (Fin.last K), (hξ (Fin.last K)).le⟩
      have hK_ξ' : arrivalSumFin (K + 1) (K + 1) ξ' =
          arrivalSumFin K K (Fin.init ξ') + ξ' (Fin.last K) := by
        rw [arrivalSumFin_succ (K + 1) ξ' (Nat.lt_succ_self K),
          arrivalSumFin_castSucc K ξ' le_rfl]
        rfl
      have hK_ξ : arrivalSumFin (K + 1) (K + 1) ξ =
          arrivalSumFin K K (Fin.init ξ) + ξ (Fin.last K) := by
        rw [arrivalSumFin_succ (K + 1) ξ (Nat.lt_succ_self K),
          arrivalSumFin_castSucc K ξ le_rfl]
        rfl
      have htrans (x : ℝ≥0) :
          (multiGapStretch (K + 1) ξ ξ' hξ hξ' x : ℝ) =
            ((gapStretch t₀ u v (hξ' (Fin.last K)) (hξ (Fin.last K))) (γ₀ x) : ℝ) := rfl
      refine ⟨fun {k} hk ↦ ?_, fun t ht ↦ ?_⟩
      · let pt : ℝ≥0 := ⟨arrivalSumFin (K + 1) k ξ', arrivalSumFin_nonneg (K + 1) k hξ'⟩
        change (multiGapStretch (K + 1) ξ ξ' hξ hξ' pt : ℝ) = arrivalSumFin (K + 1) k ξ
        rw [htrans pt]
        rcases lt_or_eq_of_le hk with hk_lt | rfl
        · have hk_le : k ≤ K := Nat.lt_succ_iff.mp hk_lt
          have hsum_eq : arrivalSumFin (K + 1) k ξ' = arrivalSumFin K k (Fin.init ξ') :=
            arrivalSumFin_castSucc K ξ' hk_le
          have hsub :
              pt = ⟨arrivalSumFin K k (Fin.init ξ'),
                arrivalSumFin_nonneg K k fun j ↦ hξ' j.castSucc⟩ := Subtype.ext hsum_eq
          have hγ₀_eq : (γ₀ pt : ℝ) = arrivalSumFin K k (Fin.init ξ) := by
            rw [hsub]
            exact ih_bp hk_le
          have hle_t₀ : γ₀ pt ≤ t₀ := by
            rw [← NNReal.coe_le_coe, hγ₀_eq]
            exact arrivalSumFin_mono K (fun j ↦ hξ j.castSucc) hk_le
          rw [gapStretch_apply_of_le t₀ u v (hξ' (Fin.last K)) (hξ (Fin.last K)) hle_t₀,
            hγ₀_eq, arrivalSumFin_castSucc K ξ hk_le]
        · have hge_K : arrivalSumFin K K (Fin.init ξ') ≤ arrivalSumFin (K + 1) (K + 1) ξ' := by
            rw [hK_ξ']
            linarith [hξ' (Fin.last K)]
          have hγ₀_eq : (γ₀ pt : ℝ) =
              arrivalSumFin K K (Fin.init ξ) + ξ' (Fin.last K) := by
            have h := ih_ge pt hge_K
            rw [h]
            have hpt_val : (pt : ℝ) = arrivalSumFin (K + 1) (K + 1) ξ' := rfl
            rw [hpt_val, hK_ξ']
            ring
          have hge_tu : t₀ + u ≤ γ₀ pt := by
            rw [← NNReal.coe_le_coe, hγ₀_eq]
            simp only [t₀, u]
            exact le_rfl
          rw [gapStretch_apply_of_ge t₀ u v (hξ' (Fin.last K)) (hξ (Fin.last K)) hge_tu,
            hγ₀_eq, hK_ξ]
          change arrivalSumFin K K (Fin.init ξ) + ξ' (Fin.last K) +
              ξ (Fin.last K) - ξ' (Fin.last K) =
            arrivalSumFin K K (Fin.init ξ) + ξ (Fin.last K)
          ring
      · rw [htrans t]
        have hge_K : arrivalSumFin K K (Fin.init ξ') ≤ (t : ℝ) := by
          rw [hK_ξ'] at ht
          linarith [hξ' (Fin.last K)]
        have hγ₀_eq : (γ₀ t : ℝ) =
            (t : ℝ) + arrivalSumFin K K (Fin.init ξ) - arrivalSumFin K K (Fin.init ξ') :=
          ih_ge t hge_K
        have hge_tu : t₀ + u ≤ γ₀ t := by
          rw [← NNReal.coe_le_coe, hγ₀_eq, NNReal.coe_add]
          rw [hK_ξ'] at ht
          change arrivalSumFin K K (Fin.init ξ) + ξ' (Fin.last K) ≤ _
          linarith
        rw [gapStretch_apply_of_ge t₀ u v (hξ' (Fin.last K)) (hξ (Fin.last K)) hge_tu,
          hγ₀_eq, hK_ξ, hK_ξ']
        change (t : ℝ) + arrivalSumFin K K (Fin.init ξ) - arrivalSumFin K K (Fin.init ξ') +
            ξ (Fin.last K) - ξ' (Fin.last K) = _
        ring

private lemma abs_multiGapStretch_sub_le (K : ℕ) (ξ ξ' : Fin K → ℝ)
    (hξ : ∀ j, 0 < ξ j) (hξ' : ∀ j, 0 < ξ' j) (t : ℝ≥0) :
    |(multiGapStretch K ξ ξ' hξ hξ' t : ℝ) - (t : ℝ)| ≤ ∑ j : Fin K, |ξ j - ξ' j| := by
  induction K generalizing t with
  | zero => simp [multiGapStretch]
  | succ K ih =>
      let γ₀ := multiGapStretch K (Fin.init ξ) (Fin.init ξ')
        (fun j ↦ hξ j.castSucc) (fun j ↦ hξ' j.castSucc)
      let t₀ : ℝ≥0 :=
        ⟨arrivalSumFin K K (Fin.init ξ), arrivalSumFin_nonneg K K fun j ↦ hξ j.castSucc⟩
      let u : ℝ≥0 := ⟨ξ' (Fin.last K), (hξ' (Fin.last K)).le⟩
      let v : ℝ≥0 := ⟨ξ (Fin.last K), (hξ (Fin.last K)).le⟩
      have htrans : (multiGapStretch (K + 1) ξ ξ' hξ hξ' t : ℝ) =
          ((gapStretch t₀ u v (hξ' (Fin.last K)) (hξ (Fin.last K))) (γ₀ t) : ℝ) := rfl
      rw [htrans, Fin.sum_univ_castSucc]
      have h1 := abs_gapStretch_sub_le t₀ u v (hξ' (Fin.last K)) (hξ (Fin.last K)) (γ₀ t)
      have h2 := ih (Fin.init ξ) (Fin.init ξ')
        (fun j ↦ hξ j.castSucc) (fun j ↦ hξ' j.castSucc) t
      calc |((gapStretch t₀ u v (hξ' (Fin.last K)) (hξ (Fin.last K))) (γ₀ t) : ℝ) - (t : ℝ)|
          = |(((gapStretch t₀ u v (hξ' (Fin.last K)) (hξ (Fin.last K))) (γ₀ t) : ℝ) -
              (γ₀ t : ℝ)) + ((γ₀ t : ℝ) - (t : ℝ))| := by ring_nf
        _ ≤ |((gapStretch t₀ u v (hξ' (Fin.last K)) (hξ (Fin.last K))) (γ₀ t) : ℝ) -
              (γ₀ t : ℝ)| + |(γ₀ t : ℝ) - (t : ℝ)| := abs_add_le _ _
        _ ≤ |(v : ℝ) - (u : ℝ)| + ∑ j : Fin K, |Fin.init ξ j - Fin.init ξ' j| := add_le_add h1 h2
        _ = ∑ j : Fin K, |ξ j.castSucc - ξ' j.castSucc| +
              |ξ (Fin.last K) - ξ' (Fin.last K)| := by
              change |ξ (Fin.last K) - ξ' (Fin.last K)| +
                ∑ j : Fin K, |ξ j.castSucc - ξ' j.castSucc| = _
              ring

variable {V : Type*} [Fintype V]

private noncomputable def stepPathK (K : ℕ) (z : Fin (K + 1) → Simplex V)
    (ξ : Fin K → ℝ) (hξ : ∀ j : Fin K, 0 < ξ j) : SkorokhodSpace (Simplex V) :=
  ⟨fun t ↦ if hk : ∃ j : Fin K, (t : ℝ) < arrivalSumFin K (j.1 + 1) ξ then
      z (Fin.castSucc (Fin.find (p := fun j : Fin K ↦ (t : ℝ) < arrivalSumFin K (j.1 + 1) ξ) hk))
    else z (Fin.last K), by
    classical
    let times : ℕ → ℝ := fun k ↦
      if k ≤ K then arrivalSumFin K k ξ else arrivalSumFin K K ξ + (k - K : ℕ)
    let val : ℕ → Simplex V := fun k ↦
      if hk : k < K then z ⟨k, Nat.lt_succ_of_lt hk⟩ else z (Fin.last K)
    have h0 : times 0 = 0 := by simp [times]
    have hlt_succ : ∀ k, times k < times (k + 1) := by
      intro k
      dsimp only [times]
      split_ifs with h1 h2 h2
      · have hk_lt : k < K := Nat.lt_of_succ_le h2
        rw [arrivalSumFin_succ K ξ hk_lt]
        linarith [hξ ⟨k, hk_lt⟩]
      · have hk_eq : k = K := by omega
        subst hk_eq
        simp
      · exfalso; omega
      · have hle : K ≤ k := Nat.lt_of_not_ge h1 |>.le
        rw [Nat.sub_add_comm hle]
        push_cast
        linarith
    have hsm : StrictMono times := strictMono_nat_of_lt_succ hlt_succ
    have htop : Tendsto times atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      obtain ⟨m, hm⟩ := exists_nat_gt (M - arrivalSumFin K K ξ)
      refine ⟨K + m + 1, fun k hk ↦ ?_⟩
      have hgt : ¬ k ≤ K := by omega
      have hge : m + 1 ≤ k - K := by omega
      have hge_r : (m : ℝ) + 1 ≤ ((k - K : ℕ) : ℝ) := by exact_mod_cast hge
      dsimp only [times]
      rw [ite_eq_right_iff.mpr (fun hy ↦ (hgt hy).elim)]
      linarith
    refine isCadlag_of_stepTimes h0 hsm htop val fun k t hk1 hk2 ↦ ?_
    by_cases hk_lt : k < K
    · have htimes_k : times k = arrivalSumFin K k ξ :=
        ite_eq_left_iff.mpr (fun hn ↦ (hn hk_lt.le).elim)
      have htimes_k1 : times (k + 1) = arrivalSumFin K (k + 1) ξ :=
        ite_eq_left_iff.mpr (fun hn ↦ (hn hk_lt).elim)
      rw [htimes_k] at hk1
      rw [htimes_k1] at hk2
      have hex : ∃ j : Fin K, (t : ℝ) < arrivalSumFin K (j.1 + 1) ξ := ⟨⟨k, hk_lt⟩, hk2⟩
      simp only [hex, ↓reduceDIte]
      have hfind : Fin.find (p := fun j : Fin K ↦ (t : ℝ) < arrivalSumFin K (j.1 + 1) ξ) hex =
          ⟨k, hk_lt⟩ := by
        rw [Fin.find_eq_iff]
        refine ⟨hk2, fun j hj ↦ ?_⟩
        intro hlt
        have hj_le : j.1 + 1 ≤ k := hj
        have hle1 : times (j.1 + 1) ≤ times k := hsm.monotone hj_le
        have hj_lt : j.1 < K := j.isLt
        have htimes_j1 : times (j.1 + 1) = arrivalSumFin K (j.1 + 1) ξ :=
          ite_eq_left_iff.mpr (fun hn ↦ (hn hj_lt).elim)
        rw [htimes_j1, htimes_k] at hle1
        linarith
      rw [hfind]
      simp [val, hk_lt]
    · have hK_le : K ≤ k := Nat.le_of_not_lt hk_lt
      have htimes_K : times K ≤ times k := hsm.monotone hK_le
      have htimes_K_eq : times K = arrivalSumFin K K ξ :=
        ite_eq_left_iff.mpr (fun hn ↦ (hn le_rfl).elim)
      have hno : ¬ ∃ j : Fin K, (t : ℝ) < arrivalSumFin K (j.1 + 1) ξ := by
        rintro ⟨j, hj⟩
        have hj1 : j.1 + 1 ≤ K := j.isLt
        have hle1 : times (j.1 + 1) ≤ times K := hsm.monotone hj1
        have htimes_j1 : times (j.1 + 1) = arrivalSumFin K (j.1 + 1) ξ :=
          ite_eq_left_iff.mpr (fun hn ↦ (hn j.isLt).elim)
        rw [htimes_j1] at hle1
        linarith
      simp only [hno, ↓reduceDIte]
      simp [val, hk_lt]⟩

private lemma stepPathK_apply_lt (K : ℕ) (z : Fin (K + 1) → Simplex V)
    (ξ : Fin K → ℝ) (hξ : ∀ j : Fin K, 0 < ξ j) {t : ℝ≥0} {j : Fin K}
    (h1 : arrivalSumFin K j.1 ξ ≤ (t : ℝ)) (h2 : (t : ℝ) < arrivalSumFin K (j.1 + 1) ξ) :
    stepPathK K z ξ hξ t = z j.castSucc := by
  have hex : ∃ i : Fin K, (t : ℝ) < arrivalSumFin K (i.1 + 1) ξ := ⟨j, h2⟩
  change (if hk : _ then _ else _) = _
  simp only [hex, ↓reduceDIte]
  have hfind : Fin.find (p := fun i : Fin K ↦ (t : ℝ) < arrivalSumFin K (i.1 + 1) ξ) hex = j := by
    rw [Fin.find_eq_iff]
    refine ⟨h2, fun i hi ↦ ?_⟩
    intro hlt
    have hle := arrivalSumFin_mono K hξ (show i.1 + 1 ≤ j.1 from hi)
    linarith
  rw [hfind]

private lemma stepPathK_apply_ge (K : ℕ) (z : Fin (K + 1) → Simplex V)
    (ξ : Fin K → ℝ) (hξ : ∀ j : Fin K, 0 < ξ j) {t : ℝ≥0}
    (ht : arrivalSumFin K K ξ ≤ (t : ℝ)) :
    stepPathK K z ξ hξ t = z (Fin.last K) := by
  have hno : ¬ ∃ i : Fin K, (t : ℝ) < arrivalSumFin K (i.1 + 1) ξ := by
    rintro ⟨i, hi⟩
    have hle := arrivalSumFin_mono K hξ i.isLt
    linarith
  change (if hk : _ then _ else _) = _
  simp only [hno, ↓reduceDIte]

private lemma stepPathK_comp_multiGapStretch (K : ℕ) (z : Fin (K + 1) → Simplex V)
    (ξ ξ' : Fin K → ℝ) (hξ : ∀ j, 0 < ξ j) (hξ' : ∀ j, 0 < ξ' j) (t : ℝ≥0) :
    stepPathK K z ξ hξ (multiGapStretch K ξ ξ' hξ hξ' t) = stepPathK K z ξ' hξ' t := by
  let γ := multiGapStretch K ξ ξ' hξ hξ'
  have hbp : ∀ {k : ℕ}, k ≤ K →
      (γ ⟨arrivalSumFin K k ξ', arrivalSumFin_nonneg K k hξ'⟩ : ℝ) = arrivalSumFin K k ξ :=
    fun hk ↦ (multiGapStretch_map_ge_and_breakpoints K ξ ξ' hξ hξ').1 hk
  by_cases hlt : (t : ℝ) < arrivalSumFin K K ξ'
  · have hex : ∃ j : Fin K, (t : ℝ) < arrivalSumFin K (j.1 + 1) ξ' := by
      have hK_pos : 0 < K := by
        by_contra! hK0
        have : K = 0 := Nat.le_zero.mp hK0
        subst this
        simp only [arrivalSumFin_zero] at hlt
        exact (lt_irrefl 0 ((NNReal.coe_nonneg t).trans_lt hlt))
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hK_pos.ne'
      have hj_lt : j < K := by omega
      have hj1 : (⟨j, hj_lt⟩ : Fin K).1 + 1 = K := by change j + 1 = K; omega
      refine ⟨⟨j, hj_lt⟩, ?_⟩
      rwa [hj1]
    let j := Fin.find (p := fun j : Fin K ↦ (t : ℝ) < arrivalSumFin K (j.1 + 1) ξ') hex
    have hj2 : (t : ℝ) < arrivalSumFin K (j.1 + 1) ξ' :=
      Fin.find_spec (p := fun j : Fin K ↦ (t : ℝ) < arrivalSumFin K (j.1 + 1) ξ') hex
    have hj1 : arrivalSumFin K j.1 ξ' ≤ (t : ℝ) := by
      by_cases hj0 : j.1 = 0
      · rw [hj0, arrivalSumFin_zero]; exact t.coe_nonneg
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        rw [hm]
        by_contra! hnot
        have hm_lt : (⟨m, by omega⟩ : Fin K) < j := by simp [Fin.lt_def, hm]
        have hspec := Fin.find_min (p := fun i : Fin K ↦ (t : ℝ) < arrivalSumFin K (i.1 + 1) ξ')
          hex hm_lt
        exact hspec (by simpa using hnot)
    have hγ1 : arrivalSumFin K j.1 ξ ≤ (γ t : ℝ) := by
      rw [← hbp j.isLt.le]
      exact NNReal.coe_le_coe.mpr (γ.monotone (NNReal.coe_le_coe.mp hj1))
    have hγ2 : (γ t : ℝ) < arrivalSumFin K (j.1 + 1) ξ := by
      rw [← hbp j.isLt]
      exact NNReal.coe_lt_coe.mpr (γ.strictMono (NNReal.coe_lt_coe.mp hj2))
    rw [stepPathK_apply_lt K z ξ hξ hγ1 hγ2, stepPathK_apply_lt K z ξ' hξ' hj1 hj2]
  · have hge : arrivalSumFin K K ξ' ≤ (t : ℝ) := not_lt.mp hlt
    have hγ_ge : arrivalSumFin K K ξ ≤ (γ t : ℝ) := by
      rw [← hbp le_rfl]
      exact NNReal.coe_le_coe.mpr (γ.monotone (NNReal.coe_le_coe.mp hge))
    rw [stepPathK_apply_ge K z ξ hξ hγ_ge, stepPathK_apply_ge K z ξ' hξ' hge]

private lemma continuous_stepPathK (K : ℕ) (z : Fin (K + 1) → Simplex V) :
    Continuous (fun ξ : {ξ : Fin K → ℝ // ∀ j, 0 < ξ j} ↦ stepPathK K z ξ.1 ξ.2) := by
  rw [continuous_iff_continuousAt]
  intro ξ₀
  rw [ContinuousAt, SkorokhodSpace.tendsto_iff_forall_skorokhodCostAt]
  intro T ε hε
  rcases eq_or_lt_of_le (Nat.zero_le K) with hK0 | hK_pos
  · have hK0' : K = 0 := hK0.symm
    subst hK0'
    refine Eventually.of_forall fun ξ ↦ ⟨OrderIso.refl ℝ≥0, ?_⟩
    have heq : stepPathK 0 z ξ.1 ξ.2 = stepPathK 0 z ξ₀.1 ξ₀.2 := by
      ext t
      rw [stepPathK_apply_ge 0 z ξ.1 ξ.2 (by simp [t.coe_nonneg]),
        stepPathK_apply_ge 0 z ξ₀.1 ξ₀.2 (by simp [t.coe_nonneg])]
    rw [heq, SkorokhodSpace.skorokhodCostAt_self_refl]
    exact hε
  · have hdist : Tendsto (fun ξ : {ξ : Fin K → ℝ // ∀ j, 0 < ξ j} ↦
        ∑ j : Fin K, |ξ₀.1 j - ξ.1 j|) (𝓝 ξ₀) (𝓝 (0 : ℝ)) := by
      have heq0 : (∑ j : Fin K, |ξ₀.1 j - ξ₀.1 j|) = 0 := by simp
      have ht := tendsto_finsetSum (Finset.univ : Finset (Fin K)) fun j _ ↦
        ((continuous_const.sub ((continuous_apply j).comp continuous_subtype_val)).abs :
          Continuous (fun ξ : {ξ : Fin K → ℝ // ∀ j, 0 < ξ j} ↦ |ξ₀.1 j - ξ.1 j|)).continuousAt
          (x := ξ₀)
      simpa only [Function.comp_def, Pi.sub_apply, heq0] using
        show Tendsto (fun ξ : {ξ : Fin K → ℝ // ∀ j, 0 < ξ j} ↦
            ∑ j : Fin K, |ξ₀.1 j - ξ.1 j|) (𝓝 ξ₀)
            (𝓝 (∑ j : Fin K, |ξ₀.1 j - ξ₀.1 j|)) from ht
    filter_upwards [hdist (Iio_mem_nhds hε)] with ξ hξ
    refine ⟨multiGapStretch K ξ₀.1 ξ.1 ξ₀.2 ξ.2, ?_⟩
    rw [SkorokhodSpace.skorokhodCostAt_lt_iff]
    refine ⟨?_, ?_⟩
    · refine (SkorokhodSpace.timeDistortion_le fun t _ ↦
        abs_multiGapStretch_sub_le K ξ₀.1 ξ.1 ξ₀.2 ξ.2 t).trans_lt hξ
    · have h0 : SkorokhodSpace.distSupAt (stepPathK K z ξ₀.1 ξ₀.2)
          (stepPathK K z ξ.1 ξ.2) (multiGapStretch K ξ₀.1 ξ.1 ξ₀.2 ξ.2) T ≤ 0 :=
        SkorokhodSpace.distSupAt_le fun t _ ↦ by
          rw [stepPathK_comp_multiGapStretch]
          simp
      exact h0.trans_lt hε

/-- `crowdScaledPath N` is Borel measurable into `SkorokhodSpace (Simplex V)`. -/
theorem measurable_crowdScaledPath (N : ℕ+) :
    Measurable (crowdScaledPath (V := V) N) := by
  classical
  let basePath (ω : CrowdSampleSpace V N) : SkorokhodSpace (Simplex V) :=
    SkorokhodSpace.const (scaleConfig V N (ω.1 0))
  have hbase_meas : Measurable basePath := by
    have hcont_const : Continuous (SkorokhodSpace.const : Simplex V → SkorokhodSpace (Simplex V)) :=
      SkorokhodSpace.continuous_ofContinuous.comp ContinuousMap.continuous_const'
    exact hcont_const.measurable.comp
      ((measurable_of_finite (scaleConfig V N)).comp ((measurable_pi_apply 0).comp measurable_fst))
  let approxK (K : ℕ) (ω : CrowdSampleSpace V N) : SkorokhodSpace (Simplex V) :=
    if h : GoodArrivals ω.2 then
      stepPathK K (fun j ↦ scaleConfig V N (ω.1 j.1)) (fun j ↦ ω.2 j.1) (fun j ↦ h.pos j.1)
    else basePath ω
  have hgood_meas : MeasurableSet {ω : CrowdSampleSpace V N | GoodArrivals ω.2} :=
    measurableSet_goodArrivals.preimage measurable_snd
  have happrox_meas (K : ℕ) : Measurable (approxK K) := by
    let zMap (ω : CrowdSampleSpace V N) : Fin (K + 1) → CrowdConfig V N := fun j ↦ ω.1 j.1
    have hz_meas : Measurable zMap :=
      measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j.1).comp measurable_fst
    let stepRaw (z : Fin (K + 1) → CrowdConfig V N) (ξ : Fin K → ℝ) :
        SkorokhodSpace (Simplex V) :=
      if h : ∀ j : Fin K, 0 < ξ j then
        stepPathK K (fun j ↦ scaleConfig V N (z j)) ξ h
      else SkorokhodSpace.const (scaleConfig V N (z 0))
    have hstepRaw_meas (z : Fin (K + 1) → CrowdConfig V N) : Measurable (stepRaw z) := by
      let U : Set (Fin K → ℝ) := {ξ | ∀ j : Fin K, 0 < ξ j}
      have hU_open : IsOpen U := by
        rw [show U = ⋂ j : Fin K, {ξ : Fin K → ℝ | 0 < ξ j} by ext ξ; simp [U]]
        exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply j)
      have hU_meas : MeasurableSet U := hU_open.measurableSet
      have hcont_sub : Continuous (fun ξ : U ↦
          stepPathK K (fun j ↦ scaleConfig V N (z j)) ξ.1 ξ.2) :=
        continuous_stepPathK K (fun j ↦ scaleConfig V N (z j))
      intro s hs
      have hs_sub :
          MeasurableSet {ξ : U | stepPathK K (fun j ↦ scaleConfig V N (z j)) ξ.1 ξ.2 ∈ s} :=
        hcont_sub.measurable hs
      rw [show stepRaw z ⁻¹' s =
          (Subtype.val '' {ξ : U | stepPathK K (fun j ↦ scaleConfig V N (z j)) ξ.1 ξ.2 ∈ s}) ∪
            (Uᶜ ∩ if SkorokhodSpace.const (scaleConfig V N (z 0)) ∈ s then Set.univ else ∅) by
        ext ξ
        by_cases hξ : ξ ∈ U
        · have hξ' : ∀ j : Fin K, 0 < ξ j := hξ
          simp [stepRaw, hξ, hξ']
        · have hξ' : ¬ ∀ j : Fin K, 0 < ξ j := hξ
          simp [stepRaw, hξ, hξ']]
      exact ((MeasurableEmbedding.subtype_coe hU_meas).measurableSet_image.mpr hs_sub).union
        (hU_meas.compl.inter (by split_ifs <;> simp))
    let ξMap (ω : CrowdSampleSpace V N) : Fin K → ℝ := fun j ↦ ω.2 j.1
    have hξ_meas : Measurable ξMap :=
      measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j.1).comp measurable_snd
    have hraw_meas : Measurable (fun ω : CrowdSampleSpace V N ↦ stepRaw (zMap ω) (ξMap ω)) := by
      intro s hs
      rw [show (fun ω : CrowdSampleSpace V N ↦ stepRaw (zMap ω) (ξMap ω)) ⁻¹' s =
          ⋃ z : Fin (K + 1) → CrowdConfig V N,
            (zMap ⁻¹' {z}) ∩ (ξMap ⁻¹' (stepRaw z ⁻¹' s)) by
        ext ω
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ ⟨zMap ω, rfl, h⟩, fun ⟨z, hz, h⟩ ↦ hz ▸ h⟩]
      exact MeasurableSet.iUnion fun z ↦
        (hz_meas (measurableSet_singleton z)).inter (hξ_meas (hstepRaw_meas z hs))
    have heq_approx : approxK K = fun ω ↦
        if GoodArrivals ω.2 then stepRaw (zMap ω) (ξMap ω) else basePath ω := by
      funext ω
      dsimp only [approxK, stepRaw, zMap, ξMap]
      by_cases hgood : GoodArrivals ω.2
      · have hpos : ∀ j : Fin K, 0 < ω.2 j.1 := fun j ↦ hgood.pos j.1
        split_ifs
        rfl
      · split_ifs
        rfl
    rw [heq_approx]
    exact Measurable.ite hgood_meas hraw_meas hbase_meas
  have htend : ∀ ω : CrowdSampleSpace V N,
      Tendsto (fun K ↦ approxK K ω) atTop (𝓝 (crowdScaledPath N ω)) := by
    intro ω
    by_cases hgood : GoodArrivals ω.2
    · rw [SkorokhodSpace.tendsto_iff_forall_skorokhodCostAt]
      intro T ε hε
      obtain ⟨K₀, hK₀⟩ := (tendsto_atTop.mp hgood.tendsto ((T : ℝ) + 1)).exists_forall_of_atTop
      refine eventually_atTop.mpr ⟨K₀, fun K hK ↦ ⟨OrderIso.refl ℝ≥0, ?_⟩⟩
      have hT_lt : (T : ℝ) < arrivalSum K ω.2 := by linarith [hK₀ K hK]
      have hagree : ∀ t ≤ T, approxK K ω t = crowdScaledPath N ω t := by
        intro t ht
        have ht_lt : (t : ℝ) < arrivalSum K ω.2 := (NNReal.coe_le_coe.mpr ht).trans_lt hT_lt
        have hj_eq : arrivalEpochCount arrivalSum (t : ℝ) ω.2 < K := by
          by_contra! hle
          have hsm : Monotone (fun j ↦ arrivalSum j ω.2) := monotone_nat_of_le_succ fun j ↦ by
            rw [arrivalSum_succ]; linarith [hgood.pos j]
          have hle_sum := hsm hle
          have hbdd : BddAbove {j : ℕ | arrivalSum j ω.2 ≤ (t : ℝ)} :=
            ⟨K, fun j (hj : arrivalSum j ω.2 ≤ (t : ℝ)) ↦ by
              by_contra! hgt
              linarith [hsm hgt.le, ht_lt]⟩
          have h0 : 0 ∈ {j : ℕ | arrivalSum j ω.2 ≤ (t : ℝ)} := by
            simp [arrivalSum_zero, t.coe_nonneg]
          have hmem : arrivalSum (arrivalEpochCount arrivalSum (t : ℝ) ω.2) ω.2 ≤ (t : ℝ) := by
            rw [arrivalEpochCount_apply]
            exact Nat.sSup_mem ⟨0, h0⟩ hbdd
          linarith
        let j : Fin K := ⟨arrivalEpochCount arrivalSum (t : ℝ) ω.2, hj_eq⟩
        have hbdd : BddAbove {m : ℕ | arrivalSum m ω.2 ≤ (t : ℝ)} := by
          have hsm : Monotone (fun m ↦ arrivalSum m ω.2) := monotone_nat_of_le_succ fun m ↦ by
            rw [arrivalSum_succ]; linarith [hgood.pos m]
          exact ⟨K, fun m (hm : arrivalSum m ω.2 ≤ (t : ℝ)) ↦ by
            by_contra! hgt; linarith [hsm hgt.le, ht_lt]⟩
        have h0 : 0 ∈ {m : ℕ | arrivalSum m ω.2 ≤ (t : ℝ)} := by
          simp [arrivalSum_zero, t.coe_nonneg]
        have h1 : arrivalSum j.1 ω.2 ≤ (t : ℝ) := by
          dsimp only [j]
          rw [arrivalEpochCount_apply]
          exact Nat.sSup_mem ⟨0, h0⟩ hbdd
        have h2 : (t : ℝ) < arrivalSum (j.1 + 1) ω.2 := by
          dsimp only [j]
          rw [arrivalEpochCount_apply]
          by_contra! hle
          exact Nat.not_succ_le_self _ (le_csSup hbdd hle)
        have h1' : arrivalSumFin K j.1 (fun i ↦ ω.2 i.1) ≤ (t : ℝ) := by
          rwa [arrivalSumFin_eq_arrivalSum K ω.2 j.isLt.le]
        have h2' : (t : ℝ) < arrivalSumFin K (j.1 + 1) (fun i ↦ ω.2 i.1) := by
          rwa [arrivalSumFin_eq_arrivalSum K ω.2 j.isLt]
        dsimp only [approxK]
        simp only [hgood, ↓reduceDIte]
        rw [stepPathK_apply_lt K _ _ (fun i ↦ hgood.pos i.1) h1' h2',
          crowdScaledPath_apply, crowdCTMCRaw_of_good N hgood t]
        rfl
      rw [SkorokhodSpace.skorokhodCostAt_lt_iff]
      refine ⟨by simpa using hε, ?_⟩
      have h0 : SkorokhodSpace.distSupAt (crowdScaledPath N ω) (approxK K ω)
          (OrderIso.refl ℝ≥0) T ≤ 0 :=
        SkorokhodSpace.distSupAt_le fun t ht ↦ by
          rw [OrderIso.refl_apply, hagree t ht, dist_self]
      exact h0.trans_lt hε
    · have hconst : ∀ K, approxK K ω = crowdScaledPath N ω := fun K ↦ by
        ext t i
        dsimp only [approxK]
        simp only [hgood, ↓reduceDIte]
        rw [crowdScaledPath_apply, crowdCTMCRaw_of_not_good N hgood t]
        rfl
      simp_rw [hconst]
      exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr htend)

/-- Point evaluation `ω ↦ crowdCTMCRaw N ω t` is measurable for every `t : ℝ≥0`. -/
theorem measurable_crowdCTMCRaw (N : ℕ+) (t : ℝ≥0) :
    Measurable (fun ω : CrowdSampleSpace V N ↦ crowdCTMCRaw N ω t) := by
  classical
  have hsm : Measurable (crowdScaledPath (V := V) N) := measurable_crowdScaledPath N
  have hev := SkorokhodSpace.measurable_comp_eval_of_secondCountable hsm t
  have hinj : Function.Injective (scaleConfig V N) := scaleConfig_injective V N
  intro s _
  have hpre : (fun ω : CrowdSampleSpace V N ↦ crowdCTMCRaw N ω t) ⁻¹' s =
      (fun ω : CrowdSampleSpace V N ↦ crowdScaledPath N ω t) ⁻¹' (scaleConfig V N '' s) := by
    ext ω
    simp [crowdScaledPath_apply, hinj.mem_set_image]
  rw [hpre]
  have hfin : (scaleConfig V N '' s).Finite := Set.toFinite _
  exact hev hfin.measurableSet

end SkorokhodMeasurability

end Papers.arxiv_1009_5021
