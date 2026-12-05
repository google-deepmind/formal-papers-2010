module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Radon partitions in convexity
   spaces", arXiv:1009.2384 (v1), https://arxiv.org/abs/1009.2384. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1009_2384.UpperBoundLemmas

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Main `O(k^2 log^2 k)` Radon Upper Bound (`arXiv:1009.2384v1`, Section 3)

Formalizes Theorem 1 (`eckhoff.tex:127-134, 497-571`) and its `k = 1` counterexample under standard
Lean axioms:

- `thmklogk_false_at_one`: refutes the unguarded `k ≥ 1` statement on the discrete space on
  `Fin 1` (`r₂ = 2`, `r₁ = 1 > c · 1² · log(1)² = 0`).
- `radonNumber_le_const_mul_sq_mul_log_sq`: proves the repaired `k ≥ 2` upper bound
  `r_k ≤ c(r₂) * k^2 * (log k)^2` across `r₂ = 1`, `r₂ ≤ 3` (directly via Lemma 12 /
  `radonNumber_pow_two_le`), small `k < 2 * r₂ - 3`, and the full Kruskal–Katona / `r`-good /
  Turán / Alon–Sudakov / `(N5)`-for-`t = 2` nerve argument for `k ≥ 2 * r₂ - 3`.
-/

public section

namespace Papers.arxiv_1009_2384

open Set Finset
open scoped Function

section AnalyticAndBinomialHelpers

private lemma one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at h
    have hp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
      have h1 : (-(1 / 2 : ℝ) + 1) * Real.exp (1 / 2 : ℝ) ≤
          (Real.exp (1 / 2 : ℝ))⁻¹ * Real.exp (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right h hp.le
      rw [inv_mul_cancel₀ hp.ne'] at h1
      linarith
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at hlog

private lemma one_le_sq_mul_log_sq {k : ℕ} (hk : 2 ≤ k) :
    (1 : ℝ) ≤ (k : ℝ) ^ 2 * (Real.log k) ^ 2 := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) :=
    one_half_le_log_two.trans (Real.log_le_log (by norm_num) hk2)
  have h1 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk2]
  have h2 : (1 / 4 : ℝ) ≤ (Real.log (k : ℝ)) ^ 2 := by nlinarith only [hlogk]
  nlinarith only [h1, h2]

private lemma pow_sub_pow_le {d : ℕ} (hd : 1 ≤ d) {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    x ^ d - y ^ d ≤ (d : ℝ) * x ^ (d - 1) * (x - y) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction k with
  | zero => simp
  | succ k ih =>
    have hx : 0 ≤ x := hy.trans hyx
    have hpow : x ^ (k + 1) = x * x ^ k := pow_succ' x k
    calc x ^ (k + 1 + 1) - y ^ (k + 1 + 1)
        = (x - y) * x ^ (k + 1) + y * (x ^ (k + 1) - y ^ (k + 1)) := by ring
      _ ≤ (x - y) * x ^ (k + 1) + x * ((k + 1 : ℕ) * x ^ k * (x - y)) := by
          gcongr
          · exact sub_nonneg.mpr (pow_le_pow_left₀ hy hyx _)
          · exact ih
      _ = ((k + 1 + 1 : ℕ) : ℝ) * x ^ (k + 1 + 1 - 1) * (x - y) := by
          rw [Nat.add_sub_cancel]; push_cast; rw [hpow]; ring

private lemma prod_range_sub_prod_range_le :
    ∀ (q : ℕ) {a b : ℕ → ℝ} {M δ : ℝ}, 0 ≤ M → 0 ≤ δ →
      (∀ i < q, 0 ≤ b i) → (∀ i < q, b i ≤ a i) →
      (∀ i < q, a i ≤ M) → (∀ i < q, a i - b i ≤ δ) →
      (∏ i ∈ range q, a i) - (∏ i ∈ range q, b i) ≤ (q : ℝ) * δ * M ^ (q - 1)
  | 0, _, _, _, _, _, _, _, _, _, _ => by simp
  | 1, a, b, M, δ, _, hδ, _, _, _, hdiff => by
    simpa using hdiff 0 Nat.one_pos
  | q + 2, a, b, M, δ, hM, hδ, hb, hba, haM, hdiff => by
    have ih := prod_range_sub_prod_range_le (q + 1) hM hδ
      (fun i hi ↦ hb i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hba i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ haM i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hdiff i (Nat.lt_succ_of_lt hi))
    have hprod_le : ∏ i ∈ range (q + 1), a i ≤ M ^ (q + 1) := by
      calc ∏ i ∈ range (q + 1), a i
          ≤ ∏ _i ∈ range (q + 1), M :=
            Finset.prod_le_prod₀ (fun i hi ↦
              (hb i (Nat.lt_succ_of_lt (mem_range.mp hi))).trans
                (hba i (Nat.lt_succ_of_lt (mem_range.mp hi))))
              fun i hi ↦ haM i (Nat.lt_succ_of_lt (mem_range.mp hi))
        _ = M ^ (q + 1) := by rw [prod_const, card_range]
    have hprod_diff_nn : 0 ≤ (∏ i ∈ range (q + 1), a i) - (∏ i ∈ range (q + 1), b i) :=
      sub_nonneg.mpr <| Finset.prod_le_prod₀
        (fun i hi ↦ hb i (Nat.lt_succ_of_lt (mem_range.mp hi)))
        (fun i hi ↦ hba i (Nat.lt_succ_of_lt (mem_range.mp hi)))
    have haq : a (q + 1) ≤ M := haM (q + 1) (Nat.lt_succ_self _)
    have hbq_nn : 0 ≤ b (q + 1) := hb (q + 1) (Nat.lt_succ_self _)
    have hbq_le : b (q + 1) ≤ M := (hba (q + 1) (Nat.lt_succ_self _)).trans haq
    have hdq : a (q + 1) - b (q + 1) ≤ δ := hdiff (q + 1) (Nat.lt_succ_self _)
    calc (∏ i ∈ range (q + 2), a i) - (∏ i ∈ range (q + 2), b i)
        = (a (q + 1) - b (q + 1)) * (∏ i ∈ range (q + 1), a i) +
            b (q + 1) * ((∏ i ∈ range (q + 1), a i) - (∏ i ∈ range (q + 1), b i)) := by
          rw [prod_range_succ a (q + 1), prod_range_succ b (q + 1)]; ring
      _ ≤ δ * M ^ (q + 1) + M * (((q + 1 : ℕ) : ℝ) * δ * M ^ q) := by
          gcongr
          · exact Finset.prod_nonneg fun i hi ↦
              (hb i (Nat.lt_succ_of_lt (mem_range.mp hi))).trans
                (hba i (Nat.lt_succ_of_lt (mem_range.mp hi)))
          · simpa using ih
      _ = ((q + 2 : ℕ) : ℝ) * δ * M ^ (q + 2 - 1) := by
          rw [show q + 2 - 1 = q + 1 from rfl, pow_succ']; push_cast; ring

private lemma chooseReal_eq_prod (t : ℝ) (r : ℕ) :
    Ring.choose t r = (∏ i ∈ range r, (t - i)) / r.factorial := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose t r
  rw [show (descPochhammer ℤ r).smeval t = ∏ i ∈ range r, (t - i) by
    rw [← Polynomial.aeval_eq_smeval, Polynomial.aeval_def, algebraMap_int_eq,
      ← Polynomial.eval_map, descPochhammer_map, descPochhammer_eval_eq_prod_range],
    nsmul_eq_mul] at h
  rw [eq_div_iff (Nat.cast_ne_zero.mpr r.factorial_ne_zero), mul_comm, h]

private lemma chooseReal_nonneg {t : ℝ} {r : ℕ} (hr : (r : ℝ) ≤ t) : 0 ≤ Ring.choose t r := by
  rw [chooseReal_eq_prod]
  refine div_nonneg (Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr ?_) (Nat.cast_nonneg _)
  have hi' : (i : ℝ) ≤ r := Nat.cast_le.mpr (mem_range.mp hi).le
  linarith

private lemma chooseReal_strictMono {r : ℕ} (hr : 1 ≤ r) {a b : ℝ} (ha : (r : ℝ) ≤ a)
    (hab : a < b) : 0 < Ring.choose a r ∧ Ring.choose a r < Ring.choose b r := by
  rw [chooseReal_eq_prod, chooseReal_eq_prod]
  have hfac : (0 : ℝ) < r.factorial := Nat.cast_pos.mpr r.factorial_pos
  have hpos : 0 < ∏ i ∈ range r, (a - i) := Finset.prod_pos fun i hi ↦ by
    have hi' : (i : ℝ) < r := Nat.cast_lt.mpr (mem_range.mp hi)
    linarith
  have hlt : ∏ i ∈ range r, (a - i) < ∏ i ∈ range r, (b - i) :=
    Finset.prod_lt_prod₀ (fun i hi ↦ by
      have hi' : (i : ℝ) < r := Nat.cast_lt.mpr (mem_range.mp hi)
      linarith) (fun i _ ↦ by linarith) ⟨0, mem_range.mpr hr, by linarith⟩
  exact ⟨div_pos hpos hfac, div_lt_div_of_pos_right hlt hfac⟩

private lemma prod_range_sub_eq_factorial (a : ℕ) :
    ∏ i ∈ range a, (a - i) = a.factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [prod_range_succ']
    have heq : ∏ i ∈ range a, (a + 1 - (i + 1)) = ∏ i ∈ range a, (a - i) :=
      prod_congr rfl fun i _ ↦ Nat.succ_sub_succ a i
    rw [heq, ih, Nat.sub_zero, Nat.factorial_succ, mul_comm]

private lemma choose_ge_div_pow {n a : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    ((n : ℝ) / (a : ℝ)) ^ a ≤ (n.choose a : ℝ) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hfac : (∏ i ∈ range a, ((a : ℝ) - i)) = (a.factorial : ℝ) := by
    have hnat : ((∏ i ∈ range a, (a - i) : ℕ) : ℝ) = (a.factorial : ℝ) := by
      exact_mod_cast prod_range_sub_eq_factorial a
    rw [Nat.cast_prod] at hnat
    convert hnat using 2 with i hi
    exact (Nat.cast_sub (mem_range.mp hi).le).symm
  rw [← Ring.choose_natCast (R := ℝ), chooseReal_eq_prod, ← hfac, ← Finset.prod_div_distrib]
  calc ((n : ℝ) / (a : ℝ)) ^ a
      = ∏ _i ∈ range a, ((n : ℝ) / (a : ℝ)) := by rw [prod_const, card_range]
    _ ≤ ∏ i ∈ range a, (((n : ℝ) - i) / ((a : ℝ) - i)) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
        have hi_lt : (i : ℝ) < a := Nat.cast_lt.mpr (mem_range.mp hi)
        have hden : 0 < (a : ℝ) - i := sub_pos.mpr hi_lt
        rw [div_le_div_iff₀ ha_pos hden]
        have hanR : (a : ℝ) ≤ n := by exact_mod_cast han
        nlinarith only [hi_lt, hanR]

private lemma choose_le_pow_div_factorial (n s : ℕ) :
    (n.choose s : ℝ) ≤ (n : ℝ) ^ s / (s.factorial : ℝ) := by
  rw [← Ring.choose_natCast (R := ℝ), chooseReal_eq_prod]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  by_cases hsn : s ≤ n
  · calc ∏ i ∈ range s, ((n : ℝ) - i)
        ≤ ∏ _i ∈ range s, (n : ℝ) := Finset.prod_le_prod₀
          (fun i hi ↦ sub_nonneg.mpr (Nat.cast_le.mpr ((mem_range.mp hi).le.trans hsn)))
          fun _ _ ↦ sub_le_self _ (Nat.cast_nonneg _)
      _ = (n : ℝ) ^ s := by rw [prod_const, card_range]
  · have h0 : n.choose s = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hsn)
    have hlhs : (∏ i ∈ range s, ((n : ℝ) - i)) / (s.factorial : ℝ) = 0 := by
      rw [← chooseReal_eq_prod, Ring.choose_natCast, h0, Nat.cast_zero]
    have hfac_ne : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
    rw [div_eq_zero_iff] at hlhs
    rw [hlhs.resolve_right hfac_ne]
    positivity

end AnalyticAndBinomialHelpers

section CombinatorialHelpers

private lemma mem_shadow_iterate_subset {α : Type*} [DecidableEq α] :
    ∀ (j : ℕ) {A B : Finset α}, A ∈ Finset.shadow^[j] {B} → A ⊆ B
  | 0, _, _, h => by
    simp only [Function.iterate_zero, id_eq, Finset.mem_singleton] at h
    exact h ▸ Finset.Subset.refl _
  | j + 1, A, B, h => by
    rw [Function.iterate_succ_apply', Finset.mem_shadow_iff] at h
    obtain ⟨C, hC, x, _, rfl⟩ := h
    exact (Finset.erase_subset x C).trans (mem_shadow_iterate_subset j hC)

private lemma finset_partition_sizes {α : Type*} [DecidableEq α] :
    ∀ (d : ℕ) (w : Fin d → ℕ) (R : Finset α), #R = ∑ i : Fin d, w i →
      ∃ E : Fin d → Finset α, Pairwise (Disjoint on E) ∧ (∀ i, #(E i) = w i) ∧
        Finset.univ.biUnion E = R
  | 0, _, R, hR => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.card_eq_zero] at hR
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
    ext x
    simp [hR]
  | d + 1, w, R, hR => by
    rw [Fin.sum_univ_succ] at hR
    have hw0 : w 0 ≤ #R := hR ▸ Nat.le_add_right _ _
    obtain ⟨E₀, hE₀R, hE₀card⟩ := Finset.exists_subset_card_eq hw0
    have hrest : #(R \ E₀) = ∑ i : Fin d, w i.succ := by
      rw [Finset.card_sdiff_of_subset hE₀R, hR, hE₀card, Nat.add_sub_cancel_left]
    obtain ⟨E', hE'disj, hE'card, hE'union⟩ :=
      finset_partition_sizes d (fun i ↦ w i.succ) (R \ E₀) hrest
    refine ⟨Fin.cons E₀ E', ?_, ?_, ?_⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j' =>
          have hsub : E' j' ⊆ R \ E₀ := hE'union ▸ Finset.subset_biUnion_of_mem E' (mem_univ j')
          exact Finset.disjoint_left.mpr fun x hx0 hxj ↦ (Finset.mem_sdiff.mp (hsub hxj)).2 hx0
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          have hsub : E' i' ⊆ R \ E₀ := hE'union ▸ Finset.subset_biUnion_of_mem E' (mem_univ i')
          exact Finset.disjoint_right.mpr fun x hx0 hxi ↦ (Finset.mem_sdiff.mp (hsub hxi)).2 hx0
        | succ j' => exact hE'disj fun h ↦ hij (congrArg Fin.succ h)
    · intro i
      cases i using Fin.cases with
      | zero => exact hE₀card
      | succ i' => exact hE'card i'
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ,
        Fin.cons_zero, Fin.cons_succ]
      constructor
      · rintro (hx0 | ⟨i', hxi⟩)
        · exact hE₀R hx0
        · have hxmem : x ∈ Finset.univ.biUnion E' := mem_biUnion.mpr ⟨i', mem_univ i', hxi⟩
          exact Finset.sdiff_subset (hE'union ▸ hxmem)
      · intro hxR
        by_cases hx0 : x ∈ E₀
        · exact Or.inl hx0
        · have hxsdiff : x ∈ Finset.univ.biUnion E' := hE'union ▸ mem_sdiff.mpr ⟨hxR, hx0⟩
          obtain ⟨i', _, hxi⟩ := mem_biUnion.mp hxsdiff
          exact Or.inr ⟨i', hxi⟩

private lemma card_filter_not_injective_le {α : Type*} [DecidableEq α] (U : Finset α)
    (d : ℕ) :
    #((Fintype.piFinset fun _ : Fin d ↦ U).filter fun S : Fin d → α ↦
      ¬ Function.Injective S) ≤ d * d * (#U) ^ (d - 1) := by
  classical
  let pairs : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hsub : ((Fintype.piFinset fun _ : Fin d ↦ U).filter fun S : Fin d → α ↦
      ¬ Function.Injective S) ⊆
      pairs.biUnion fun p ↦ (Fintype.piFinset fun _ : Fin d ↦ U).filter fun S ↦ S p.1 = S p.2 := by
    intro S hS
    rw [Finset.mem_filter] at hS
    have hnot := hS.2
    rw [Function.Injective] at hnot
    push Not at hnot
    obtain ⟨i, j, hij, hne⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
      Finset.mem_filter.mpr ⟨hS.1, hij⟩⟩
  have hfib : ∀ p ∈ pairs,
      #((Fintype.piFinset fun _ : Fin d ↦ U).filter fun S ↦ S p.1 = S p.2) ≤ (#U) ^ (d - 1) := by
    rintro ⟨i, j⟩ hp
    have hij : i ≠ j := (Finset.mem_filter.mp hp).2
    let rest := Fintype.piFinset fun _ : {u : Fin d // u ≠ i} ↦ U
    let f : (Fin d → α) → ({u : Fin d // u ≠ i} → α) := fun S u ↦ S u.1
    have himg : ((Fintype.piFinset fun _ : Fin d ↦ U).filter fun S ↦ S i = S j).image f ⊆
        rest := by
      intro g hg
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hg
      rw [Fintype.mem_piFinset]
      intro u
      exact (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hS).1) u.1
    have hinj : Set.InjOn f
        (((Fintype.piFinset fun _ : Fin d ↦ U).filter fun S ↦ S i = S j : Finset _) :
          Set (Fin d → α)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have h1 : S₁ i = S₁ j := (Finset.mem_filter.mp (Finset.mem_coe.mp hS₁)).2
      have h2 : S₂ i = S₂ j := (Finset.mem_filter.mp (Finset.mem_coe.mp hS₂)).2
      funext u
      by_cases hu : u = i
      · subst hu; rw [h1, h2]; exact congrFun heq ⟨j, hij.symm⟩
      · exact congrFun heq ⟨u, hu⟩
    have hcard_rest : #rest = (#U) ^ (d - 1) := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_subtype_eq i]
    calc #((Fintype.piFinset fun _ : Fin d ↦ U).filter fun S ↦ S i = S j)
        = #(((Fintype.piFinset fun _ : Fin d ↦ U).filter fun S ↦ S i = S j).image f) :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ #rest := Finset.card_le_card himg
      _ = (#U) ^ (d - 1) := hcard_rest
  have hpairs_le : #pairs ≤ d * d :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Fintype.card_prod])
  calc #((Fintype.piFinset fun _ : Fin d ↦ U).filter fun S : Fin d → α ↦
          ¬ Function.Injective S)
      ≤ #(pairs.biUnion fun p ↦
          (Fintype.piFinset fun _ : Fin d ↦ U).filter fun S ↦ S p.1 = S p.2) :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ pairs, #((Fintype.piFinset fun _ : Fin d ↦ U).filter fun S ↦ S p.1 = S p.2) :=
        Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ pairs, (#U) ^ (d - 1) := Finset.sum_le_sum hfib
    _ = #pairs * (#U) ^ (d - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ d * d * (#U) ^ (d - 1) := Nat.mul_le_mul_right _ hpairs_le

private lemma nerve_join_ind {X : Type*} {C : Convex.ClosureSpace X} {P : Finset X}
    {r₂ d k : ℕ} (hr₂ : C.radonNumber 2 ≤ (r₂ : ℕ∞)) (hrd : r₂ < d) (S : Fin k → Finset X)
    (hbase : ∀ I : Finset (Fin k), #I = d →
      ∃ F ∈ nerve C (P : Set X), ∀ i ∈ I, (S i : Set X) ∈ F) :
    ∀ (m : ℕ) (I : Finset (Fin k)), d ≤ #I → #I = m →
      ∃ F ∈ nerve C (P : Set X), ∀ i ∈ I, (S i : Set X) ∈ F
  | 0, _, hd, hm => by omega
  | m + 1, I, hd, hm => by
    classical
    by_cases hdm : m + 1 = d
    · exact hbase I (hm.trans hdm)
    · have hdm_gt : d ≤ m := by omega
      have hrI : r₂ ≤ #I := by omega
      obtain ⟨R₀, hR₀I, hR₀card⟩ := Finset.exists_subset_card_eq hrI
      have hsub_ih : ∀ x ∈ R₀, ∃ F ∈ nerve C (P : Set X), ∀ i ∈ I.erase x, (S i : Set X) ∈ F :=
        fun x hx ↦ nerve_join_ind hr₂ hrd S hbase m (I.erase x) (by
          rw [Finset.card_erase_of_mem (hR₀I hx), hm]; exact hdm_gt) (by
          rw [Finset.card_erase_of_mem (hR₀I hx), hm, Nat.add_sub_cancel])
      choose F hF_nerve hF_mem using hsub_ih
      let R₀_att : Finset (Set (Set X)) := R₀.attach.image fun x ↦ F x.1 x.2
      by_cases hcard : #R₀_att < r₂
      · have hlt : #R₀_att < #R₀.attach := by rw [Finset.card_attach, hR₀card]; exact hcard
        have hmaps : Set.MapsTo (fun x : {x // x ∈ R₀} ↦ F x.1 x.2)
            (R₀.attach : Set {x // x ∈ R₀}) (R₀_att : Set (Set (Set X))) :=
          fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, Finset.mem_coe.mp hx, rfl⟩)
        obtain ⟨x, -, y, -, hxy_ne, heq⟩ :=
          Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
        refine ⟨F x.1 x.2, hF_nerve x.1 x.2, fun i hi ↦ ?_⟩
        by_cases hix : i = x.1
        · have hiy : i ≠ y.1 := fun h ↦ hxy_ne (Subtype.ext (hix.symm.trans h))
          rw [heq]
          exact hF_mem y.1 y.2 i (Finset.mem_erase.mpr ⟨hiy, hi⟩)
        · exact hF_mem x.1 x.2 i (Finset.mem_erase.mpr ⟨hix, hi⟩)
      · have hR₀_card_eq : #R₀_att = r₂ := by
          have hle : #R₀_att ≤ #R₀.attach := Finset.card_image_le
          rw [Finset.card_attach, hR₀card] at hle
          omega
        have hR₀_sub : (R₀_att : Set (Set (Set X))) ⊆ nerve C (P : Set X) := by
          rintro _ hmem
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
          exact hF_nerve x.1 x.2
        obtain ⟨fparts, hfdisj, hfunion, _, hfnerve⟩ :=
          isNerveInterUnion_iff.mp (nerve_isNerveInterUnion_two C (P : Set X) hr₂)
            R₀_att hR₀_card_eq hR₀_sub
        refine ⟨⋃ j : Fin 2, ⋂₀ fparts j, hfnerve, fun i hi ↦ ?_⟩
        by_cases hiR : i ∈ R₀
        · have hFi_mem : F i hiR ∈ (R₀_att : Set (Set (Set X))) :=
            Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨i, hiR⟩, Finset.mem_attach _ _, rfl⟩)
          rw [← hfunion, Set.mem_iUnion] at hFi_mem
          obtain ⟨j₀, hj₀⟩ := hFi_mem
          let j₁ : Fin 2 := if j₀ = 0 then 1 else 0
          have hj_ne : j₀ ≠ j₁ := by fin_cases j₀ <;> decide
          refine Set.mem_iUnion.mpr ⟨j₁, Set.mem_sInter.mpr fun G hG ↦ ?_⟩
          have hGR : G ∈ (R₀_att : Set (Set (Set X))) := hfunion ▸ Set.mem_iUnion.mpr ⟨j₁, hG⟩
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hGR)
          have hx_ne : x.1 ≠ i := fun heq ↦
            Set.disjoint_left.mp (hfdisj hj_ne) hj₀ (heq ▸ hG)
          exact hF_mem x.1 x.2 i (Finset.mem_erase.mpr ⟨hx_ne.symm, hi⟩)
        · refine Set.mem_iUnion.mpr ⟨0, Set.mem_sInter.mpr fun G hG ↦ ?_⟩
          have hGR : G ∈ (R₀_att : Set (Set (Set X))) := hfunion ▸ Set.mem_iUnion.mpr ⟨0, hG⟩
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hGR)
          have hx_ne : x.1 ≠ i := fun heq ↦ hiR (heq ▸ x.2)
          exact hF_mem x.1 x.2 i (Finset.mem_erase.mpr ⟨hx_ne.symm, hi⟩)

end CombinatorialHelpers

section MainUpperBound

private def bukhDim (r : ℕ) : ℕ := 2 * r - 3

private noncomputable def bukhQ (r : ℕ) : ℕ := r ^ (1 + Nat.clog 2 r)

private noncomputable def bukhD (r : ℕ) : ℕ := bukhDim r * bukhQ r

private noncomputable def bukhC2 (r : ℕ) : ℝ :=
  1 / ((bukhD r : ℝ) * 2 ^ bukhD r * ((bukhD r).factorial : ℝ))

private noncomputable def bukhMr (r : ℕ) : ℝ := (bukhQ r : ℝ) * (1 / bukhC2 r + 2)

private noncomputable def bukhCr (r : ℕ) : ℝ :=
  (bukhDim r : ℝ) ^ 2 + (2 ^ (bukhDim r * bukhDim r) : ℝ)

private noncomputable def bukhC4 (r : ℕ) : ℝ :=
  max (2 * (bukhD r : ℝ)) (16 * bukhCr r * (bukhMr r) ^ 2)

private noncomputable def bukhConst (r : ℕ) : ℝ :=
  if r ≤ 3 then 12
  else max ((r : ℝ) ^ Nat.clog 2 (bukhDim r)) (bukhC4 r + 1)

private lemma bukhDim_eq (r : ℕ) : bukhDim r = 2 * r - 3 := rfl

private lemma bukhDim_ge_five {r : ℕ} (hr : 4 ≤ r) : 5 ≤ bukhDim r := by
  dsimp [bukhDim]; omega

private lemma bukhDim_le_pow {r : ℕ} : bukhDim r ≤ 2 ^ (1 + Nat.clog 2 r) := by
  have h1 : r ≤ 2 ^ Nat.clog 2 r := Nat.le_pow_clog (by decide : 1 < 2) r
  have h2 : 2 ^ (1 + Nat.clog 2 r) = 2 * 2 ^ Nat.clog 2 r := by rw [Nat.add_comm, pow_succ']
  dsimp [bukhDim]; omega

private lemma bukhQ_ge_64 {r : ℕ} (hr : 4 ≤ r) : 64 ≤ bukhQ r := by
  have hclog : 2 ≤ Nat.clog 2 r := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)
  have ht : 3 ≤ 1 + Nat.clog 2 r := by omega
  dsimp [bukhQ]
  calc 64 = 4 ^ 3 := by decide
    _ ≤ r ^ 3 := Nat.pow_le_pow_left hr 3
    _ ≤ r ^ (1 + Nat.clog 2 r) := Nat.pow_le_pow_right (by omega) ht

private lemma bukhQ_ge_self {r : ℕ} (hr : 1 ≤ r) : r ≤ bukhQ r := by
  dsimp [bukhQ]
  calc r = r ^ 1 := (pow_one r).symm
    _ ≤ r ^ (1 + Nat.clog 2 r) := Nat.pow_le_pow_right hr (Nat.le_add_right 1 _)

private lemma bukhD_ge_320 {r : ℕ} (hr : 4 ≤ r) : 320 ≤ bukhD r := by
  have h5 := bukhDim_ge_five hr
  have h64 := bukhQ_ge_64 hr
  dsimp [bukhD]; nlinarith only [h5, h64]

private lemma bukhC2_pos {r : ℕ} (hr : 4 ≤ r) : 0 < bukhC2 r := by
  have hD : (0 : ℝ) < bukhD r := by
    exact_mod_cast (by have := bukhD_ge_320 hr; omega : 0 < bukhD r)
  dsimp [bukhC2]
  positivity

private lemma bukhC2_le_one_fourth {r : ℕ} (hr : 4 ≤ r) : bukhC2 r ≤ 1 / 4 := by
  dsimp [bukhC2]
  have hDR : (320 : ℝ) ≤ bukhD r := by exact_mod_cast bukhD_ge_320 hr
  have h2D : (1 : ℝ) ≤ 2 ^ bukhD r := one_le_pow₀ (by norm_num)
  have hDf : (1 : ℝ) ≤ (bukhD r).factorial := by exact_mod_cast (bukhD r).factorial_pos
  have h1 : (320 : ℝ) ≤ (bukhD r : ℝ) * 2 ^ bukhD r := by nlinarith only [hDR, h2D]
  have hden : (4 : ℝ) ≤ (bukhD r : ℝ) * 2 ^ bukhD r * ((bukhD r).factorial : ℝ) := by
    nlinarith only [h1, hDf]
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden

private lemma bukhCr_ge_25 {r : ℕ} (hr : 4 ≤ r) : (25 : ℝ) ≤ bukhCr r := by
  have hd5 : (5 : ℝ) ≤ bukhDim r := by exact_mod_cast bukhDim_ge_five hr
  dsimp [bukhCr]
  have h2 : (0 : ℝ) ≤ (2 ^ (bukhDim r * bukhDim r) : ℝ) := by positivity
  nlinarith only [hd5, h2]

private lemma bukhConst_pos (r : ℕ) : 0 < bukhConst r := by
  dsimp only [bukhConst]
  split_ifs
  · norm_num
  · have hC4 : (0 : ℝ) ≤ bukhC4 r :=
      le_trans (by positivity : (0 : ℝ) ≤ 2 * (bukhD r : ℝ)) (le_max_left _ _)
    exact lt_max_of_lt_right (by linarith)

private lemma card_nerveTuple_q_lb {X : Type*} (C : Convex.ClosureSpace X) {r n : ℕ}
    (hr : 4 ≤ r) (hr₂ : C.radonNumber 2 = (r : ℕ∞)) (hn_2D : 2 * bukhD r ≤ n)
    {P : Finset X} (hP : #P = n) (T : Finset (Fin (bukhDim r) → Finset X))
    (hT_spec : ∀ S, S ∈ T ↔ (∀ i, S i ⊆ P ∧ #(S i) = bukhQ r) ∧
      Set.range (fun i ↦ (S i : Set X)) ∈ nerve C (P : Set X)) :
    (n.choose (bukhQ r) : ℝ) ^ (bukhDim r) -
      (Ring.choose ((1 - bukhC2 r) * (n : ℝ)) (bukhQ r)) ^ (bukhDim r) ≤ (#T : ℝ) := by
  classical
  let d := bukhDim r
  let q := bukhQ r
  let D := bukhD r
  let c₂ := bukhC2 r
  have hD_eq : D = d * q := rfl
  have hd_le_pow : d ≤ 2 ^ (1 + Nat.clog 2 r) := bukhDim_le_pow
  have hd5 : 5 ≤ d := bukhDim_ge_five hr
  have hq64 : 64 ≤ q := bukhQ_ge_64 hr
  have hD320 : 320 ≤ D := bukhD_ge_320 hr
  have hc2_pos : 0 < c₂ := bukhC2_pos hr
  have hc2_le : c₂ ≤ 1 / 4 := bukhC2_le_one_fourth hr
  have hn_choose_D_le_T : n.choose D ≤ #T := by
    have hchoose : ∀ P₀ ∈ P.powersetCard D, ∃ S ∈ T, Finset.univ.biUnion S = P₀ := by
      intro P₀ hP₀
      rw [Finset.mem_powersetCard] at hP₀
      have hqP₀ : q ≤ #P₀ := by rw [hP₀.2, hD_eq]; exact Nat.le_mul_of_pos_left q (by omega)
      obtain ⟨B₀, hB₀P₀, hB₀card⟩ := Finset.exists_subset_card_eq hqP₀
      obtain ⟨parts, hdisj, _, hsubB, hnerve⟩ :=
        nerve_pow_radon_two C hr₂.le (1 + Nat.clog 2 r) B₀ hB₀card
      let parts' : Fin d → Finset X := fun i ↦ parts (Fin.castLE hd_le_pow i)
      let U₀ : Finset X := Finset.univ.biUnion parts'
      have hparts'_disj : Pairwise (Disjoint on parts') := fun i j hij ↦
        hdisj fun h ↦ hij (Fin.castLE_injective hd_le_pow h)
      have hparts'_sub : ∀ i, parts' i ⊆ P₀ := fun i ↦ (hsubB _).trans hB₀P₀
      have hparts'_card_le : ∀ i, #(parts' i) ≤ q := fun i ↦ by
        rw [← hB₀card]; exact Finset.card_le_card (hsubB _)
      have hU₀_sub : U₀ ⊆ P₀ := Finset.biUnion_subset.mpr fun i _ ↦ hparts'_sub i
      have hU₀_card : #U₀ = ∑ i : Fin d, #(parts' i) :=
        Finset.card_biUnion fun i _ j _ hij ↦ hparts'_disj hij
      have hrem_card : #(P₀ \ U₀) = ∑ i : Fin d, (q - #(parts' i)) := by
        rw [Finset.card_sdiff_of_subset hU₀_sub, hP₀.2, hU₀_card]
        have hsum_q : ∑ _i : Fin d, q = d * q := by simp
        rw [hD_eq, ← hsum_q]
        have heq : ∑ i : Fin d, (q - #(parts' i)) + ∑ i : Fin d, #(parts' i) =
            ∑ _i : Fin d, q := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hparts'_card_le i)
        omega
      obtain ⟨E, _, hEcard, hEunion⟩ :=
        finset_partition_sizes d (fun i ↦ q - #(parts' i)) (P₀ \ U₀) hrem_card
      let S : Fin d → Finset X := fun i ↦ parts' i ∪ E i
      have hE_sub : ∀ i, E i ⊆ P₀ \ U₀ := fun i ↦
        hEunion ▸ Finset.subset_biUnion_of_mem E (Finset.mem_univ i)
      have hPE_disj : ∀ i j, Disjoint (parts' i) (E j) := fun i j ↦
        Finset.disjoint_left.mpr fun x hxp hxj ↦
          (Finset.mem_sdiff.mp (hE_sub j hxj)).2
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxp⟩)
      have hS_sub : ∀ i, S i ⊆ P := fun i ↦
        Finset.union_subset ((hparts'_sub i).trans hP₀.1)
          ((hE_sub i).trans (Finset.sdiff_subset.trans hP₀.1))
      have hS_card : ∀ i, #(S i) = q := fun i ↦ by
        dsimp only [S]
        rw [Finset.card_union_of_disjoint (hPE_disj i i), hEcard i,
          Nat.add_sub_cancel' (hparts'_card_le i)]
      have hS_nerve : Set.range (fun i ↦ (S i : Set X)) ∈ nerve C (P : Set X) := by
        have h1 : Set.range (fun i ↦ (parts' i : Set X)) ∈ nerve C (P : Set X) := by
          refine isNerveDownset_iff.mp (nerve_isNerveDownset C (P : Set X))
            (nerve_mono C (Finset.coe_subset.mpr (hB₀P₀.trans hP₀.1)) hnerve) ?_
          rintro _ ⟨i, rfl⟩
          exact ⟨Fin.castLE hd_le_pow i, rfl⟩
        have h2 := isNerveUpwardClosedOn_iff.mp (nerve_isNerveUpwardClosedOn C (P : Set X)) h1
        refine isNerveDownset_iff.mp (nerve_isNerveDownset C (P : Set X)) h2 ?_
        rintro _ ⟨i, rfl⟩
        rw [mem_hatFamilyOn_iff]
        exact ⟨Finset.coe_subset.mpr (hS_sub i), (parts' i : Set X), ⟨i, rfl⟩,
          Finset.coe_subset.mpr Finset.subset_union_left⟩
      refine ⟨S, (hT_spec S).mpr ⟨fun i ↦ ⟨hS_sub i, hS_card i⟩, hS_nerve⟩, ?_⟩
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, S]
      constructor
      · rintro ⟨i, hxp | hxe⟩
        · exact hparts'_sub i hxp
        · exact Finset.sdiff_subset (hE_sub i hxe)
      · intro hxP₀
        by_cases hxU : x ∈ U₀
        · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hxU
          exact ⟨i, Or.inl hxi⟩
        · have hxrem : x ∈ Finset.univ.biUnion E := hEunion ▸ Finset.mem_sdiff.mpr ⟨hxP₀, hxU⟩
          obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hxrem
          exact ⟨i, Or.inr hxi⟩
    choose f hfT hfunion using hchoose
    have hinj : Set.InjOn (fun P₀ : Finset X ↦ if h : P₀ ∈ P.powersetCard D then f P₀ h else
        fun _ ↦ ∅) (P.powersetCard D : Set (Finset X)) := by
      intro P₁ h₁ P₂ h₂ heq
      have h1m : P₁ ∈ P.powersetCard D := Finset.mem_coe.mp h₁
      have h2m : P₂ ∈ P.powersetCard D := Finset.mem_coe.mp h₂
      dsimp only at heq
      rw [dite_eq_left h1m, dite_eq_left h2m] at heq
      rw [← hfunion P₁ h1m, ← hfunion P₂ h2m, heq]
    have himg : (P.powersetCard D).image (fun P₀ : Finset X ↦
        if h : P₀ ∈ P.powersetCard D then f P₀ h else fun _ ↦ ∅) ⊆ T := by
      intro S hS
      obtain ⟨P₀, hP₀, rfl⟩ := Finset.mem_image.mp hS
      rw [dite_eq_left hP₀]
      exact hfT P₀ hP₀
    calc n.choose D
        = #(P.powersetCard D) := by rw [Finset.card_powersetCard, hP]
      _ = #((P.powersetCard D).image (fun P₀ : Finset X ↦
            if h : P₀ ∈ P.powersetCard D then f P₀ h else fun _ ↦ ∅)) :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ #T := Finset.card_le_card himg
  let x₁ : ℝ := (1 - c₂) * (n : ℝ)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hx1_gt_q : (q : ℝ) < x₁ := by
    have hDR : (D : ℝ) ≤ (n : ℝ) / 2 := by
      have : (2 * D : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_2D
      linarith
    have hqD : (q : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast (show q ≤ D by rw [hD_eq]; exact Nat.le_mul_of_pos_left q (by omega))
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have h34 : (3 / 4 : ℝ) * n ≤ x₁ := mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
    linarith
  have hchooseD_lb : (n : ℝ) ^ D / (2 ^ D * (D.factorial : ℝ)) ≤ (n.choose D : ℝ) := by
    rw [← Ring.choose_natCast (R := ℝ), chooseReal_eq_prod]
    have hfacD : (0 : ℝ) < D.factorial := Nat.cast_pos.mpr D.factorial_pos
    rw [← div_div]
    refine div_le_div_of_nonneg_right ?_ hfacD.le
    calc (n : ℝ) ^ D / (2 : ℝ) ^ D
        = ((n : ℝ) / 2) ^ D := (div_pow _ _ _).symm
      _ = ∏ _i ∈ range D, ((n : ℝ) / 2) := by rw [prod_const, card_range]
      _ ≤ ∏ i ∈ range D, ((n : ℝ) - i) := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
          fun i hi ↦ by
            have hi_lt : (i : ℝ) ≤ D := Nat.cast_le.mpr (mem_range.mp hi).le
            have h2D : (2 * D : ℝ) ≤ n := by exact_mod_cast hn_2D
            linarith
  have hx1_le_n : x₁ ≤ n := by
    have := mul_le_mul_of_nonneg_right (by linarith : 1 - c₂ ≤ 1) hn_pos.le
    simpa [x₁] using this
  have hprod_sub : (∏ i ∈ range q, ((n : ℝ) - i)) - (∏ i ∈ range q, (x₁ - i)) ≤
      (q : ℝ) * (c₂ * n) * (n : ℝ) ^ (q - 1) :=
    prod_range_sub_prod_range_le q hn_pos.le (mul_nonneg hc2_pos.le hn_pos.le)
      (fun i hi ↦ by have : (i : ℝ) ≤ q := Nat.cast_le.mpr hi.le; linarith)
      (fun _ _ ↦ by linarith) (fun _ _ ↦ by linarith) (fun _ _ ↦ by dsimp [x₁]; linarith)
  have hchoose_sub : (n.choose q : ℝ) - Ring.choose x₁ q ≤ (q : ℝ) * c₂ * (n : ℝ) ^ q := by
    have hfac1 : (1 : ℝ) ≤ q.factorial := by exact_mod_cast q.factorial_pos
    have hq_pos : 1 ≤ q := by omega
    have hprod_nn : 0 ≤ (∏ i ∈ range q, ((n : ℝ) - i)) - (∏ i ∈ range q, (x₁ - i)) :=
      sub_nonneg.mpr <| Finset.prod_le_prod₀
        (fun i hi ↦ by have : (i : ℝ) ≤ q := Nat.cast_le.mpr (mem_range.mp hi).le; linarith)
        fun _ _ ↦ by linarith
    rw [← Ring.choose_natCast (R := ℝ), chooseReal_eq_prod, chooseReal_eq_prod, ← sub_div]
    calc ((∏ i ∈ range q, ((n : ℝ) - i)) - ∏ i ∈ range q, (x₁ - i)) / (q.factorial : ℝ)
        ≤ ((∏ i ∈ range q, ((n : ℝ) - i)) - ∏ i ∈ range q, (x₁ - i)) / 1 :=
          div_le_div_of_nonneg_left hprod_nn (by norm_num) hfac1
      _ ≤ (q : ℝ) * (c₂ * n) * (n : ℝ) ^ (q - 1) := by simpa using hprod_sub
      _ = (q : ℝ) * c₂ * (n : ℝ) ^ q := by
          obtain ⟨q', hq'⟩ := Nat.exists_eq_add_of_le' hq_pos
          have hpow : (n : ℝ) ^ q = (n : ℝ) * (n : ℝ) ^ (q - 1) := by
            rw [hq', Nat.add_sub_cancel, pow_succ']
          rw [hpow]; ring
  have hpow_diff : (n.choose q : ℝ) ^ d - (Ring.choose x₁ q) ^ d ≤
      (d : ℝ) * ((n : ℝ) ^ q) ^ (d - 1) * ((q : ℝ) * c₂ * (n : ℝ) ^ q) := by
    have hy_nn : 0 ≤ Ring.choose x₁ q := chooseReal_nonneg hx1_gt_q.le
    have hyx : Ring.choose x₁ q ≤ (n.choose q : ℝ) := by
      rcases eq_or_lt_of_le hx1_le_n with h_eq | h_lt
      · rw [h_eq, Ring.choose_natCast]
      · rw [← Ring.choose_natCast (R := ℝ)]
        exact (chooseReal_strictMono (by omega : 1 ≤ q) hx1_gt_q.le h_lt).2.le
    have hpow_step := pow_sub_pow_le (by omega : 1 ≤ d) hy_nn hyx
    have hnq_pow : (n.choose q : ℝ) ^ (d - 1) ≤ ((n : ℝ) ^ q) ^ (d - 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.choose_le_pow n q) _
    calc (n.choose q : ℝ) ^ d - (Ring.choose x₁ q) ^ d
        ≤ (d : ℝ) * (n.choose q : ℝ) ^ (d - 1) * ((n.choose q : ℝ) - Ring.choose x₁ q) :=
          hpow_step
      _ ≤ (d : ℝ) * ((n : ℝ) ^ q) ^ (d - 1) * ((q : ℝ) * c₂ * (n : ℝ) ^ q) := by
          gcongr
  have hRHS_eq : (d : ℝ) * ((n : ℝ) ^ q) ^ (d - 1) * ((q : ℝ) * c₂ * (n : ℝ) ^ q) =
      (n : ℝ) ^ D / (2 ^ D * (D.factorial : ℝ)) := by
    have hpowD : ((n : ℝ) ^ q) ^ (d - 1) * (n : ℝ) ^ q = (n : ℝ) ^ D := by
      obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ d)
      rw [← pow_mul, ← pow_add, show q * (d - 1) + q = D by
        rw [hD_eq, hd', Nat.add_sub_cancel]; ring]
    have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
    calc (d : ℝ) * ((n : ℝ) ^ q) ^ (d - 1) * ((q : ℝ) * c₂ * (n : ℝ) ^ q)
        = (D : ℝ) * c₂ * (((n : ℝ) ^ q) ^ (d - 1) * (n : ℝ) ^ q) := by
          rw [hD_eq]; push_cast; ring
      _ = (D : ℝ) * (1 / ((D : ℝ) * 2 ^ D * (D.factorial : ℝ))) * (n : ℝ) ^ D := by
          rw [hpowD]; rfl
      _ = (n : ℝ) ^ D / (2 ^ D * (D.factorial : ℝ)) := by field_simp [hD_ne]
  have hn_choose_D_R : (n.choose D : ℝ) ≤ (#T : ℝ) := by exact_mod_cast hn_choose_D_le_T
  linarith

private lemma card_goodInj_gt {X : Type*} (C : Convex.ClosureSpace X) {r k n m a : ℕ}
    (hr : 4 ≤ r) (hr₂ : C.radonNumber 2 = (r : ℕ∞)) (hkd : bukhDim r ≤ k)
    (hm1 : 1 ≤ m) (hm_gt : Real.log k / bukhC2 r < (m : ℝ)) (ha_eq : a = m * bukhQ r)
    (hn_2D : 2 * bukhD r ≤ n) (h4a_le_n : 4 * a ≤ n)
    (hn_a_bound : 16 * bukhCr r * (a : ℝ) ^ 2 * (k : ℝ) ^ 2 ≤ (n : ℝ))
    {P : Finset X} (hP : #P = n)
    (goodInj : Finset (Fin (bukhDim r) → Finset X))
    (hgoodInj_spec : ∀ S, S ∈ goodInj ↔ (∀ i, S i ⊆ P ∧ #(S i) = a) ∧
      Set.range (fun i ↦ (S i : Set X)) ∈ nerve C (P : Set X) ∧
      Function.Injective S ∧ IsRGoodTuple r S) :
    (1 - (1 / 2 : ℝ) * ((2 * (k : ℝ)) ^ (bukhDim r - 1))⁻¹) *
      ((n.choose a : ℝ) ^ (bukhDim r)) < (#goodInj : ℝ) := by
  classical
  let d := bukhDim r
  let q := bukhQ r
  let D := bukhD r
  let c₂ := bukhC2 r
  let C_r := bukhCr r
  let N := n.choose a
  have hd_eq : d = 2 * r - 3 := bukhDim_eq r
  have hD_eq : D = d * q := rfl
  have hd5 : 5 ≤ d := bukhDim_ge_five hr
  have hk2 : 2 ≤ k := by omega
  have hq64 : 64 ≤ q := bukhQ_ge_64 hr
  have hrq : r ≤ q := bukhQ_ge_self (by omega)
  have hD320 : 320 ≤ D := bukhD_ge_320 hr
  have hc2_pos : 0 < c₂ := bukhC2_pos hr
  have hc2_le : c₂ ≤ 1 / 4 := bukhC2_le_one_fourth hr
  have hCr25 : (25 : ℝ) ≤ C_r := bukhCr_ge_25 hr
  have haq : q ≤ a := ha_eq ▸ Nat.le_mul_of_pos_left q hm1
  have ha64 : 64 ≤ a := hq64.trans haq
  have har : r - 2 ≤ a := by omega
  have hN_ge_pow : ((n : ℝ) / (a : ℝ)) ^ a ≤ (N : ℝ) :=
    choose_ge_div_pow (by omega : 1 ≤ a) (by omega : a ≤ n)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.choose_pos (by omega : a ≤ n)
  let x₁ : ℝ := (1 - c₂) * (n : ℝ)
  let x₂ : ℝ := (1 - c₂ / 2) * (n : ℝ)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hx1_gt_q : (q : ℝ) < x₁ := by
    have hDR : (D : ℝ) ≤ (n : ℝ) / 2 := by
      have : (2 * D : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_2D
      linarith
    have hqD : (q : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast (show q ≤ D by rw [hD_eq]; exact Nat.le_mul_of_pos_left q (by omega))
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have h34 : (3 / 4 : ℝ) * n ≤ x₁ := mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
    linarith
  have hx1_lt_x2 : x₁ < x₂ := mul_lt_mul_of_pos_right (by linarith) hn_pos
  have hx2_gt_a : (a : ℝ) < x₂ := by
    have haR : (a : ℝ) ≤ (n : ℝ) / 4 := by
      have : (4 * a : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4a_le_n
      linarith
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have h78 : (7 / 8 : ℝ) * n ≤ x₂ := mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
    linarith
  let U_q := Fintype.piFinset fun _ : Fin d ↦ P.powersetCard q
  let T := U_q.filter fun S ↦ Set.range (fun i ↦ (S i : Set X)) ∈ nerve C (P : Set X)
  have hT_sub : T ⊆ U_q := Finset.filter_subset _ _
  have hUq_card : #U_q = (n.choose q) ^ d := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_powersetCard, hP]
  have hT_card_real : (n.choose q : ℝ) ^ d - (Ring.choose x₁ q) ^ d ≤ (#T : ℝ) :=
    card_nerveTuple_q_lb C hr hr₂ hn_2D hP T fun S ↦ by
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ Finset.mem_powersetCard.mp (h1 i), h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ Finset.mem_powersetCard.mpr (h1 i), h2⟩⟩
  let U_a := Fintype.piFinset fun _ : Fin d ↦ P.powersetCard a
  let T' := U_a.filter fun S ↦ Set.range (fun i ↦ (S i : Set X)) ∈ nerve C (P : Set X)
  have hUa_card : #U_a = N ^ d := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_powersetCard, hP]
  have hshadow_sub : (Finset.prodShadow^[a - q] (U_a \ T')) ⊆ U_q \ T := by
    intro R hR
    obtain ⟨S, hS, hRS⟩ := Finset.mem_prodShadow_iterate.mp hR
    have hSUa : S ∈ U_a := (Finset.mem_sdiff.mp hS).1
    have hST' : S ∉ T' := (Finset.mem_sdiff.mp hS).2
    have hS_sized : ∀ S₀ ∈ U_a \ T', ∀ i, #(S₀ i) = a := fun S₀ hS₀ i ↦
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (Finset.mem_sdiff.mp hS₀).1 i)).2
    have hR_card : ∀ i, #(R i) = q := fun i ↦ by
      have := Finset.sized_prodShadow_iterate hS_sized R hR i
      omega
    have hR_sub_S : ∀ i, R i ⊆ S i := fun i ↦ mem_shadow_iterate_subset (a - q) (hRS i)
    have hS_sub_P : ∀ i, S i ⊆ P := fun i ↦
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hSUa i)).1
    have hRUq : R ∈ U_q := Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_powersetCard.mpr ⟨(hR_sub_S i).trans (hS_sub_P i), hR_card i⟩
    refine Finset.mem_sdiff.mpr ⟨hRUq, fun hRT ↦ hST' ?_⟩
    have hR_nerve : Set.range (fun i ↦ (R i : Set X)) ∈ nerve C (P : Set X) :=
      (Finset.mem_filter.mp hRT).2
    have h2 := isNerveUpwardClosedOn_iff.mp (nerve_isNerveUpwardClosedOn C (P : Set X)) hR_nerve
    have hS_nerve : Set.range (fun i ↦ (S i : Set X)) ∈ nerve C (P : Set X) := by
      refine isNerveDownset_iff.mp (nerve_isNerveDownset C (P : Set X)) h2 ?_
      rintro _ ⟨i, rfl⟩
      rw [mem_hatFamilyOn_iff]
      exact ⟨Finset.coe_subset.mpr (hS_sub_P i), (R i : Set X), ⟨i, rfl⟩,
        Finset.coe_subset.mpr (hR_sub_S i)⟩
    exact Finset.mem_filter.mpr ⟨hSUa, hS_nerve⟩
  have hUa_diff_lt : (#(U_a \ T') : ℝ) < (Ring.choose x₂ a) ^ d := by
    by_contra hge
    push Not at hge
    have hS_sized : ∀ S ∈ U_a \ T', ∀ i : Fin d, #(S i) = a := fun S hS i ↦
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (Finset.mem_sdiff.mp hS).1 i)).2
    have hkk := Finset.multidimensional_kruskal_katona_iterate (show a - q ≤ a by omega)
      hx2_gt_a.le hS_sized hge
    rw [show a - (a - q) = q by omega] at hkk
    have hcard_sh : (#(Finset.prodShadow^[a - q] (U_a \ T')) : ℝ) ≤ (#(U_q \ T) : ℝ) := by
      exact_mod_cast Finset.card_le_card hshadow_sub
    have hUq_diff : (#(U_q \ T) : ℝ) = (n.choose q : ℝ) ^ d - (#T : ℝ) := by
      rw [Finset.card_sdiff_of_subset hT_sub, Nat.cast_sub (Finset.card_le_card hT_sub), hUq_card]
      push_cast; rfl
    have hpow_le : (Ring.choose x₂ q) ^ d ≤ (Ring.choose x₁ q) ^ d := by linarith
    have hmono := chooseReal_strictMono (by omega : 1 ≤ q) hx1_gt_q.le hx1_lt_x2
    have hpow_lt : (Ring.choose x₁ q) ^ d < (Ring.choose x₂ q) ^ d :=
      pow_lt_pow_left₀ hmono.2 hmono.1.le (by omega)
    linarith
  have hchoose_x2_ratio : (Ring.choose x₂ a) ^ d / (N : ℝ) ^ d ≤
      (1 / 4 : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹ := by
    have hratio1 : Ring.choose x₂ a / (N : ℝ) ≤ (1 - c₂ / 2) ^ a := by
      have hNeq : (N : ℝ) = (∏ i ∈ range a, ((n : ℝ) - i)) / (a.factorial : ℝ) := by
        dsimp [N]; rw [← Ring.choose_natCast (R := ℝ), chooseReal_eq_prod]
      have hprod_pos : 0 < ∏ i ∈ range a, ((n : ℝ) - i) := Finset.prod_pos fun i hi ↦ by
        have hiR : (i : ℝ) < a := Nat.cast_lt.mpr (mem_range.mp hi)
        have haR : (a : ℝ) ≤ n := by exact_mod_cast (by omega : a ≤ n)
        linarith
      rw [chooseReal_eq_prod, hNeq, div_div_div_cancel_right₀
        (Nat.cast_ne_zero.mpr a.factorial_ne_zero), ← Finset.prod_div_distrib]
      calc ∏ i ∈ range a, ((x₂ - i) / ((n : ℝ) - i))
          ≤ ∏ _i ∈ range a, (1 - c₂ / 2) := Finset.prod_le_prod₀ (fun i hi ↦ by
            have hiR : (i : ℝ) < a := Nat.cast_lt.mpr (mem_range.mp hi)
            have haR : (a : ℝ) ≤ n := by exact_mod_cast (by omega : a ≤ n)
            exact div_nonneg (by linarith) (by linarith)) fun i hi ↦ by
            have hiR : (i : ℝ) < a := Nat.cast_lt.mpr (mem_range.mp hi)
            have haR : (a : ℝ) ≤ n := by exact_mod_cast (by omega : a ≤ n)
            rw [div_le_iff₀ (by linarith)]
            have hi_nn : (0 : ℝ) ≤ i := Nat.cast_nonneg _
            have hci : 0 ≤ (c₂ / 2) * (i : ℝ) := mul_nonneg (by linarith) hi_nn
            dsimp [x₂]
            linarith
        _ = (1 - c₂ / 2) ^ a := by rw [prod_const, card_range]
    have hratio_pow : (Ring.choose x₂ a) ^ d / (N : ℝ) ^ d ≤ (1 - c₂ / 2) ^ (d * a) := by
      rw [← div_pow, pow_mul']
      exact pow_le_pow_left₀ (div_nonneg (chooseReal_nonneg hx2_gt_a.le) hN_pos.le) hratio1 d
    have hexp1 : 1 - c₂ / 2 ≤ Real.exp (-c₂ / 2) := by
      linarith [Real.add_one_le_exp (-c₂ / 2)]
    have hexp_pow : (1 - c₂ / 2) ^ (d * a) ≤ Real.exp (-(d * a : ℝ) * (c₂ / 2)) := by
      calc (1 - c₂ / 2) ^ (d * a)
          ≤ (Real.exp (-c₂ / 2)) ^ (d * a) := pow_le_pow_left₀ (by linarith) hexp1 _
        _ = Real.exp ((d * a) • (-c₂ / 2)) := (Real.exp_nsmul (-c₂ / 2) (d * a)).symm
        _ = Real.exp (-(d * a : ℝ) * (c₂ / 2)) := by congr 1; rw [nsmul_eq_mul]; push_cast; ring
    have hexp_bound : Real.exp (-(d * a : ℝ) * (c₂ / 2)) ≤
        (1 / 4 : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹ := by
      have hlog4_le : Real.log 4 ≤ Real.log k :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (show 4 ≤ k by omega))
      have hlogk_pos : 0 < Real.log k :=
        lt_of_lt_of_le (by norm_num) (one_half_le_log_two.trans
          (Real.log_le_log (by norm_num) (by exact_mod_cast hk2 : (2 : ℝ) ≤ k)))
      have hlog2k_le : Real.log (2 * (k : ℝ)) ≤ 2 * Real.log k := by
        have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        have h2k_sq : 2 * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hkR]
        calc Real.log (2 * (k : ℝ)) ≤ Real.log ((k : ℝ) ^ 2) :=
              Real.log_le_log (by positivity) h2k_sq
          _ = 2 * Real.log k := by rw [Real.log_pow]; norm_num
      have hlog_lhs : Real.log (4 * (2 * (k : ℝ)) ^ (d - 1)) ≤ 2 * (d : ℝ) * Real.log k := by
        have hk_pos : (0 : ℝ) < k := by positivity
        have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        have hd_ge1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
          have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
          linarith
        calc Real.log (4 * (2 * (k : ℝ)) ^ (d - 1))
            = Real.log 4 + ((d : ℝ) - 1) * Real.log (2 * (k : ℝ)) := by
              rw [Real.log_mul (by norm_num) (pow_ne_zero _ (by positivity)), Real.log_pow, hd1]
          _ ≤ Real.log k + ((d : ℝ) - 1) * (2 * Real.log k) := by gcongr
          _ = (2 * (d : ℝ) - 1) * Real.log k := by ring
          _ ≤ 2 * (d : ℝ) * Real.log k := by nlinarith only [hlogk_pos]
      have hexp_ge : 2 * (d : ℝ) * Real.log k ≤ (d * a : ℝ) * (c₂ / 2) := by
        have hmc2 : Real.log k ≤ (m : ℝ) * c₂ := ((div_lt_iff₀ hc2_pos).mp hm_gt).le
        have hqR : (64 : ℝ) ≤ q := by exact_mod_cast hq64
        have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg _
        have hmR : (0 : ℝ) ≤ m * c₂ := mul_nonneg (Nat.cast_nonneg _) hc2_pos.le
        calc 2 * (d : ℝ) * Real.log k
            ≤ 2 * (d : ℝ) * ((m : ℝ) * c₂) := by gcongr
          _ ≤ ((q : ℝ) / 2) * (d : ℝ) * ((m : ℝ) * c₂) := by
              have hq4 : (2 : ℝ) ≤ (q : ℝ) / 2 := by linarith
              gcongr
          _ = (d * ((m * q : ℕ) : ℝ)) * (c₂ / 2) := by push_cast; ring
          _ = (d * a : ℝ) * (c₂ / 2) := by rw [ha_eq]
      have h4k_le_exp : 4 * (2 * (k : ℝ)) ^ (d - 1) ≤ Real.exp ((d * a : ℝ) * (c₂ / 2)) := by
        calc 4 * (2 * (k : ℝ)) ^ (d - 1)
            = Real.exp (Real.log (4 * (2 * (k : ℝ)) ^ (d - 1))) :=
              (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp ((d * a : ℝ) * (c₂ / 2)) := Real.exp_le_exp.mpr (hlog_lhs.trans hexp_ge)
      rw [show -(d * a : ℝ) * (c₂ / 2) = -((d * a : ℝ) * (c₂ / 2)) by ring, Real.exp_neg]
      calc (Real.exp ((d * a : ℝ) * (c₂ / 2)))⁻¹
          ≤ (4 * (2 * (k : ℝ)) ^ (d - 1))⁻¹ := inv_anti₀ (by positivity) h4k_le_exp
        _ = (1 / 4 : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹ := by ring
    exact hratio_pow.trans (hexp_pow.trans hexp_bound)
  let nonInj := U_a.filter fun S ↦ ¬ Function.Injective S
  let bad := U_a.filter fun S ↦ ¬ IsRGoodTuple r S
  have hnonInj_card : (#nonInj : ℝ) ≤ (d : ℝ) ^ 2 * (N : ℝ) ^ (d - 1) := by
    have h := card_filter_not_injective_le (P.powersetCard a) d
    have h' : (#nonInj : ℝ) ≤ ((d * d * (#(P.powersetCard a)) ^ (d - 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    rwa [Finset.card_powersetCard, hP, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
      ← sq (d : ℝ)] at h'
  have hrd_le : r ≤ d := by rw [hd_eq]; omega
  have hbad_card : (#bad : ℝ) ≤
      (2 ^ (d * d) : ℝ) * ((a : ℝ) ^ 2 / (n : ℝ)) ^ (d - r + 1) * (N : ℝ) ^ d := by
    have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
    have h := lemma_rgood hPne (by omega : 1 ≤ r) hrd_le a
    rwa [hP] at h
  have hN_inv_le : (N : ℝ)⁻¹ ≤ ((a : ℝ) ^ 2 / (n : ℝ)) ^ (r - 2) := by
    have ha_pos : (0 : ℝ) < a := by positivity
    have hna_ge1 : (1 : ℝ) ≤ (n : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ ha_pos]; exact_mod_cast (by omega : 1 * a ≤ n)
    have hN_lb : ((n : ℝ) / (a : ℝ)) ^ (r - 2) ≤ (N : ℝ) :=
      (pow_le_pow_right₀ hna_ge1 har).trans hN_ge_pow
    have hinv : (N : ℝ)⁻¹ ≤ (((n : ℝ) / (a : ℝ)) ^ (r - 2))⁻¹ :=
      inv_anti₀ (pow_pos (by positivity) _) hN_lb
    have hpow_inv : (((n : ℝ) / (a : ℝ)) ^ (r - 2))⁻¹ = ((a : ℝ) / (n : ℝ)) ^ (r - 2) := by
      rw [← inv_pow, inv_div]
    have ha_le_sq : (a : ℝ) / (n : ℝ) ≤ (a : ℝ) ^ 2 / (n : ℝ) := by
      have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
      have ha_sq : (a : ℝ) ≤ (a : ℝ) ^ 2 := by
        calc (a : ℝ) = 1 * (a : ℝ) := (one_mul _).symm
          _ ≤ (a : ℝ) * (a : ℝ) := mul_le_mul_of_nonneg_right ha1 ha_pos.le
          _ = (a : ℝ) ^ 2 := (sq _).symm
      exact div_le_div_of_nonneg_right ha_sq hn_pos.le
    exact hinv.trans (hpow_inv ▸ pow_le_pow_left₀ (by positivity) ha_le_sq _)
  have hnonInj_bad_le : (#nonInj : ℝ) + (#bad : ℝ) ≤
      (1 / 4 : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹ * (N : ℝ) ^ d := by
    have hN_pow_eq : (N : ℝ) ^ (d - 1) = (N : ℝ)⁻¹ * (N : ℝ) ^ d := by
      obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ d)
      rw [hd', Nat.add_sub_cancel, pow_succ']
      field_simp [hN_pos.ne']
    have hnonInj_le2 : (#nonInj : ℝ) ≤
        (d : ℝ) ^ 2 * ((a : ℝ) ^ 2 / (n : ℝ)) ^ (r - 2) * (N : ℝ) ^ d := by
      calc (#nonInj : ℝ) ≤ (d : ℝ) ^ 2 * (N : ℝ) ^ (d - 1) := hnonInj_card
        _ = (d : ℝ) ^ 2 * (N : ℝ)⁻¹ * (N : ℝ) ^ d := by rw [hN_pow_eq]; ring
        _ ≤ (d : ℝ) ^ 2 * ((a : ℝ) ^ 2 / (n : ℝ)) ^ (r - 2) * (N : ℝ) ^ d := by gcongr
    have hdr1 : d - r + 1 = r - 2 := by rw [hd_eq]; omega
    have hsum_le : (#nonInj : ℝ) + (#bad : ℝ) ≤
        C_r * ((a : ℝ) ^ 2 / (n : ℝ)) ^ (r - 2) * (N : ℝ) ^ d := by
      rw [hdr1] at hbad_card
      have hCr_eq : C_r = (d : ℝ) ^ 2 + (2 ^ (d * d) : ℝ) := rfl
      rw [hCr_eq]; linarith
    have han_le : (a : ℝ) ^ 2 / (n : ℝ) ≤ 1 / (4 * C_r * (2 * (k : ℝ)) ^ 2) := by
      rw [div_le_div_iff₀ hn_pos (by positivity)]
      calc (a : ℝ) ^ 2 * (4 * C_r * (2 * (k : ℝ)) ^ 2)
          = 16 * C_r * (a : ℝ) ^ 2 * (k : ℝ) ^ 2 := by ring
        _ ≤ 1 * (n : ℝ) := by simpa using hn_a_bound
    have hpow_r2 : C_r * ((a : ℝ) ^ 2 / (n : ℝ)) ^ (r - 2) ≤
        (1 / 4 : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹ := by
      have hr2_ge : 2 ≤ r - 2 := by omega
      have hCr1 : 1 ≤ C_r := by linarith [hCr25]
      have hCr_pow : C_r ≤ C_r ^ (r - 2) := le_self_pow₀ hCr1 (by omega)
      have hexp2k : 2 * (r - 2) = d - 1 := by rw [hd_eq]; omega
      have hCr_ne : C_r ≠ 0 := by linarith
      have h2k_ne : (2 * (k : ℝ)) ≠ 0 := by positivity
      have h14 : (1 / 4 : ℝ) ^ (r - 2) ≤ (1 / 4 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hr2_ge
      have hCr_div : C_r / C_r ^ (r - 2) ≤ 1 := (div_le_one (by positivity)).mpr hCr_pow
      calc C_r * ((a : ℝ) ^ 2 / (n : ℝ)) ^ (r - 2)
          ≤ C_r * (1 / (4 * C_r * (2 * (k : ℝ)) ^ 2)) ^ (r - 2) := by gcongr
        _ = (C_r / C_r ^ (r - 2)) * (1 / 4 : ℝ) ^ (r - 2) *
              ((2 * (k : ℝ)) ^ (2 * (r - 2)))⁻¹ := by
            rw [div_pow, one_pow, mul_pow, mul_pow, ← pow_mul, div_pow, one_pow]
            field_simp [hCr_ne, h2k_ne]
        _ ≤ 1 * (1 / 4 : ℝ) ^ 2 * ((2 * (k : ℝ)) ^ (d - 1))⁻¹ := by
            rw [hexp2k]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hCr_div h14 (by positivity) (by positivity)) (by positivity)
        _ ≤ (1 / 4 : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            norm_num
    calc (#nonInj : ℝ) + (#bad : ℝ)
        ≤ C_r * ((a : ℝ) ^ 2 / (n : ℝ)) ^ (r - 2) * (N : ℝ) ^ d := hsum_le
      _ ≤ (1 / 4 : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹ * (N : ℝ) ^ d := by gcongr
  have hUa_cover : U_a ⊆ (U_a \ T') ∪ nonInj ∪ bad ∪ goodInj := by
    intro S hS
    by_cases hST' : S ∈ T'
    · by_cases hSinj : Function.Injective S
      · by_cases hSgood : IsRGoodTuple r S
        · refine Finset.mem_union_right _ ((hgoodInj_spec S).mpr ⟨fun i ↦ ?_, ?_, hSinj, hSgood⟩)
          · exact Finset.mem_powersetCard.mp
              (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hST').1 i)
          · exact (Finset.mem_filter.mp hST').2
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hS, hSgood⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hS, hSinj⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨hS, hST'⟩)))
  have hle_nat : #U_a ≤ #(U_a \ T') + #nonInj + #bad + #goodInj :=
    (Finset.card_le_card hUa_cover).trans <|
      (Finset.card_union_le _ _).trans <| Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans <| Nat.add_le_add_right
          (Finset.card_union_le _ _) _) _
  have hle_real : (N : ℝ) ^ d ≤ (#(U_a \ T') : ℝ) + (#nonInj : ℝ) + (#bad : ℝ) +
      (#goodInj : ℝ) := by
    have h1 : ((N ^ d : ℕ) : ℝ) ≤ (#(U_a \ T') : ℝ) + (#nonInj : ℝ) + (#bad : ℝ) +
        (#goodInj : ℝ) := by
      rw [← hUa_card]
      exact_mod_cast hle_nat
    push_cast at h1
    exact h1
  have hN_pow_pos : (0 : ℝ) < (N : ℝ) ^ d := by positivity
  have hdiff_lt : (#(U_a \ T') : ℝ) < (1 / 4 : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹ * (N : ℝ) ^ d :=
    calc (#(U_a \ T') : ℝ) < (Ring.choose x₂ a) ^ d := hUa_diff_lt
      _ = ((Ring.choose x₂ a) ^ d / (N : ℝ) ^ d) * (N : ℝ) ^ d := by field_simp [hN_pow_pos.ne']
      _ ≤ (1 / 4 : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹ * (N : ℝ) ^ d := by gcongr
  linarith

private lemma radonNumber_le_of_four_le_of_large {X : Type*} (C : Convex.ClosureSpace X)
    {r : ℕ} (hr : 4 ≤ r) (hr₂ : C.radonNumber 2 = (r : ℕ∞)) {k : ℕ} (hkd : bukhDim r ≤ k) :
    C.radonNumber k ≤ (Nat.ceil (bukhC4 r * (k : ℝ) ^ 2 * (Real.log k) ^ 2) : ℕ∞) := by
  classical
  let d : ℕ := bukhDim r
  let q : ℕ := bukhQ r
  let D : ℕ := bukhD r
  let c₂ : ℝ := bukhC2 r
  let M_r : ℝ := bukhMr r
  let C_r : ℝ := bukhCr r
  let C₄ : ℝ := bukhC4 r
  let n : ℕ := Nat.ceil (C₄ * (k : ℝ) ^ 2 * (Real.log k) ^ 2)
  have hd_eq : d = 2 * r - 3 := bukhDim_eq r
  have hd5 : 5 ≤ d := bukhDim_ge_five hr
  have hrd : r < d := by rw [hd_eq]; omega
  have hd2r : d ≤ 2 * r - 2 := by rw [hd_eq]; omega
  have hk2 : 2 ≤ k := by omega
  have hq64 : 64 ≤ q := bukhQ_ge_64 hr
  have hD320 : 320 ≤ D := bukhD_ge_320 hr
  have hc2_pos : 0 < c₂ := bukhC2_pos hr
  have hCr25 : (25 : ℝ) ≤ C_r := bukhCr_ge_25 hr
  let m : ℕ := Nat.floor (Real.log k / c₂) + 1
  have hm1 : 1 ≤ m := Nat.le_add_left 1 _
  have hm_gt : Real.log k / c₂ < (m : ℝ) := by dsimp [m]; push_cast; exact Nat.lt_floor_add_one _
  have hlogk_half : (1 / 2 : ℝ) ≤ Real.log k :=
    one_half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hk2 : (2 : ℝ) ≤ k))
  have hlogk_pos : 0 < Real.log k := lt_of_lt_of_le (by norm_num) hlogk_half
  have hm_le : (m : ℝ) ≤ (1 / c₂ + 2) * Real.log k := by
    have hfl : (Nat.floor (Real.log k / c₂) : ℝ) ≤ Real.log k / c₂ :=
      Nat.floor_le (div_nonneg hlogk_pos.le hc2_pos.le)
    calc (m : ℝ)
        ≤ Real.log k / c₂ + 1 := by dsimp [m]; push_cast; linarith
      _ = (1 / c₂) * Real.log k + 1 := by ring
      _ ≤ (1 / c₂) * Real.log k + 2 * Real.log k := by linarith
      _ = (1 / c₂ + 2) * Real.log k := by ring
  let a : ℕ := m * q
  have haq : q ≤ a := Nat.le_mul_of_pos_left q hm1
  have ha64 : 64 ≤ a := hq64.trans haq
  have ha_le : (a : ℝ) ≤ M_r * Real.log k := by
    calc (a : ℝ)
        = (q : ℝ) * (m : ℝ) := by dsimp [a]; push_cast; ring
      _ ≤ (q : ℝ) * ((1 / c₂ + 2) * Real.log k) :=
          mul_le_mul_of_nonneg_left hm_le (Nat.cast_nonneg _)
      _ = M_r * Real.log k := by dsimp [M_r, bukhMr, q, c₂]; ring
  have hsq_log : (1 : ℝ) ≤ (k : ℝ) ^ 2 * (Real.log k) ^ 2 := one_le_sq_mul_log_sq hk2
  have hC4_ge1 : 2 * (D : ℝ) ≤ C₄ := le_max_left _ _
  have hC4_ge2 : 16 * C_r * M_r ^ 2 ≤ C₄ := le_max_right _ _
  have hn_ge_ceil : C₄ * (k : ℝ) ^ 2 * (Real.log k) ^ 2 ≤ (n : ℝ) := Nat.le_ceil _
  have hn_2D : 2 * D ≤ n := by
    have hR : ((2 * D : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have h1 : 2 * (D : ℝ) ≤ C₄ * (k : ℝ) ^ 2 * (Real.log k) ^ 2 := by
        calc 2 * (D : ℝ) ≤ C₄ * 1 := by linarith
          _ ≤ C₄ * ((k : ℝ) ^ 2 * (Real.log k) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_log (le_trans (by positivity) hC4_ge1)
          _ = C₄ * (k : ℝ) ^ 2 * (Real.log k) ^ 2 := by ring
      exact h1.trans hn_ge_ceil
    exact_mod_cast hR
  have hn_a_bound : 16 * C_r * (a : ℝ) ^ 2 * (k : ℝ) ^ 2 ≤ (n : ℝ) := by
    have ha_nn : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have ha_sq : (a : ℝ) ^ 2 ≤ M_r ^ 2 * (Real.log k) ^ 2 := by nlinarith only [ha_le, ha_nn]
    calc 16 * C_r * (a : ℝ) ^ 2 * (k : ℝ) ^ 2
        ≤ 16 * C_r * (M_r ^ 2 * (Real.log k) ^ 2) * (k : ℝ) ^ 2 := by gcongr
      _ = (16 * C_r * M_r ^ 2) * (k : ℝ) ^ 2 * (Real.log k) ^ 2 := by ring
      _ ≤ C₄ * (k : ℝ) ^ 2 * (Real.log k) ^ 2 := by gcongr
      _ ≤ (n : ℝ) := hn_ge_ceil
  have ha_sq_le_n : a * a ≤ n := by
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hkR]
    have h16Cr : (1 : ℝ) ≤ 16 * C_r := by linarith
    have ha2 : (a : ℝ) ^ 2 ≤ 16 * C_r * (a : ℝ) ^ 2 * (k : ℝ) ^ 2 := by
      calc (a : ℝ) ^ 2 = 1 * (a : ℝ) ^ 2 * 1 := by ring
        _ ≤ (16 * C_r) * (a : ℝ) ^ 2 * (k : ℝ) ^ 2 := by gcongr
        _ = 16 * C_r * (a : ℝ) ^ 2 * (k : ℝ) ^ 2 := by ring
    have hR : ((a * a : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast; rw [← sq (a : ℝ)]; exact ha2.trans hn_a_bound
    exact_mod_cast hR
  have h4a_le_n : 4 * a ≤ n :=
    (Nat.mul_le_mul_right a (by omega : 4 ≤ a)).trans ha_sq_le_n
  have h4k_le_n : 4 * k ≤ n := by
    have hR : ((4 * k : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have hkR : (5 : ℝ) ≤ k := by exact_mod_cast (show 5 ≤ k by omega)
      have hD_R : (320 : ℝ) ≤ D := by exact_mod_cast hD320
      have hkl1 : (1 : ℝ) ≤ (k : ℝ) * (Real.log k) ^ 2 := by
        have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hkR]
        nlinarith only [hsq_log, hkR, hlogk_half]
      have hkl : (4 : ℝ) * k ≤ 2 * (D : ℝ) * (k : ℝ) ^ 2 * (Real.log k) ^ 2 := by
        calc (4 : ℝ) * k ≤ 2 * (D : ℝ) * (k : ℝ) * 1 := by nlinarith only [hkR, hD_R]
          _ ≤ 2 * (D : ℝ) * (k : ℝ) * ((k : ℝ) * (Real.log k) ^ 2) := by gcongr
          _ = 2 * (D : ℝ) * (k : ℝ) ^ 2 * (Real.log k) ^ 2 := by ring
      have h2 : 2 * (D : ℝ) * (k : ℝ) ^ 2 * (Real.log k) ^ 2 ≤
          C₄ * (k : ℝ) ^ 2 * (Real.log k) ^ 2 := by gcongr
      exact (hkl.trans h2).trans hn_ge_ceil
    exact_mod_cast hR
  rw [C.radonNumber_le_iff_finset_eq (by omega : 1 ≤ k)]
  intro P hP
  let N : ℕ := n.choose a
  have hN_ge_pow : ((n : ℝ) / (a : ℝ)) ^ a ≤ (N : ℝ) :=
    choose_ge_div_pow (by omega : 1 ≤ a) (by omega : a ≤ n)
  have hN_ge_n : n ≤ N := by
    have ha2 : 2 ≤ a := by omega
    have hna1 : 1 ≤ (n : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < a)]; exact_mod_cast (by omega : 1 * a ≤ n)
    have hpow : ((n : ℝ) / (a : ℝ)) ^ 2 ≤ ((n : ℝ) / (a : ℝ)) ^ a :=
      pow_le_pow_right₀ hna1 ha2
    have hsq : (n : ℝ) ≤ ((n : ℝ) / (a : ℝ)) ^ 2 := by
      have ha_pos : (0 : ℝ) < a := by positivity
      have ha_sqR : (a : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast (by simpa [sq] using ha_sq_le_n)
      rw [div_pow, le_div_iff₀ (pow_pos ha_pos 2)]
      exact (mul_le_mul_of_nonneg_left ha_sqR (Nat.cast_nonneg n)).trans_eq (sq (n : ℝ)).symm
    exact_mod_cast (hsq.trans (hpow.trans hN_ge_pow))
  have hN_4k : 4 * k ≤ N := h4k_le_n.trans hN_ge_n
  have hN_2k : 2 * k ≤ N := by omega
  have hN_d : d < 2 * k := by omega
  let U_a := Fintype.piFinset fun _ : Fin d ↦ P.powersetCard a
  let T' := U_a.filter fun S ↦ Set.range (fun i ↦ (S i : Set X)) ∈ nerve C (P : Set X)
  let goodInj := T'.filter fun S ↦ Function.Injective S ∧ IsRGoodTuple r S
  have hgoodInj_gt : (1 - (1 / 2 : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹) * (N : ℝ) ^ d <
      (#goodInj : ℝ) :=
    card_goodInj_gt C hr hr₂ hkd hm1 hm_gt rfl hn_2D h4a_le_n hn_a_bound hP goodInj fun S ↦ by
      rw [Finset.mem_filter, Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦
          ⟨fun i ↦ Finset.mem_powersetCard.mp (h1 i), h2, h3, h4⟩,
        fun ⟨h1, h2, h3, h4⟩ ↦
          ⟨⟨fun i ↦ Finset.mem_powersetCard.mpr (h1 i), h2⟩, h3, h4⟩⟩
  let V := ↥(P.powersetCard a)
  have hV_card : Fintype.card V = N := by
    rw [Fintype.card_coe, Finset.card_powersetCard, hP]
  let H : TauCeti.UniformHypergraph d V :=
    { edges := (Finset.univ.powersetCard d).filter fun e ↦
        ∃ S ∈ goodInj, ∀ i : Fin d, ∃ A ∈ e, A.1 = S i
      edge_card := fun _ he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2 }
  have hgoodInj_le_H : #goodInj ≤ d.factorial * #H.edges := by
    have hfib_sub : goodInj ⊆ H.edges.biUnion fun e ↦
        goodInj.filter fun S ↦ ∀ i : Fin d, ∃ A ∈ e, A.1 = S i := by
      intro S hS
      have hSUa : S ∈ U_a := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
      have hSinj : Function.Injective S := (Finset.mem_filter.mp hS).2.1
      let g : Fin d → V := fun i ↦ ⟨S i, Fintype.mem_piFinset.mp hSUa i⟩
      have hginj : Function.Injective g := fun i₁ i₂ h ↦ hSinj (congrArg Subtype.val h)
      let e : Finset V := Finset.univ.image g
      have he_card : #e = d := by rw [Finset.card_image_of_injective _ hginj, Finset.card_fin]
      have he_prop : ∀ i : Fin d, ∃ A ∈ e, A.1 = S i := fun i ↦
        ⟨g i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, he_card⟩, S, hS, he_prop⟩, Finset.mem_filter.mpr ⟨hS, he_prop⟩⟩
    have hfib_le : ∀ e ∈ H.edges,
        #(goodInj.filter fun S ↦ ∀ i : Fin d, ∃ A ∈ e, A.1 = S i) ≤ d.factorial := by
      intro e he
      let goodInj_e := goodInj.filter fun S ↦ ∀ i : Fin d, ∃ A ∈ e, A.1 = S i
      let φ := (e.equivFinOfCardEq (H.edge_card e he)).symm
      let toFun (S : Fin d → Finset X) (i : Fin d) : Fin d :=
        if h : ∃ A ∈ e, A.1 = S i then φ.symm ⟨h.choose, h.choose_spec.1⟩ else ⟨0, by omega⟩
      have htoFun_spec : ∀ S, (∀ i, ∃ A ∈ e, A.1 = S i) → Function.Injective S →
          Function.Injective (toFun S) := by
        intro S hS_e hS_inj i₁ i₂ h_eq
        dsimp only [toFun] at h_eq
        rw [dite_eq_left (hS_e i₁), dite_eq_left (hS_e i₂)] at h_eq
        have hAeq := congrArg (fun x : ↥e ↦ x.1.1) (φ.symm.injective h_eq)
        exact hS_inj ((hS_e i₁).choose_spec.2.symm.trans (hAeq.trans (hS_e i₂).choose_spec.2))
      have hinj : Set.InjOn toFun (goodInj_e : Set (Fin d → Finset X)) := by
        intro S₁ hS₁ S₂ hS₂ heq
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hS₁)).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hS₂)).2
        funext i
        have hi := congrFun heq i
        dsimp only [toFun] at hi
        rw [dite_eq_left (h1 i), dite_eq_left (h2 i)] at hi
        have hAeq := congrArg (fun x : ↥e ↦ x.1.1) (φ.symm.injective hi)
        exact (h1 i).choose_spec.2.symm.trans (hAeq.trans (h2 i).choose_spec.2)
      let permOf (S : Fin d → Finset X) : Equiv.Perm (Fin d) :=
        if h : S ∈ goodInj_e then Equiv.ofBijective (toFun S)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨htoFun_spec S
            (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1, rfl⟩)
        else Equiv.refl (Fin d)
      have hinj_eq : Set.InjOn permOf (goodInj_e : Set (Fin d → Finset X)) := by
        intro S₁ hS₁ S₂ hS₂ heq
        dsimp only [permOf] at heq
        rw [dite_eq_left (Finset.mem_coe.mp hS₁), dite_eq_left (Finset.mem_coe.mp hS₂)] at heq
        exact hinj hS₁ hS₂ (funext fun i ↦ congrArg (fun σ : Equiv.Perm (Fin d) ↦ σ i) heq)
      calc #goodInj_e
          = #(goodInj_e.image permOf) := (Finset.card_image_of_injOn hinj_eq).symm
        _ ≤ #(Finset.univ : Finset (Equiv.Perm (Fin d))) :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = d.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    calc #goodInj
        ≤ #(H.edges.biUnion fun e ↦ goodInj.filter fun S ↦ ∀ i : Fin d, ∃ A ∈ e, A.1 = S i) :=
          Finset.card_le_card hfib_sub
      _ ≤ ∑ e ∈ H.edges, #(goodInj.filter fun S ↦ ∀ i : Fin d, ∃ A ∈ e, A.1 = S i) :=
          Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ H.edges, d.factorial := Finset.sum_le_sum hfib_le
      _ = d.factorial * #H.edges := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hH_compl_lt : (#H.compl.edges : ℝ) <
      (((2 * k - 1).choose (d - 1) : ℝ))⁻¹ *
        ((Fintype.card V - (2 * k : ℕ) + 1 : ℝ) / (Fintype.card V - d + 1 : ℝ)) *
        ((Fintype.card V).choose d : ℝ) := by
    have hsum : (#H.edges : ℝ) + (#H.compl.edges : ℝ) = (N.choose d : ℝ) := by
      rw [← hV_card]; exact_mod_cast H.card_edges_add_card_edges_compl
    have hN_choose_d_le : (N.choose d : ℝ) ≤ (N : ℝ) ^ d / (d.factorial : ℝ) :=
      choose_le_pow_div_factorial N d
    have hH_gt : (1 - (1 / 2 : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹) * (N.choose d : ℝ) <
        (#H.edges : ℝ) := by
      have hfac_pos : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr d.factorial_pos
      have h1 : (1 - (1 / 2 : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹) * (N : ℝ) ^ d /
          (d.factorial : ℝ) < (#H.edges : ℝ) := by
        have hgi : (#goodInj : ℝ) ≤ (d.factorial : ℝ) * (#H.edges : ℝ) := by
          exact_mod_cast hgoodInj_le_H
        rw [div_lt_iff₀ hfac_pos]; linarith
      have hcoeff_nn : 0 ≤ 1 - (1 / 2 : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹ := by
        have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        have h2k_ge1 : (1 : ℝ) ≤ (2 * (k : ℝ)) ^ (d - 1) := one_le_pow₀ (by linarith)
        linarith [inv_le_one_of_one_le₀ h2k_ge1]
      have h2 : (1 - (1 / 2 : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹) * (N.choose d : ℝ) ≤
          (1 - (1 / 2 : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹) * ((N : ℝ) ^ d / (d.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hN_choose_d_le hcoeff_nn
      have heq_mul : (1 - (1 / 2 : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹) *
          ((N : ℝ) ^ d / (d.factorial : ℝ)) =
          (1 - (1 / 2 : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹) * (N : ℝ) ^ d /
            (d.factorial : ℝ) := by ring
      linarith
    have hH_compl_ub : (#H.compl.edges : ℝ) <
        (1 / 2 : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹ * (N.choose d : ℝ) := by linarith
    have hchoose_inv_ge : (24 : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹ ≤
        (((2 * k - 1).choose (d - 1) : ℝ))⁻¹ := by
      have h1 : ((2 * k - 1).choose (d - 1) : ℝ) ≤
          (2 * (k : ℝ)) ^ (d - 1) / ((d - 1).factorial : ℝ) := by
        have h2k_le : ((2 * k - 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
          exact_mod_cast Nat.sub_le (2 * k) 1
        exact (choose_le_pow_div_factorial (2 * k - 1) (d - 1)).trans
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h2k_le _)
            (Nat.cast_nonneg _))
      have h24_le : (24 : ℝ) ≤ ((d - 1).factorial : ℝ) := by
        exact_mod_cast (show 24 ≤ (d - 1).factorial from
          (by decide : 24 ≤ Nat.factorial 4).trans (Nat.factorial_le (by omega : 4 ≤ d - 1)))
      have hchoose_pos : (0 : ℝ) < ((2 * k - 1).choose (d - 1) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : d - 1 ≤ 2 * k - 1)
      have h2k_pos : (0 : ℝ) < (2 * (k : ℝ)) ^ (d - 1) := by positivity
      calc (24 : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹
          ≤ ((d - 1).factorial : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹ := by gcongr
        _ = ((2 * (k : ℝ)) ^ (d - 1) / ((d - 1).factorial : ℝ))⁻¹ := by
            rw [inv_div, div_eq_mul_inv, mul_comm]
        _ ≤ (((2 * k - 1).choose (d - 1) : ℝ))⁻¹ := inv_anti₀ hchoose_pos h1
    have hfrac_ge : (1 / 2 : ℝ) ≤
        ((Fintype.card V - (2 * k : ℕ) + 1 : ℝ) / (Fintype.card V - d + 1 : ℝ)) := by
      rw [hV_card]
      have hN4kR : (4 * k : ℝ) ≤ N := by exact_mod_cast hN_4k
      have hdR : (5 : ℝ) ≤ d := by exact_mod_cast hd5
      have hden_pos : 0 < (N : ℝ) - d + 1 := by
        have : (d : ℝ) ≤ N := by exact_mod_cast (by omega : d ≤ N)
        linarith
      rw [le_div_iff₀ hden_pos]; push_cast; linarith
    have hRHS_gt : (1 / 2 : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹ * (N.choose d : ℝ) <
        (((2 * k - 1).choose (d - 1) : ℝ))⁻¹ *
          ((Fintype.card V - (2 * k : ℕ) + 1 : ℝ) / (Fintype.card V - d + 1 : ℝ)) *
          ((Fintype.card V).choose d : ℝ) := by
      rw [hV_card]
      have hN_choose_pos : (0 : ℝ) < (N.choose d : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : d ≤ N)
      have hfrac_ge' : (1 / 2 : ℝ) ≤ ((N - (2 * k : ℕ) + 1 : ℝ) / (N - d + 1 : ℝ)) :=
        hV_card ▸ hfrac_ge
      have hmul : (12 : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹ ≤
          (((2 * k - 1).choose (d - 1) : ℝ))⁻¹ *
            ((N - (2 * k : ℕ) + 1 : ℝ) / (N - d + 1 : ℝ)) := by
        calc (12 : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹
            = (24 : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹ * (1 / 2 : ℝ) := by ring
          _ ≤ (((2 * k - 1).choose (d - 1) : ℝ))⁻¹ *
                ((N - (2 * k : ℕ) + 1 : ℝ) / (N - d + 1 : ℝ)) :=
              mul_le_mul hchoose_inv_ge hfrac_ge' (by norm_num) (by positivity)
      have h12 : (1 / 2 : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹ <
          (12 : ℝ) * ((2 * (k : ℝ)) ^ (d - 1))⁻¹ := by
        have hpos : (0 : ℝ) < ((2 * (k : ℝ)) ^ (d - 1))⁻¹ := by positivity
        exact mul_lt_mul_of_pos_right (by norm_num) hpos
      exact mul_lt_mul_of_pos_right (h12.trans_le hmul) hN_choose_pos
    rw [hV_card] at hRHS_gt ⊢
    exact hH_compl_ub.trans hRHS_gt
  have hindep_ge : 2 * k ≤ H.compl.indepNum :=
    turan_bound (by omega : 2 ≤ d) hN_d (hV_card ▸ hN_2k) H.compl hH_compl_lt
  obtain ⟨I_clq, hI_strong, hI_card⟩ :=
    H.compl.exists_isStrongIndep_card_eq_indepNum (by omega : 1 ≤ d)
  obtain ⟨K, hKI, hK_card⟩ := Finset.exists_subset_card_eq (hI_card ▸ hindep_ge)
  have hK_edges : ∀ e ∈ K.powersetCard d, e ∈ H.edges := fun e he ↦ by
    by_contra hnot
    have he' := Finset.mem_powersetCard.mp he
    have he_compl : e ∈ H.compl.edges :=
      TauCeti.UniformHypergraph.mem_compl_edges_iff.mpr ⟨he'.2, hnot⟩
    exact (TauCeti.UniformHypergraph.isStrongIndep_iff.mp hI_strong) e he_compl
      (he'.1.trans hKI)
  let G : SimpleGraph ↥K :=
    { Adj := fun u v ↦ u ≠ v ∧ ¬ Disjoint u.1.1 v.1.1
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hd ↦ h.2 hd.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hG_sub : ∀ S : Finset ↥K, #S = d →
      ∃ I ⊆ S, #I = r ∧ G.IsIndepSet (I : Set ↥K) := by
    intro S hS
    let e : Finset V := S.image Subtype.val
    have he_mem : e ∈ K.powersetCard d := Finset.mem_powersetCard.mpr ⟨fun v hv ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv; exact u.2, by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, hS]⟩
    obtain ⟨T, hTgood, hTe⟩ := (Finset.mem_filter.mp (hK_edges e he_mem)).2
    obtain ⟨f, hfinj, hfdisj⟩ := (isRGoodTuple_iff r T).mp (Finset.mem_filter.mp hTgood).2.2
    have hcoord : ∀ j : Fin r, ∃ u ∈ S, u.1.1 = T (f j) := fun j ↦ by
      obtain ⟨A, hAe, hAT⟩ := hTe (f j)
      obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hAe
      exact ⟨u, huS, hAT⟩
    choose u huS huT using hcoord
    have hu_inj : Function.Injective u := fun j₁ j₂ h ↦ by
      have hT_inj : Function.Injective T := (Finset.mem_filter.mp hTgood).2.1
      exact hfinj (hT_inj ((huT j₁).symm.trans ((congrArg (fun v : ↥K ↦ v.1.1) h).trans
        (huT j₂))))
    refine ⟨Finset.univ.image u, fun v hv ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact huS j, by
      rw [Finset.card_image_of_injective _ hu_inj, Finset.card_fin], fun v hv w hw hne hadj ↦ ?_⟩
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hv hw
    obtain ⟨j₁, rfl⟩ := hv
    obtain ⟨j₂, rfl⟩ := hw
    have hdisj := hfdisj fun h ↦ hne (congrArg u h)
    dsimp only [Function.onFun] at hdisj
    rw [← huT j₁, ← huT j₂] at hdisj
    exact hadj.2 hdisj
  have hG_indep0 :=
    lemma_alon_sudakov G hrd hd2r (by rw [Fintype.card_coe, hK_card]; omega) hG_sub
  have hG_indep : 2 * k - d + 1 ≤ G.indepNum := by
    rwa [Fintype.card_coe, hK_card] at hG_indep0
  obtain ⟨I₀, hI₀⟩ := G.exists_isNIndepSet_indepNum
  have hk_I₀ : k ≤ #I₀ := by rw [hI₀.card_eq]; omega
  obtain ⟨J, hJI₀, hJ_card⟩ := Finset.exists_subset_card_eq hk_I₀
  let eJ := (J.equivFinOfCardEq hJ_card).symm
  let S : Fin k → Finset X := fun i ↦ (eJ i).1.1.1
  have hS_disj : Pairwise (Disjoint on S) := fun i₁ i₂ hi ↦ by
    have hu1 : (eJ i₁).1 ∈ I₀ := hJI₀ (eJ i₁).2
    have hu2 : (eJ i₂).1 ∈ I₀ := hJI₀ (eJ i₂).2
    have hne : (eJ i₁).1 ≠ (eJ i₂).1 := fun h ↦ hi (eJ.injective (Subtype.ext h))
    by_contra hnot
    exact hI₀.isIndepSet hu1 hu2 hne ⟨hne, hnot⟩
  have hS_ne : ∀ i, (S i).Nonempty := fun i ↦ by
    have hmem := Finset.mem_powersetCard.mp (eJ i).1.1.2
    exact Finset.card_pos.mp (by rw [hmem.2]; omega)
  have hbase : ∀ I : Finset (Fin k), #I = d →
      ∃ F ∈ nerve C (P : Set X), ∀ i ∈ I, (S i : Set X) ∈ F := by
    intro I hI
    let eI : Finset V := I.image fun i ↦ (eJ i).1.1
    have hinj_eJ : Function.Injective (fun i : Fin k ↦ (eJ i).1.1) :=
      Subtype.val_injective.comp (Subtype.val_injective.comp eJ.injective)
    have heI_mem : eI ∈ K.powersetCard d := Finset.mem_powersetCard.mpr ⟨fun v hv ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact (eJ i).1.2, by
      rw [Finset.card_image_of_injective _ hinj_eJ, hI]⟩
    obtain ⟨T, hTgood, hTe⟩ := (Finset.mem_filter.mp (hK_edges eI heI_mem)).2
    have hT_nerve : Set.range (fun j ↦ (T j : Set X)) ∈ nerve C (P : Set X) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hTgood).1).2
    refine ⟨Set.range (fun j ↦ (T j : Set X)), hT_nerve, fun i hi ↦ ?_⟩
    have hv_mem : (eJ i).1.1 ∈ eI := Finset.mem_image.mpr ⟨i, hi, rfl⟩
    let f : Fin d → ↥eI := fun j ↦ ⟨(hTe j).choose, (hTe j).choose_spec.1⟩
    have hf_inj : Function.Injective f := fun j₁ j₂ h ↦
      (Finset.mem_filter.mp hTgood).2.1 ((hTe j₁).choose_spec.2.symm.trans
        ((congrArg (fun a : ↥eI ↦ a.1.1) h).trans (hTe j₂).choose_spec.2))
    have hcard_eI : Fintype.card ↥eI = d := by
      rw [Fintype.card_coe, Finset.card_image_of_injective _ hinj_eJ, hI]
    obtain ⟨j, hj⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by
      rw [Fintype.card_fin, hcard_eI]⟩).2 ⟨(eJ i).1.1, hv_mem⟩
    exact ⟨j, congrArg ((↑) : Finset X → Set X)
      ((hTe j).choose_spec.2.symm.trans (congrArg (fun a : ↥eI ↦ a.1.1) hj))⟩
  obtain ⟨F, hF_nerve, hF_mem⟩ :=
    nerve_join_ind hr₂.le hrd S hbase k Finset.univ (by rw [Finset.card_fin]; exact hkd)
      (Finset.card_fin k)
  have hrange_nerve : Set.range (fun i ↦ (S i : Set X)) ∈ nerve C (P : Set X) :=
    isNerveDownset_iff.mp (nerve_isNerveDownset C (P : Set X)) hF_nerve
      (by rintro _ ⟨i, rfl⟩; exact hF_mem i (Finset.mem_univ i))
  refine (nerve_hasRadonPartition_iff_exists_disjoint C (by omega : 1 ≤ k) (P : Set X)).mpr
    ⟨fun i ↦ (S i : Set X), fun i₁ i₂ hi ↦ ?_, fun i ↦ Finset.coe_nonempty.mpr (hS_ne i),
      hrange_nerve⟩
  exact Finset.disjoint_coe.mpr (hS_disj hi)

/-- **Boundary counterexample for Theorem 1 (`eckhoff.tex:127-134`)**: the bound
`r_k ≤ c(r₂) * k^2 * (log k)^2` fails at `k = 1` for every function `c : ℕ → ℝ`, as witnessed by
the discrete convexity space on `Fin 1`, which has `r₂ = 2` and
`r₁ = 1 > c(2) · 1² · (log 1)² = 0`. -/
theorem thmklogk_false_at_one (c : ℕ → ℝ) :
    ¬ ∀ {X : Type} (C : Convex.ClosureSpace X) {r₂ : ℕ},
      C.radonNumber 2 = (r₂ : ℕ∞) → ∀ {k : ℕ}, 1 ≤ k →
        ∃ rk : ℕ, C.radonNumber k = (rk : ℕ∞) ∧
          (rk : ℝ) ≤ c r₂ * (k : ℝ) ^ 2 * (Real.log k) ^ 2 := by
  intro h
  let C : Convex.ClosureSpace (Fin 1) := (Convex.ConvexStructure.discrete (Fin 1)).toClosureSpace
  have hr2 : C.radonNumber 2 = ((2 : ℕ) : ℕ∞) := by
    have h0 := Convex.ClosureSpace.radonNumber_discrete_fin (n := 1) (k := 2) (by decide)
    simpa [C] using h0.trans (by norm_num)
  obtain ⟨rk, hr1, hle⟩ := h C hr2 (by decide : 1 ≤ 1)
  have hrk1 : rk = 1 := Nat.cast_injective (hr1.symm.trans C.radonNumber_one)
  simp only [hrk1, Nat.cast_one, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero] at hle
  norm_num at hle

/-- **Theorem 1 (sharp `k ≥ 2` repair, `eckhoff.tex:127-134, 497-571`)**: there exists a positive
function `c : ℕ → ℝ` depending only on `r₂` such that every convexity space with
`C.radonNumber 2 = r₂` satisfies `C.radonNumber k = rk ≤ c r₂ * k^2 * (Real.log k)^2` for all
`k ≥ 2`. -/
theorem radonNumber_le_const_mul_sq_mul_log_sq :
    ∃ c : ℕ → ℝ, (∀ r, 0 < c r) ∧
      ∀ {X : Type*} (C : Convex.ClosureSpace X) {r₂ : ℕ}, C.radonNumber 2 = (r₂ : ℕ∞) →
        ∀ {k : ℕ}, 2 ≤ k → ∃ rk : ℕ, C.radonNumber k = (rk : ℕ∞) ∧
          (rk : ℝ) ≤ c r₂ * (k : ℝ) ^ 2 * (Real.log k) ^ 2 := by
  refine ⟨bukhConst, bukhConst_pos, ?_⟩
  intro X C r₂ hr₂ k hk
  have hsq_log : (1 : ℝ) ≤ (k : ℝ) ^ 2 * (Real.log k) ^ 2 := one_le_sq_mul_log_sq hk
  have extract_rk : ∀ {n : ℕ}, C.radonNumber k ≤ (n : ℕ∞) →
      ∃ rk : ℕ, C.radonNumber k = (rk : ℕ∞) ∧ (rk : ℝ) ≤ (n : ℝ) := by
    intro n hn
    have hne : C.radonNumber k ≠ ⊤ := fun htop ↦ by simp [htop] at hn
    obtain ⟨rk, hrk⟩ := ENat.ne_top_iff_exists.mp hne
    refine ⟨rk, hrk.symm, ?_⟩
    exact_mod_cast Nat.cast_le.mp (hrk ▸ hn)
  rcases Nat.eq_zero_or_pos r₂ with rfl | hr₂_pos
  · have h1 := C.one_le_radonNumber (by decide : 1 ≤ 2)
    rw [hr₂] at h1
    simp at h1
  · by_cases hr3 : r₂ ≤ 3
    · have hconst : bukhConst r₂ = 12 := by simp [bukhConst, hr3]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr₂_pos) with rfl | hr2_ge2
      · have hempty : IsEmpty X := by
          by_contra hne
          rw [not_isEmpty_iff] at hne
          have h2 := C.two_le_radonNumber (by decide : 2 ≤ 2)
          rw [hr₂] at h2
          exact absurd h2 (by decide)
        obtain ⟨rk, hrk, hle⟩ := extract_rk (by
          rw [C.radonNumber_of_isEmpty (by omega : 1 ≤ k)]; exact le_rfl)
        refine ⟨rk, hrk, ?_⟩
        rw [hconst]
        calc (rk : ℝ) ≤ 1 := by exact_mod_cast hle
          _ ≤ 12 * ((k : ℝ) ^ 2 * (Real.log k) ^ 2) := by linarith
          _ = 12 * (k : ℝ) ^ 2 * (Real.log k) ^ 2 := by ring
      · let u : ℕ := Nat.clog 2 k
        have hu1 : 1 ≤ u := Nat.clog_pos (by decide : 1 < 2) hk
        have hku : k ≤ 2 ^ u := Nat.le_pow_clog (by decide : 1 < 2) k
        have hlt_k : 2 ^ (u - 1) < k := by
          simpa [u, Nat.pred_eq_sub_one] using
            Nat.pow_pred_clog_lt_self 2 (by omega : 1 < k)
        have hrad_le : C.radonNumber k ≤ ((r₂ ^ u : ℕ) : ℕ∞) :=
          (C.radonNumber_mono_left (by omega : 1 ≤ k) hku).trans
            (radonNumber_pow_two_le C hr₂.le u)
        obtain ⟨rk, hrk, hle⟩ := extract_rk hrad_le
        refine ⟨rk, hrk, ?_⟩
        have hpow_le : r₂ ^ u ≤ 3 * (2 ^ (u - 1)) ^ 2 := by
          calc r₂ ^ u ≤ 3 ^ u := Nat.pow_le_pow_left hr3 u
            _ = 3 * 3 ^ (u - 1) := by
                obtain ⟨u', hu'⟩ := Nat.exists_eq_add_of_le' hu1
                rw [hu', Nat.add_sub_cancel, pow_succ']
            _ ≤ 3 * 4 ^ (u - 1) := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by decide) _)
            _ = 3 * (2 ^ (u - 1)) ^ 2 := by
                rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul,
                  show 2 * (u - 1) = (u - 1) * 2 by ring, pow_mul]
        have hrk_lt : (rk : ℝ) ≤ 3 * (k : ℝ) ^ 2 := by
          have h1 : (rk : ℝ) ≤ 3 * ((2 : ℝ) ^ (u - 1)) ^ 2 := by
            have h1' : (rk : ℝ) ≤ ((3 * (2 ^ (u - 1)) ^ 2 : ℕ) : ℝ) :=
              hle.trans (by exact_mod_cast hpow_le)
            simpa using h1'
          have h2 : (2 : ℝ) ^ (u - 1) ≤ (k : ℝ) := by
            have h2' : ((2 ^ (u - 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast hlt_k.le
            simpa using h2'
          have h2sq : ((2 : ℝ) ^ (u - 1)) ^ 2 ≤ (k : ℝ) ^ 2 := by gcongr
          linarith
        have hlogk : (1 / 4 : ℝ) ≤ (Real.log k) ^ 2 := by
          have hlog := one_half_le_log_two.trans
            (Real.log_le_log (by norm_num) (by exact_mod_cast hk : (2 : ℝ) ≤ k))
          nlinarith only [hlog]
        rw [hconst]
        calc (rk : ℝ) ≤ 3 * (k : ℝ) ^ 2 := hrk_lt
          _ = 12 * (k : ℝ) ^ 2 * (1 / 4) := by ring
          _ ≤ 12 * (k : ℝ) ^ 2 * (Real.log k) ^ 2 := by gcongr
    · have hr4 : 4 ≤ r₂ := by omega
      have hnot3 : ¬ r₂ ≤ 3 := by omega
      by_cases hkd : k < bukhDim r₂
      · let u : ℕ := Nat.clog 2 (bukhDim r₂)
        have hku : k ≤ 2 ^ u := hkd.le.trans (Nat.le_pow_clog (by decide : 1 < 2) _)
        have hrad_le : C.radonNumber k ≤ ((r₂ ^ u : ℕ) : ℕ∞) :=
          (C.radonNumber_mono_left (by omega : 1 ≤ k) hku).trans
            (radonNumber_pow_two_le C hr₂.le u)
        obtain ⟨rk, hrk, hle⟩ := extract_rk hrad_le
        refine ⟨rk, hrk, ?_⟩
        have hc_ge : ((r₂ ^ u : ℕ) : ℝ) ≤ bukhConst r₂ := by
          simp only [bukhConst, hnot3, ↓reduceIte]; push_cast; exact le_max_left _ _
        calc (rk : ℝ) ≤ (r₂ ^ u : ℕ) := hle
          _ ≤ bukhConst r₂ * 1 := by linarith
          _ ≤ bukhConst r₂ * ((k : ℝ) ^ 2 * (Real.log k) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_log (bukhConst_pos r₂).le
          _ = bukhConst r₂ * (k : ℝ) ^ 2 * (Real.log k) ^ 2 := by ring
      · have hkd_ge : bukhDim r₂ ≤ k := Nat.le_of_not_lt hkd
        obtain ⟨rk, hrk, hle⟩ :=
          extract_rk (radonNumber_le_of_four_le_of_large C hr4 hr₂ hkd_ge)
        refine ⟨rk, hrk, ?_⟩
        have hc_ge : bukhC4 r₂ + 1 ≤ bukhConst r₂ := by
          simp only [bukhConst, hnot3, ↓reduceIte]; exact le_max_right _ _
        have hC4_nn : (0 : ℝ) ≤ bukhC4 r₂ :=
          le_trans (by positivity : (0 : ℝ) ≤ 2 * (bukhD r₂ : ℝ)) (le_max_left _ _)
        have hceil_lt : (Nat.ceil (bukhC4 r₂ * (k : ℝ) ^ 2 * (Real.log k) ^ 2) : ℝ) ≤
            bukhC4 r₂ * (k : ℝ) ^ 2 * (Real.log k) ^ 2 + 1 := by
          rcases Nat.eq_zero_or_pos
              (Nat.ceil (bukhC4 r₂ * (k : ℝ) ^ 2 * (Real.log k) ^ 2)) with h0 | _
          · rw [h0, Nat.cast_zero]
            have : 0 ≤ bukhC4 r₂ * (k : ℝ) ^ 2 * (Real.log k) ^ 2 := by positivity
            linarith
          · exact (Nat.ceil_lt_add_one (by positivity)).le
        calc (rk : ℝ) ≤ bukhC4 r₂ * (k : ℝ) ^ 2 * (Real.log k) ^ 2 + 1 := hle.trans hceil_lt
          _ ≤ bukhC4 r₂ * (k : ℝ) ^ 2 * (Real.log k) ^ 2 + (k : ℝ) ^ 2 * (Real.log k) ^ 2 := by
              linarith
          _ = (bukhC4 r₂ + 1) * (k : ℝ) ^ 2 * (Real.log k) ^ 2 := by ring
          _ ≤ bukhConst r₂ * (k : ℝ) ^ 2 * (Real.log k) ^ 2 := by gcongr

end MainUpperBound

end Papers.arxiv_1009_2384
