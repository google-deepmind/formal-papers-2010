module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Constantin Lalescu (C.C. Lalescu),
   "Patterns in the sine map bifurcation diagram", arXiv:1011.6552v1 (2010-11-30),
   https://arxiv.org/abs/1011.6552. Original paper copyright (c) 2010 Cristian Constantin
   Lalescu, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see Sections 5-6 at https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_1011_6552.Defs

/-!
# Pattern Curve Intersections, Asymptotic Limits, and Concrete Orbits

This module proves the exact intersection and limit-inclusion theorems for the pattern curves
`fiberPatternCurves` and `patternCurves`, together with concrete non-degenerate witnesses on the
real sine map `psi`, `patternCurves`, and `sineBifurcationSet`:

1. **Curve intersection theorems (Sections 3–5)**:
   - For an odd function `f : ℝ → ℝ` and `n < m`, any point
     `p ∈ fiberPatternCurves f n ∩ fiberPatternCurves f m` is periodic under `skewFiberMap f` of
     period `m - n` or `2 * (m - n)`, hence lies in `fiberInvariantLimit f` whenever `n ≠ m`.
   - For an even function `f : ℝ → ℝ` and `n < m`, any point
     `p ∈ fiberPatternCurves f n ∩ fiberPatternCurves f m` is periodic under `skewFiberMap f` of
     period `if n = 0 then m else m - n`, hence lies in `fiberInvariantLimit f` whenever `n ≠ m`.
   - Specializing to `Real.sin` yields the sine-map intersection theorems for `patternCurves` and
     `sineBifurcationSet`.
2. **Asymptotic limit inclusions (Sections 4–5)**:
   - Both `Filter.limsup (fiberPatternCurves f) Filter.atTop` and
     `Filter.liminf (fiberPatternCurves f) Filter.atTop` lie inside `fiberInvariantLimit f` for
     every `f : ℝ → ℝ`, and analogously for `patternCurves` inside `sineBifurcationSet`.
3. **Concrete non-degenerate witnesses**:
   - `(Real.pi / 2, Real.pi / 2)` lies in `patternCurves 0 ∩ patternCurves 1` and in
     `sineBifurcationSet`, with `Function.minimalPeriod psi (Real.pi / 2, Real.pi / 2) = 1`.
   - `(3 * Real.pi / 2, 3 * Real.pi / 2)` lies in `patternCurves 0 ∩ patternCurves 1` and in
     `sineBifurcationSet`, with `Function.minimalPeriod psi (3 * Real.pi / 2, 3 * Real.pi / 2) = 2`
     (realizing the `2 * (m - n)` cross-branch period strictly distinct from fixed points).
   - `(0, 1) ∉ sineBifurcationSet`, certifying nontriviality of `sineBifurcationSet`.

## Main declarations

- `Papers.«arxiv-1011.6552».isPeriodicPt_of_mem_fiberPatternCurves_inter_of_odd`,
  `Papers.«arxiv-1011.6552».isPeriodicPt_of_mem_fiberPatternCurves_inter_of_even`,
  `Papers.«arxiv-1011.6552».fiberPatternCurves_inter_subset_of_odd`,
  `Papers.«arxiv-1011.6552».fiberPatternCurves_inter_subset_of_even`,
  `Papers.«arxiv-1011.6552».fiberPatternCurves_inter_subset_of_odd_or_even`.
- `Papers.«arxiv-1011.6552».isPeriodicPt_of_mem_patternCurves_inter`,
  `Papers.«arxiv-1011.6552».patternCurves_inter_subset_sineBifurcationSet`.
- `Papers.«arxiv-1011.6552».limsup_fiberPatternCurves_subset`,
  `Papers.«arxiv-1011.6552».liminf_fiberPatternCurves_subset`,
  `Papers.«arxiv-1011.6552».limsup_patternCurves_subset_sineBifurcationSet`,
  `Papers.«arxiv-1011.6552».liminf_patternCurves_subset_sineBifurcationSet`.
- `Papers.«arxiv-1011.6552».pi_div_two_mem_patternCurves_inter`,
  `Papers.«arxiv-1011.6552».minimalPeriod_psi_pi_div_two`,
  `Papers.«arxiv-1011.6552».three_pi_div_two_mem_patternCurves_inter`,
  `Papers.«arxiv-1011.6552».minimalPeriod_psi_three_pi_div_two`,
  `Papers.«arxiv-1011.6552».pi_div_two_mem_sineBifurcationSet`,
  `Papers.«arxiv-1011.6552».three_pi_div_two_mem_sineBifurcationSet`,
  `Papers.«arxiv-1011.6552».zero_one_notMem_sineBifurcationSet`.

## Source correspondence

- `sinemap.tex` (`arXiv:1011.6552v1`):
  - Section 3 (Patterns, Eq. (6)) and Section 4 (Exact results, Eqs. (7)–(12)):
    `isPeriodicPt_of_mem_patternCurves_inter`, `patternCurves_inter_subset_sineBifurcationSet`.
  - Section 4 (Exact results, line 112):
    `limsup_patternCurves_subset_sineBifurcationSet`,
    `liminf_patternCurves_subset_sineBifurcationSet`.
  - Section 5 (Generalization, Eqs. (13)–(15), line 128):
    `isPeriodicPt_of_mem_fiberPatternCurves_inter_of_odd`,
    `isPeriodicPt_of_mem_fiberPatternCurves_inter_of_even`,
    `fiberPatternCurves_inter_subset_of_odd`,
    `fiberPatternCurves_inter_subset_of_even`,
    `fiberPatternCurves_inter_subset_of_odd_or_even`,
    `limsup_fiberPatternCurves_subset`, `liminf_fiberPatternCurves_subset`.
  - Sections 2–4 (Concrete periodic orbits and non-triviality of `sineBifurcationSet`):
    `pi_div_two_mem_patternCurves_inter`, `minimalPeriod_psi_pi_div_two`,
    `three_pi_div_two_mem_patternCurves_inter`, `minimalPeriod_psi_three_pi_div_two`,
    `pi_div_two_mem_sineBifurcationSet`, `three_pi_div_two_mem_sineBifurcationSet`,
    `zero_one_notMem_sineBifurcationSet`.

## Formalization notes

Section 5 of `sinemap.tex` (`arXiv:1011.6552v1`, Eqs. (13)–(15), lines 114–128) states
`D^(n) ∩ D^(m) ⊂ D` for general `f : ℝ → [-1, 1]` (`f(ℝ) = [-1, 1]`) by referring to the Section 4
argument; without a parity hypothesis on `f`, cross-branch intersections need not remain in
`fiberInvariantLimit f`. Accordingly, the intersection theorems in this module assume
`Function.Odd f` or `Function.Even f`, while the asymptotic inclusions hold for every `f : ℝ → ℝ`.
-/

public section

namespace Papers.arxiv_1011_6552

section CurveIntersections

private theorem isPeriodicPt_two_mul_of_eq_iterate_reflY {f : ℝ → ℝ} (hf : Function.Odd f)
    (k : ℕ) {p : ℝ × ℝ} (hp : p = (skewFiberMap f)^[k] (reflY p)) :
    Function.IsPeriodicPt (skewFiberMap f) (2 * k) p := by
  have hstep : (skewFiberMap f)^[k] p = reflY p := by
    have hcomm : reflY ((skewFiberMap f)^[k] p) = p := by
      rw [← iterate_skewFiberMap_reflY_of_odd hf k p, ← hp]
    exact (reflY_reflY _).symm.trans (congrArg reflY hcomm)
  rw [Function.IsPeriodicPt, Function.IsFixedPt, two_mul, Function.iterate_add_apply, hstep, ← hp]

private theorem iterate_skewFiberMap_neg_eq_of_even {f : ℝ → ℝ} (hf : Function.Even f)
    {k : ℕ} (hk : 0 < k) (a : ℝ) :
    (skewFiberMap f)^[k] (a, -a) = (skewFiberMap f)^[k] (a, a) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
  congr 1
  rw [skewFiberMap_apply, skewFiberMap_apply, hf a]

/-- For an odd function `f : ℝ → ℝ` and `n < m`, every point in the intersection
`fiberPatternCurves f n ∩ fiberPatternCurves f m` is a periodic point of `skewFiberMap f` of
period `m - n` or `2 * (m - n)`. -/
theorem isPeriodicPt_of_mem_fiberPatternCurves_inter_of_odd {f : ℝ → ℝ} (hf : Function.Odd f)
    {n m : ℕ} {p : ℝ × ℝ} (hnm : n < m)
    (hp : p ∈ fiberPatternCurves f n ∩ fiberPatternCurves f m) :
    Function.IsPeriodicPt (skewFiberMap f) (m - n) p ∨
      Function.IsPeriodicPt (skewFiberMap f) (2 * (m - n)) p := by
  rcases p with ⟨a, b⟩
  have hk : m - n + n = m := Nat.sub_add_cancel hnm.le
  rcases (mem_fiberPatternCurves_pair_iff f n a b).1 hp.1 with hpn | hpn <;>
    rcases (mem_fiberPatternCurves_pair_iff f m a b).1 hp.2 with hpm | hpm
  · refine Or.inl ?_
    rw [Function.IsPeriodicPt, Function.IsFixedPt]
    calc
      (skewFiberMap f)^[m - n] (a, b)
          = (skewFiberMap f)^[m - n] ((skewFiberMap f)^[n] (a, a)) := by rw [hpn]
      _ = (skewFiberMap f)^[m] (a, a) := by rw [← Function.iterate_add_apply, hk]
      _ = (a, b) := hpm.symm
  · have hcross : (a, b) = (skewFiberMap f)^[m - n] (reflY (a, b)) := by
      calc
        (a, b) = (skewFiberMap f)^[m] (a, -a) := hpm
        _ = (skewFiberMap f)^[m - n] ((skewFiberMap f)^[n] (reflY (a, a))) := by
          rw [reflY_apply, ← Function.iterate_add_apply, hk]
        _ = (skewFiberMap f)^[m - n] (reflY (a, b)) := by
          rw [iterate_skewFiberMap_reflY_of_odd hf n (a, a), ← hpn]
    exact Or.inr (isPeriodicPt_two_mul_of_eq_iterate_reflY hf (m - n) hcross)
  · have hrefl : reflY (a, -a) = (a, a) := by rw [reflY_apply, neg_neg]
    have hcross : (a, b) = (skewFiberMap f)^[m - n] (reflY (a, b)) := by
      calc
        (a, b) = (skewFiberMap f)^[m] (a, a) := hpm
        _ = (skewFiberMap f)^[m - n] ((skewFiberMap f)^[n] (reflY (a, -a))) := by
          rw [hrefl, ← Function.iterate_add_apply, hk]
        _ = (skewFiberMap f)^[m - n] (reflY (a, b)) := by
          rw [iterate_skewFiberMap_reflY_of_odd hf n (a, -a), ← hpn]
    exact Or.inr (isPeriodicPt_two_mul_of_eq_iterate_reflY hf (m - n) hcross)
  · refine Or.inl ?_
    rw [Function.IsPeriodicPt, Function.IsFixedPt]
    calc
      (skewFiberMap f)^[m - n] (a, b)
          = (skewFiberMap f)^[m - n] ((skewFiberMap f)^[n] (a, -a)) := by rw [hpn]
      _ = (skewFiberMap f)^[m] (a, -a) := by rw [← Function.iterate_add_apply, hk]
      _ = (a, b) := hpm.symm

/-- For an even function `f : ℝ → ℝ` and `n < m`, every point in the intersection
`fiberPatternCurves f n ∩ fiberPatternCurves f m` is a periodic point of `skewFiberMap f` of
period `if n = 0 then m else m - n`. -/
theorem isPeriodicPt_of_mem_fiberPatternCurves_inter_of_even {f : ℝ → ℝ} (hf : Function.Even f)
    {n m : ℕ} {p : ℝ × ℝ} (hnm : n < m)
    (hp : p ∈ fiberPatternCurves f n ∩ fiberPatternCurves f m) :
    Function.IsPeriodicPt (skewFiberMap f) (if n = 0 then m else m - n) p := by
  rcases p with ⟨a, b⟩
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le n) hnm
  have hpm : (a, b) = (skewFiberMap f)^[m] (a, a) := by
    rcases (mem_fiberPatternCurves_pair_iff f m a b).1 hp.2 with h | h
    · exact h
    · exact h.trans (iterate_skewFiberMap_neg_eq_of_even hf hm_pos a)
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte]
    rw [Function.IsPeriodicPt, Function.IsFixedPt]
    rcases (mem_fiberPatternCurves_pair_iff f 0 a b).1 (hn ▸ hp.1) with h | h
    · calc
        (skewFiberMap f)^[m] (a, b)
            = (skewFiberMap f)^[m] (a, a) := by rw [h, Function.iterate_zero_apply]
        _ = (a, b) := hpm.symm
    · calc
        (skewFiberMap f)^[m] (a, b)
            = (skewFiberMap f)^[m] (a, -a) := by rw [h, Function.iterate_zero_apply]
        _ = (skewFiberMap f)^[m] (a, a) := iterate_skewFiberMap_neg_eq_of_even hf hm_pos a
        _ = (a, b) := hpm.symm
  · simp only [hn, ↓reduceIte]
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hpn : (a, b) = (skewFiberMap f)^[n] (a, a) := by
      rcases (mem_fiberPatternCurves_pair_iff f n a b).1 hp.1 with h | h
      · exact h
      · exact h.trans (iterate_skewFiberMap_neg_eq_of_even hf hn_pos a)
    have hk : m - n + n = m := Nat.sub_add_cancel hnm.le
    rw [Function.IsPeriodicPt, Function.IsFixedPt]
    calc
      (skewFiberMap f)^[m - n] (a, b)
          = (skewFiberMap f)^[m - n] ((skewFiberMap f)^[n] (a, a)) := by rw [hpn]
      _ = (skewFiberMap f)^[m] (a, a) := by rw [← Function.iterate_add_apply, hk]
      _ = (a, b) := hpm.symm

/-- For an odd function `f : ℝ → ℝ` and distinct `n ≠ m`, the intersection
`fiberPatternCurves f n ∩ fiberPatternCurves f m` is contained in `fiberInvariantLimit f`. -/
theorem fiberPatternCurves_inter_subset_of_odd {f : ℝ → ℝ} (hf : Function.Odd f)
    {n m : ℕ} (hnm : n ≠ m) :
    fiberPatternCurves f n ∩ fiberPatternCurves f m ⊆ fiberInvariantLimit f := by
  intro p hp
  rcases lt_or_gt_of_ne hnm with hlt | hgt
  · have hsub_pos : 0 < m - n := Nat.sub_pos_of_lt hlt
    rcases isPeriodicPt_of_mem_fiberPatternCurves_inter_of_odd hf hlt hp with hper | hper
    · exact isPeriodicPt_mem_fiberInvariantLimit hsub_pos hper
    · exact isPeriodicPt_mem_fiberInvariantLimit (by omega) hper
  · have hsub_pos : 0 < n - m := Nat.sub_pos_of_lt hgt
    have hp' : p ∈ fiberPatternCurves f m ∩ fiberPatternCurves f n := ⟨hp.2, hp.1⟩
    rcases isPeriodicPt_of_mem_fiberPatternCurves_inter_of_odd hf hgt hp' with hper | hper
    · exact isPeriodicPt_mem_fiberInvariantLimit hsub_pos hper
    · exact isPeriodicPt_mem_fiberInvariantLimit (by omega) hper

/-- For an even function `f : ℝ → ℝ` and distinct `n ≠ m`, the intersection
`fiberPatternCurves f n ∩ fiberPatternCurves f m` is contained in `fiberInvariantLimit f`. -/
theorem fiberPatternCurves_inter_subset_of_even {f : ℝ → ℝ} (hf : Function.Even f)
    {n m : ℕ} (hnm : n ≠ m) :
    fiberPatternCurves f n ∩ fiberPatternCurves f m ⊆ fiberInvariantLimit f := by
  intro p hp
  rcases lt_or_gt_of_ne hnm with hlt | hgt
  · have hper := isPeriodicPt_of_mem_fiberPatternCurves_inter_of_even hf hlt hp
    have hpos : 0 < (if n = 0 then m else m - n) := by split_ifs <;> omega
    exact isPeriodicPt_mem_fiberInvariantLimit hpos hper
  · have hp' : p ∈ fiberPatternCurves f m ∩ fiberPatternCurves f n := ⟨hp.2, hp.1⟩
    have hper := isPeriodicPt_of_mem_fiberPatternCurves_inter_of_even hf hgt hp'
    have hpos : 0 < (if m = 0 then n else n - m) := by split_ifs <;> omega
    exact isPeriodicPt_mem_fiberInvariantLimit hpos hper

/-- For any function `f : ℝ → ℝ` that is either odd or even and distinct `n ≠ m`, the
intersection `fiberPatternCurves f n ∩ fiberPatternCurves f m` is contained in
`fiberInvariantLimit f`. -/
theorem fiberPatternCurves_inter_subset_of_odd_or_even {f : ℝ → ℝ}
    (hf : Function.Odd f ∨ Function.Even f) {n m : ℕ} (hnm : n ≠ m) :
    fiberPatternCurves f n ∩ fiberPatternCurves f m ⊆ fiberInvariantLimit f := by
  rcases hf with hodd | heven
  · exact fiberPatternCurves_inter_subset_of_odd hodd hnm
  · exact fiberPatternCurves_inter_subset_of_even heven hnm

/-- For `n < m`, every point in `patternCurves n ∩ patternCurves m` is a periodic point of `psi`
of period `m - n` or `2 * (m - n)`. -/
theorem isPeriodicPt_of_mem_patternCurves_inter {n m : ℕ} {p : ℝ × ℝ} (hnm : n < m)
    (hp : p ∈ patternCurves n ∩ patternCurves m) :
    Function.IsPeriodicPt psi (m - n) p ∨ Function.IsPeriodicPt psi (2 * (m - n)) p := by
  rw [psi_def]
  rw [patternCurves_def, patternCurves_def] at hp
  exact isPeriodicPt_of_mem_fiberPatternCurves_inter_of_odd Real.sin_neg hnm hp

/-- For distinct `n ≠ m`, the intersection `patternCurves n ∩ patternCurves m` is contained in
the sine map bifurcation diagram `sineBifurcationSet`. -/
theorem patternCurves_inter_subset_sineBifurcationSet {n m : ℕ} (hnm : n ≠ m) :
    patternCurves n ∩ patternCurves m ⊆ sineBifurcationSet := by
  rw [patternCurves_def, patternCurves_def, sineBifurcationSet_def]
  exact fiberPatternCurves_inter_subset_of_odd Real.sin_neg hnm

end CurveIntersections

section AsymptoticLimits

/-- The set-theoretic `limsup` of `fiberPatternCurves f` is contained in
`fiberInvariantLimit f` for every `f : ℝ → ℝ`. -/
theorem limsup_fiberPatternCurves_subset (f : ℝ → ℝ) :
    Filter.limsup (fiberPatternCurves f) Filter.atTop ⊆ fiberInvariantLimit f := by
  intro p hp
  rw [← limsup_fiberIterateSet_eq f, Filter.mem_limsup_iff_frequently_mem]
  rw [Filter.mem_limsup_iff_frequently_mem] at hp
  exact hp.mono fun n hn ↦ fiberPatternCurves_subset_fiberIterateSet f n hn

/-- The set-theoretic `liminf` of `fiberPatternCurves f` is contained in
`fiberInvariantLimit f` for every `f : ℝ → ℝ`. -/
theorem liminf_fiberPatternCurves_subset (f : ℝ → ℝ) :
    Filter.liminf (fiberPatternCurves f) Filter.atTop ⊆ fiberInvariantLimit f := by
  intro p hp
  rw [← liminf_fiberIterateSet_eq f, Filter.mem_liminf_iff_eventually_mem]
  rw [Filter.mem_liminf_iff_eventually_mem] at hp
  exact hp.mono fun n hn ↦ fiberPatternCurves_subset_fiberIterateSet f n hn

/-- The set-theoretic `limsup` of `patternCurves` is contained in `sineBifurcationSet`. -/
theorem limsup_patternCurves_subset_sineBifurcationSet :
    Filter.limsup patternCurves Filter.atTop ⊆ sineBifurcationSet := by
  have h : patternCurves = fiberPatternCurves Real.sin := funext patternCurves_def
  rw [h, sineBifurcationSet_def]
  exact limsup_fiberPatternCurves_subset Real.sin

/-- The set-theoretic `liminf` of `patternCurves` is contained in `sineBifurcationSet`. -/
theorem liminf_patternCurves_subset_sineBifurcationSet :
    Filter.liminf patternCurves Filter.atTop ⊆ sineBifurcationSet := by
  have h : patternCurves = fiberPatternCurves Real.sin := funext patternCurves_def
  rw [h, sineBifurcationSet_def]
  exact liminf_fiberPatternCurves_subset Real.sin

end AsymptoticLimits

section ConcreteWitnesses

private theorem psi_pi_div_two :
    psi (Real.pi / 2, Real.pi / 2) = (Real.pi / 2, Real.pi / 2) := by
  rw [psi_apply, Real.sin_pi_div_two, mul_one]

private theorem sin_three_pi_div_two : Real.sin (3 * Real.pi / 2) = -1 := by
  have hsplit : 3 * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
  rw [hsplit, Real.sin_add_pi_div_two, Real.cos_pi]

private theorem psi_three_pi_div_two :
    psi (3 * Real.pi / 2, 3 * Real.pi / 2) = (3 * Real.pi / 2, -(3 * Real.pi / 2)) := by
  rw [psi_apply, sin_three_pi_div_two]
  ext <;> ring

private theorem psi_three_pi_div_two_neg :
    psi (3 * Real.pi / 2, -(3 * Real.pi / 2)) = (3 * Real.pi / 2, 3 * Real.pi / 2) := by
  rw [psi_apply, Real.sin_neg, sin_three_pi_div_two]
  ext <;> ring

/-- `(Real.pi / 2, Real.pi / 2)` lies on the intersection `patternCurves 0 ∩ patternCurves 1`. -/
theorem pi_div_two_mem_patternCurves_inter :
    (Real.pi / 2, Real.pi / 2) ∈ patternCurves 0 ∩ patternCurves 1 := by
  refine ⟨?_, ?_⟩
  · rw [mem_patternCurves_pair_iff]
    exact Or.inl (by rw [psiYPlus_apply, Function.iterate_zero_apply])
  · rw [mem_patternCurves_pair_iff]
    refine Or.inl ?_
    rw [psiYPlus_apply, Function.iterate_one, psi_pi_div_two]

/-- `(Real.pi / 2, Real.pi / 2)` is a nonzero fixed point of `psi`, realizing minimal period `1`. -/
theorem minimalPeriod_psi_pi_div_two :
    Function.minimalPeriod psi (Real.pi / 2, Real.pi / 2) = 1 := by
  rw [Function.minimalPeriod_eq_one_iff_isFixedPt, Function.IsFixedPt, psi_pi_div_two]

/-- `(3 * Real.pi / 2, 3 * Real.pi / 2)` lies on the intersection
`patternCurves 0 ∩ patternCurves 1`. -/
theorem three_pi_div_two_mem_patternCurves_inter :
    (3 * Real.pi / 2, 3 * Real.pi / 2) ∈ patternCurves 0 ∩ patternCurves 1 := by
  refine ⟨?_, ?_⟩
  · rw [mem_patternCurves_pair_iff]
    exact Or.inl (by rw [psiYPlus_apply, Function.iterate_zero_apply])
  · rw [mem_patternCurves_pair_iff]
    refine Or.inr ?_
    rw [psiYMinus_apply, Function.iterate_one, psi_three_pi_div_two_neg]

/-- `(3 * Real.pi / 2, 3 * Real.pi / 2)` has minimal period `2` under `psi`, realizing the
doubled cross-branch period `2 * (1 - 0) = 2`. -/
theorem minimalPeriod_psi_three_pi_div_two :
    Function.minimalPeriod psi (3 * Real.pi / 2, 3 * Real.pi / 2) = 2 := by
  set q : ℝ × ℝ := (3 * Real.pi / 2, 3 * Real.pi / 2)
  have hper2 : Function.IsPeriodicPt psi 2 q := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply',
      Function.iterate_one, psi_three_pi_div_two, psi_three_pi_div_two_neg]
  have hnot1 : ¬ Function.IsFixedPt psi q := by
    rw [Function.IsFixedPt, psi_three_pi_div_two]
    intro h
    have hsnd : -(3 * Real.pi / 2) = 3 * Real.pi / 2 := congrArg Prod.snd h
    linarith [Real.pi_pos]
  have hdvd : Function.minimalPeriod psi q ∣ 2 := hper2.minimalPeriod_dvd
  have hpos : 0 < Function.minimalPeriod psi q := hper2.minimalPeriod_pos (by decide)
  have hle : Function.minimalPeriod psi q ≤ 2 := hper2.minimalPeriod_le (by decide)
  have hne1 : Function.minimalPeriod psi q ≠ 1 := by
    rwa [Ne, Function.minimalPeriod_eq_one_iff_isFixedPt]
  omega

/-- `(Real.pi / 2, Real.pi / 2)` belongs to the sine map bifurcation diagram
`sineBifurcationSet`. -/
theorem pi_div_two_mem_sineBifurcationSet :
    (Real.pi / 2, Real.pi / 2) ∈ sineBifurcationSet :=
  patternCurves_inter_subset_sineBifurcationSet (by decide : (0 : ℕ) ≠ 1)
    pi_div_two_mem_patternCurves_inter

/-- `(3 * Real.pi / 2, 3 * Real.pi / 2)` belongs to the sine map bifurcation diagram
`sineBifurcationSet`. -/
theorem three_pi_div_two_mem_sineBifurcationSet :
    (3 * Real.pi / 2, 3 * Real.pi / 2) ∈ sineBifurcationSet :=
  patternCurves_inter_subset_sineBifurcationSet (by decide : (0 : ℕ) ≠ 1)
    three_pi_div_two_mem_patternCurves_inter

/-- `(0, 1)` does not belong to `sineBifurcationSet`, showing `sineBifurcationSet ≠ Set.univ`. -/
theorem zero_one_notMem_sineBifurcationSet :
    (0, 1) ∉ sineBifurcationSet := by
  intro hmem
  rw [mem_sineBifurcationSet_iff, mem_fiberInvariantLimit_iff] at hmem
  obtain ⟨q, hq⟩ := (mem_fiberIterateSet_iff Real.sin 1 (0, 1)).1 (hmem 1)
  have hfst : q.1 = 0 := (fst_iterate_skewFiberMap Real.sin 1 q).symm.trans (congrArg Prod.fst hq)
  have hsnd : (0 : ℝ) = 1 := by
    have h2 := congrArg Prod.snd hq
    rw [Function.iterate_one, snd_skewFiberMap, hfst, zero_mul] at h2
    exact h2
  exact zero_ne_one hsnd

end ConcreteWitnesses

end Papers.arxiv_1011_6552
