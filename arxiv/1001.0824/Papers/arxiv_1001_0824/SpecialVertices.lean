module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelesh Khanna Surender Baswana,
   "Approximate Shortest Paths Avoiding a Failed Vertex: Optimal Size Data Structures for
   Unweighted Graph", arXiv:1001.0824, https://arxiv.org/abs/1001.0824. Original paper copyright
   (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_0824.PathPartition

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1 & 4.2 (Foundations): Condition C, Special Vertices, Detours, and Observation 4.4

This module formalizes the structural foundations of Section 4 (`main.tex:468-638`) of Khanna and
Baswana (`arXiv:1001.0824`) for unweighted graphs:

- **Condition C** (`condition_C_approx`, `main.tex:486-493`): when
  $\delta(\mathrm{uchild}(x), v) \le \frac{\epsilon}{2} \delta(r, v)$, routing through
  $\mathrm{uchild}(x)$ already achieves stretch $1 + \epsilon$.
- **Special vertices** (`bfsHeight`, `specialSetStrict`, `specialSet`, `nearestSpecial`,
  `specialRegion`, `main.tex:510-530`).
- **Lemma 4.1 (`\label{prop1}`, `main.tex:533-538`)**:
  - Public counterexample `counterexample_prop1_strict` showing the literal `< h` cutoff in
    `main.tex:514` fails at level $h$ (e.g., on `finPathGraph 6` with $\epsilon = 1/10$, $v = 5$).
  - Sharp repaired theorem `lemma_prop1` (including level $h$ and $r \in S$):
    $\delta(v, S(v)) \le \frac{2\epsilon}{1+\epsilon} \mathrm{level}(v)$ for all $0 < \epsilon < 1$
    and $v \notin S$.
- **Lemma 4.2 (`\label{prop2}`, `main.tex:539-543`)**:
  - Public counterexample `counterexample_prop2` showing the literal bound $|V(u)| \ge \epsilon\ell$
    fails due to floor rounding (on `finPathGraph 11`, $\epsilon = 1/2$, $u = 5$, $|V(5)| = 2$).
  - Sharp repaired theorems `lemma_prop2` ($|V(u)| \ge \max(1, \lfloor \epsilon\ell \rfloor)$),
    `lemma_prop2_half` ($|V(u)| \ge \frac{\epsilon}{2}\ell$), and `sum_level_specialSet_le`
    ($\sum_{u \in S} \mathrm{level}(u) \le \frac{2n}{\epsilon}$).
- **Definition 4.3 (`IsShortestDetour`, `DetourType`, `exists_detour_decomp`, `main.tex:577-595`)**
  and **Observation 4.4 (`typeII_avoids_deeper`, `obs_typeII_antitone`, `main.tex:623-630`)**.
-/

open scoped ENNReal BigOperators

public section

namespace Papers.arxiv_1001_0824

/-! ### Condition C on Unweighted Graphs -/

section ConditionC

variable {V : Type*}

/-- Unweighted detour inequality (`main.tex:486-487`): for a BFS tree `T` rooted at `r` and any
strict ancestor `x` of `v` with child `c = childToward hT r x v`,
$\delta(r, c, x) + \delta(c, v) \le \delta(r, v, x) + 2\delta(c, v)$. -/
theorem unweighted_detour_via_child_le {G T : SimpleGraph V} {r x v : V}
    (hBFS : IsShortestPathTree G (fun _ _ ↦ 1) r T)
    (hxv : hBFS.isTree.IsAncestor r x v) (hne : x ≠ v) :
    edistAvoid G x r (childToward hBFS.isTree r x v) +
        (T.dist (childToward hBFS.isTree r x v) v : ℕ∞) ≤
      edistAvoid G x r v + 2 * (T.dist (childToward hBFS.isTree r x v) v : ℕ∞) := by
  let c := childToward hBFS.isTree r x v
  have hxc : hBFS.isTree.IsChild r x c := isChild_childToward hBFS.isTree hxv hne
  have hcv : hBFS.isTree.IsAncestor r c v := childToward_isAncestor hBFS.isTree
  have hx_out : x ∉ hBFS.isTree.sector r c := hBFS.isTree.notMem_sector_of_isChild hxc
  have hcv_dist : wdist G (fun _ _ ↦ 1) c v = (T.dist c v : ℝ≥0∞) := by
    rw [← (hBFS.dist_eq_of_isAncestor hcv).1, walkWeight_mapLe, walkWeight_one,
      hBFS.isTree.uniquePath_length_eq_dist c v]
    simp
  have hcv_avoid : edistAvoid G x v c = (T.dist c v : ℕ∞) := by
    have h1 := hBFS.wdistAvoid_eq_of_isAncestor_not_mem_sector hcv hx_out
    rw [← toENNReal_edistAvoid_eq_wdistAvoid_one, hcv_dist] at h1
    rw [edistAvoid_comm]
    have h2 : ENat.toENNReal (edistAvoid G x c v) = ENat.toENNReal (T.dist c v : ℕ∞) := by
      simpa using h1
    exact ENat.toENNReal_inj.mp h2
  calc
    edistAvoid G x r c + (T.dist c v : ℕ∞)
        ≤ (edistAvoid G x r v + edistAvoid G x v c) + (T.dist c v : ℕ∞) :=
          add_le_add (edistAvoid_triangle G x r v c) le_rfl
    _ = edistAvoid G x r v + ((T.dist c v : ℕ∞) + (T.dist c v : ℕ∞)) := by
          rw [hcv_avoid, add_assoc]
    _ = edistAvoid G x r v + 2 * (T.dist c v : ℕ∞) := by
          rw [two_mul]

/-- **Condition C (`main.tex:488-493`)**: For any $\epsilon > 0$, if
$\delta(\mathrm{uchild}(x), v) \le \frac{\epsilon}{2} \delta(r, v)$, then routing through
$\mathrm{uchild}(x)$ yields a $(1+\epsilon)$-approximation of $\delta(r, v, x)$. -/
theorem condition_C_approx {G T : SimpleGraph V} {r x v : V}
    (hBFS : IsShortestPathTree G (fun _ _ ↦ 1) r T)
    (hxv : hBFS.isTree.IsAncestor r x v) (hne : x ≠ v)
    {ε : ℝ} (hC : (T.dist (childToward hBFS.isTree r x v) v : ℝ) ≤ (ε / 2) * (T.dist r v : ℝ))
    {d_rc d_rv : ℕ}
    (hrc : edistAvoid G x r (childToward hBFS.isTree r x v) = (d_rc : ℕ∞))
    (hrv : edistAvoid G x r v = (d_rv : ℕ∞)) :
    ((d_rc + T.dist (childToward hBFS.isTree r x v) v : ℕ) : ℝ) ≤ (1 + ε) * (d_rv : ℝ) := by
  let c := childToward hBFS.isTree r x v
  have hdet := unweighted_detour_via_child_le hBFS hxv hne
  rw [hrc, hrv] at hdet
  have hdet_nat : d_rc + T.dist c v ≤ d_rv + 2 * T.dist c v := by
    exact_mod_cast hdet
  have htr_le : T.dist r v ≤ d_rv := by
    have h1 : (T.dist r v : ℝ≥0∞) = wdist G (fun _ _ ↦ 1) r v := by
      rw [← hBFS.dist_eq v, walkWeight_mapLe, walkWeight_one,
        hBFS.isTree.uniquePath_length_eq_dist r v]
      simp
    have h2 : wdist G (fun _ _ ↦ 1) r v ≤ wdistAvoid G (fun _ _ ↦ 1) x r v :=
      wdist_le_wdistAvoid G (fun _ _ ↦ 1) x r v
    rw [← h1, ← toENNReal_edistAvoid_eq_wdistAvoid_one, hrv] at h2
    have h3 : (T.dist r v : ℝ≥0∞) ≤ (d_rv : ℝ≥0∞) := by simpa using h2
    exact_mod_cast h3
  have hdet_real : (d_rc : ℝ) + (T.dist c v : ℝ) ≤ (d_rv : ℝ) + 2 * (T.dist c v : ℝ) := by
    exact_mod_cast hdet_nat
  have htr_real : (T.dist r v : ℝ) ≤ (d_rv : ℝ) := by exact_mod_cast htr_le
  have h2C : 2 * (T.dist c v : ℝ) ≤ ε * (T.dist r v : ℝ) := by linarith
  have hε0 : 0 ≤ ε := by
    by_contra hlt
    push Not at hlt
    have hpos : (0 : ℝ) < (T.dist r v : ℝ) := by
      have hgt : 0 < T.dist r v := by
        have := hBFS.isTree.vertexLength_lt_of_isAncestor_ne hxv hne
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this
        omega
      exact_mod_cast hgt
    have : (ε / 2) * (T.dist r v : ℝ) < 0 := mul_neg_of_neg_of_pos (by linarith) hpos
    have : (0 : ℝ) ≤ (T.dist c v : ℝ) := Nat.cast_nonneg _
    linarith
  have hmul : ε * (T.dist r v : ℝ) ≤ ε * (d_rv : ℝ) := mul_le_mul_of_nonneg_left htr_real hε0
  push_cast
  linarith

end ConditionC

/-! ### Special Vertices, Lemma 4.1, and Lemma 4.2 -/

section SpecialVerticesSection

variable {V : Type*}

/-- Height $h = \max_{v \in V} \mathrm{level}(v)$ of the rooted tree $(T, r)$ (`main.tex:512`). -/
noncomputable def bfsHeight [Fintype V] {T : SimpleGraph V} (_hT : T.IsTree) (r : V) : ℕ :=
  Finset.univ.sup fun v ↦ T.dist r v

/-- Literal special vertex set $S_{\mathrm{strict}}$ using the strict cutoff
$\lfloor (1+\epsilon)^i \rfloor < h$ from `main.tex:514-518`. -/
def specialSetStrict [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) (ε : ℝ) : Set V :=
  {u : V | (∃ i : ℕ, Nat.floor ((1 + ε) ^ i) = T.dist r u ∧ T.dist r u < bfsHeight hT r) ∧
    ε * (T.dist r u : ℝ) ≤ ((hT.sector r u).ncard : ℝ)}

/-- Repaired special vertex set $S$ including level $h$ and the root $r$ (resolving the boundary
omission of level $h$ in `main.tex:514`). -/
def specialSet {T : SimpleGraph V} (hT : T.IsTree) (r : V) (ε : ℝ) : Set V :=
  {r} ∪ {u : V | (∃ i : ℕ, Nat.floor ((1 + ε) ^ i) = T.dist r u) ∧
    ε * (T.dist r u : ℝ) ≤ ((hT.sector r u).ncard : ℝ)}

/-- The root `r` always belongs to `specialSet hT r ε`. -/
theorem root_mem_specialSet {T : SimpleGraph V} (hT : T.IsTree) (r : V) (ε : ℝ) :
    r ∈ specialSet hT r ε :=
  Or.inl rfl

/-- Membership characterization in `specialSet hT r ε` for vertices `u ≠ r`. -/
theorem mem_specialSet_iff_of_ne {T : SimpleGraph V} (hT : T.IsTree) {r u : V}
    (hu : u ≠ r) {ε : ℝ} :
    u ∈ specialSet hT r ε ↔
      (∃ i : ℕ, Nat.floor ((1 + ε) ^ i) = T.dist r u) ∧
        ε * (T.dist r u : ℝ) ≤ ((hT.sector r u).ncard : ℝ) := by
  simp [specialSet, hu]

/-- Nearest ancestor $S(v)$ of `v` in `specialSet hT r ε` (`main.tex:523`). -/
noncomputable def nearestSpecial [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) (ε : ℝ)
    (v : V) : V := by
  classical
  let A : Finset V := Finset.univ.filter fun u ↦ hT.IsAncestor r u v ∧ u ∈ specialSet hT r ε
  have hne : A.Nonempty := ⟨r, Finset.mem_filter.mpr
    ⟨Finset.mem_univ r, hT.isAncestor_root r v, root_mem_specialSet hT r ε⟩⟩
  exact Classical.choose (A.exists_max_image (fun u ↦ T.dist r u) hne)

theorem nearestSpecial_isAncestor [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (ε : ℝ) (v : V) :
    hT.IsAncestor r (nearestSpecial hT r ε v) v := by
  classical
  unfold nearestSpecial
  have hmem := (Classical.choose_spec
    ((Finset.univ.filter fun u ↦ hT.IsAncestor r u v ∧ u ∈ specialSet hT r ε).exists_max_image
      (fun u ↦ T.dist r u) ⟨r, Finset.mem_filter.mpr
        ⟨Finset.mem_univ r, hT.isAncestor_root r v, root_mem_specialSet hT r ε⟩⟩)).1
  exact (Finset.mem_filter.mp hmem).2.1

theorem nearestSpecial_mem [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (ε : ℝ) (v : V) :
    nearestSpecial hT r ε v ∈ specialSet hT r ε := by
  classical
  unfold nearestSpecial
  have hmem := (Classical.choose_spec
    ((Finset.univ.filter fun u ↦ hT.IsAncestor r u v ∧ u ∈ specialSet hT r ε).exists_max_image
      (fun u ↦ T.dist r u) ⟨r, Finset.mem_filter.mpr
        ⟨Finset.mem_univ r, hT.isAncestor_root r v, root_mem_specialSet hT r ε⟩⟩)).1
  exact (Finset.mem_filter.mp hmem).2.2

theorem dist_le_dist_nearestSpecial [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (ε : ℝ) {u v : V} (hanc : hT.IsAncestor r u v) (hu : u ∈ specialSet hT r ε) :
    T.dist r u ≤ T.dist r (nearestSpecial hT r ε v) := by
  classical
  unfold nearestSpecial
  have hmax := (Classical.choose_spec
    ((Finset.univ.filter fun w ↦ hT.IsAncestor r w v ∧ w ∈ specialSet hT r ε).exists_max_image
      (fun w ↦ T.dist r w) ⟨r, Finset.mem_filter.mpr
        ⟨Finset.mem_univ r, hT.isAncestor_root r v, root_mem_specialSet hT r ε⟩⟩)).2
  exact hmax u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hanc, hu⟩)

theorem nearestSpecial_eq_self [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (ε : ℝ) {u : V} (hu : u ∈ specialSet hT r ε) :
    nearestSpecial hT r ε u = u := by
  have h1 := nearestSpecial_isAncestor hT r ε u
  have h2 := dist_le_dist_nearestSpecial hT r ε (hT.isAncestor_refl r u) hu
  have h3 := hT.vertexLength_le_of_isAncestor h1
  rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at h3
  exact hT.isAncestor_antisymm h1
    (isAncestor_of_isAncestor_of_dist_le hT (hT.isAncestor_refl r u) h1 (by omega))

/-- Special region $V(u) = \{v \in V \mid S(v) = u\}$ (`main.tex:525`). -/
noncomputable def specialRegion [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (ε : ℝ) (u : V) : Set V :=
  {v : V | nearestSpecial hT r ε v = u}

theorem mem_specialRegion_iff [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (ε : ℝ) {u v : V} :
    v ∈ specialRegion hT r ε u ↔ nearestSpecial hT r ε v = u :=
  Iff.rfl

theorem pairwise_disjoint_specialRegion [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (ε : ℝ) :
    Pairwise fun u w : V ↦ Disjoint (specialRegion hT r ε u) (specialRegion hT r ε w) := by
  intro u w huw
  rw [Set.disjoint_left]
  intro v hvu hvw
  exact huw (hvu.symm.trans hvw)

/-- Nearest ancestor in `specialSetStrict` (falling back to `r` if none exists). -/
noncomputable def nearestSpecialStrict [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (ε : ℝ) (v : V) : V := by
  classical
  let A : Finset V := Finset.univ.filter fun u ↦ hT.IsAncestor r u v ∧ u ∈ specialSetStrict hT r ε
  exact if hne : A.Nonempty then
    Classical.choose (A.exists_max_image (fun u ↦ T.dist r u) hne)
  else r

/-- Auxiliary lemma: for `ε > 0`, the sequence `(1 + ε)^n` grows unboundedly above any `B : ℕ`. -/
private theorem exists_lt_pow_one_add {ε : ℝ} (hε : 0 < ε) (B : ℕ) :
    ∃ n : ℕ, (B : ℝ) + 1 ≤ (1 + ε) ^ n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((B : ℝ) / ε)
  refine ⟨n, ?_⟩
  have hbern : ∀ k : ℕ, 1 + (k : ℝ) * ε ≤ (1 + ε) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      push_cast
      have h1 : (1 + (k : ℝ) * ε) * (1 + ε) ≤ (1 + ε) ^ k * (1 + ε) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have h2 : 0 ≤ (k : ℝ) * (ε * ε) := mul_nonneg (Nat.cast_nonneg k) (mul_nonneg hε.le hε.le)
      linarith
  have hmul : (B : ℝ) < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
  linarith [hbern n]

/-- Largest exponent `i` such that `⌊(1 + ε)^i⌋ ≤ B`, for any `1 ≤ B` and `ε > 0`. -/
private theorem exists_max_floor_pow_le {ε : ℝ} (hε : 0 < ε) {B : ℕ} (hB : 1 ≤ B) :
    ∃ i : ℕ, Nat.floor ((1 + ε) ^ i) ≤ B ∧ B + 1 ≤ Nat.floor ((1 + ε) ^ (i + 1)) := by
  obtain ⟨N, hN⟩ := exists_lt_pow_one_add hε B
  have hfin : (Finset.range (N + 1)).filter (fun i ↦ Nat.floor ((1 + ε) ^ i) ≤ B) |>.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos N), ?_⟩⟩
    simpa using hB
  obtain ⟨i, hi_mem, hi_max⟩ :=
    ((Finset.range (N + 1)).filter (fun i ↦ Nat.floor ((1 + ε) ^ i) ≤ B)).exists_max_image id hfin
  have hi_le : Nat.floor ((1 + ε) ^ i) ≤ B := (Finset.mem_filter.mp hi_mem).2
  have hi_lt : i < N := by
    by_contra hge
    push Not at hge
    have hpow : (1 + ε) ^ N ≤ (1 + ε) ^ i :=
      pow_le_pow_right₀ (by linarith) hge
    have hfl : B + 1 ≤ Nat.floor ((1 + ε) ^ i) := by
      exact Nat.le_floor (by push_cast; linarith)
    omega
  have hnext : ¬ Nat.floor ((1 + ε) ^ (i + 1)) ≤ B := by
    intro hle
    have hmem' : i + 1 ∈ (Finset.range (N + 1)).filter (fun j ↦ Nat.floor ((1 + ε) ^ j) ≤ B) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
    have := hi_max (i + 1) hmem'
    dsimp only [id] at this
    omega
  exact ⟨i, hi_le, by omega⟩

/-- Every positive integer `k ≤ 1 / ε` is hit exactly by `⌊(1 + ε)^i⌋` for some `i : ℕ`. -/
private theorem exists_floor_pow_eq_of_le_inv {ε : ℝ} (hε : 0 < ε) :
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ 1 / ε → ∃ i : ℕ, Nat.floor ((1 + ε) ^ i) = k := by
  intro k
  induction k with
  | zero => intro h _; omega
  | succ k ih =>
    intro _ hk
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨0, by norm_num⟩
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hk_inv : (k : ℝ) ≤ 1 / ε := by
        have : (k : ℝ) ≤ (k + 1 : ℝ) := by linarith
        exact this.trans (by exact_mod_cast hk)
      obtain ⟨i0, hi0⟩ := ih hk1 hk_inv
      obtain ⟨i, hi_le, hi_next⟩ := exists_max_floor_pow_le hε hk1
      have hi_eq : Nat.floor ((1 + ε) ^ i) = k := by
        refine le_antisymm hi_le ?_
        by_contra hlt
        push Not at hlt
        have hi_lt_i0 : i < i0 := by
          by_contra hge
          push Not at hge
          have hpow : (1 + ε) ^ i0 ≤ (1 + ε) ^ i := pow_le_pow_right₀ (by linarith) hge
          have hfl : Nat.floor ((1 + ε) ^ i0) ≤ Nat.floor ((1 + ε) ^ i) := Nat.floor_mono hpow
          omega
        have hle_next : Nat.floor ((1 + ε) ^ (i + 1)) ≤ k := by
          rw [← hi0]
          exact Nat.floor_mono (pow_le_pow_right₀ (by linarith) hi_lt_i0)
        omega
      have hpow_lt : (1 + ε) ^ i < (k : ℝ) + 1 := by
        have hlt := Nat.lt_floor_add_one ((1 + ε) ^ i)
        rw [hi_eq] at hlt
        exact_mod_cast hlt
      have hnext_lt : (1 + ε) ^ (i + 1) < (k + 1 : ℕ) + 1 := by
        have h1 : (1 + ε) ^ (i + 1) = (1 + ε) * (1 + ε) ^ i := by ring
        have h2 : ε * ((k : ℝ) + 1) ≤ 1 := by
          have hk' : (k : ℝ) + 1 ≤ 1 / ε := by exact_mod_cast hk
          have := (le_div_iff₀ hε).mp hk'
          linarith
        have h3 : (1 + ε) * (1 + ε) ^ i < (1 + ε) * ((k : ℝ) + 1) :=
          mul_lt_mul_of_pos_left hpow_lt (by linarith)
        push_cast
        linarith
      have hnext_le : Nat.floor ((1 + ε) ^ (i + 1)) ≤ k + 1 := by
        have hlt : Nat.floor ((1 + ε) ^ (i + 1)) < k + 2 :=
          (Nat.floor_lt (by positivity)).mpr (by exact_mod_cast hnext_lt)
        omega
      exact ⟨i + 1, le_antisymm hnext_le hi_next⟩

/-- Lower bound on `|T_r(u)|` when `u` is an ancestor of `v`: the tree path from `u` to `v`
contains `T.dist r v - T.dist r u + 1` vertices all inside `hT.sector r u`. -/
private theorem dist_sub_add_one_le_ncard_sector [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {r u v : V} (huv : hT.IsAncestor r u v) :
    T.dist r v - T.dist r u + 1 ≤ (hT.sector r u).ncard := by
  classical
  have hfin : (hT.sector r u).Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hsub : ((hT.uniquePath u v).support.toFinset) ⊆ hfin.toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw
    rw [Set.Finite.mem_toFinset]
    exact mem_sector_of_mem_uniquePath hT huv hw
  have hcard_supp : (hT.uniquePath u v).support.toFinset.card = (hT.uniquePath u v).length + 1 := by
    rw [List.toFinset_card_of_nodup (hT.uniquePath_isPath u v).support_nodup,
      SimpleGraph.Walk.length_support]
  have hlen : (hT.uniquePath u v).length = T.dist r v - T.dist r u := by
    have happ := hT.uniquePath_append_of_mem_support huv
    have hlen_app := congrArg SimpleGraph.Walk.length happ
    rw [SimpleGraph.Walk.length_append, hT.uniquePath_length_eq_dist r u,
      hT.uniquePath_length_eq_dist r v] at hlen_app
    omega
  calc
    T.dist r v - T.dist r u + 1 = (hT.uniquePath u v).support.toFinset.card := by
      rw [hcard_supp, hlen]
    _ ≤ hfin.toFinset.card := Finset.card_le_card hsub

/-- **Repaired Lemma 4.1 (`\label{prop1}`, `main.tex:533-538`)**: For any finite rooted tree
$(T, r)$, any $0 < \epsilon < 1$, and any non-special vertex $v \notin S$ (with level $h$ and
root $r$ included in $S$),
$\delta_{T_r}(S(v), v) \le \frac{2\epsilon}{1 + \epsilon} \mathrm{level}(v)$. -/
theorem lemma_prop1 [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {v : V} (hv : v ∉ specialSet hT r ε) :
    (T.dist (nearestSpecial hT r ε v) v : ℝ) ≤ (2 * ε / (1 + ε)) * (T.dist r v : ℝ) := by
  have hvr : v ≠ r := fun h ↦ hv (h ▸ root_mem_specialSet hT r ε)
  set d := T.dist r v
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : T.dist r v = 0 := by omega
    exact hvr (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd0 |>.resolve_right
      (not_not.mpr (hT.connected r v))).symm
  -- Step 1: `v ∉ S` implies `1 < ε * d` (since every `k ≤ 1 / ε` is hit and `|T_r(v)| ≥ 1`).
  have hεd : 1 < ε * (d : ℝ) := by
    by_contra hle
    push Not at hle
    have hd_inv : (d : ℝ) ≤ 1 / ε := (le_div_iff₀ hε0).mpr (by linarith)
    obtain ⟨i, hi⟩ := exists_floor_pow_eq_of_le_inv hε0 d hd_pos hd_inv
    have hsec1 : 1 ≤ (hT.sector r v).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hT.self_mem_sector r v⟩
    have hv_in : v ∈ specialSet hT r ε := (mem_specialSet_iff_of_ne hT hvr).mpr
      ⟨⟨i, hi⟩, hle.trans (by exact_mod_cast hsec1)⟩
    exact hv hv_in
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    rw [hd1] at hεd
    simp at hεd
    linarith
  -- Step 2: Take `B = ⌊(d + 1) / (1 + ε)⌋` and the largest power-floor `ℓ ≤ B`.
  set B := Nat.floor (((d : ℝ) + 1) / (1 + ε))
  have hB1 : 1 ≤ B := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one, le_div_iff₀ (by linarith : (0 : ℝ) < 1 + ε)]
    have hd2r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    linarith
  have hB_le_div : (B : ℝ) ≤ ((d : ℝ) + 1) / (1 + ε) :=
    Nat.floor_le (by positivity)
  have hdiv_lt_B1 : ((d : ℝ) + 1) / (1 + ε) < (B : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hB_lt_d : B < d := by
    have h1 : ((d : ℝ) + 1) / (1 + ε) < (d : ℝ) := by
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + ε)]
      linarith
    have h2 : (B : ℝ) < (d : ℝ) := lt_of_le_of_lt hB_le_div h1
    exact_mod_cast h2
  obtain ⟨i, hi_le, hi_next⟩ := exists_max_floor_pow_le hε0 hB1
  set ℓ := Nat.floor ((1 + ε) ^ i)
  have hℓ_pos : 1 ≤ ℓ := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one]
    exact one_le_pow₀ (by linarith)
  have hℓ_lt_d : ℓ < d := lt_of_le_of_lt hi_le hB_lt_d
  -- Step 3: The ancestor `u` of `v` at level `ℓ` lies in `specialSet hT r ε`.
  let u := ancestorAtDepth hT r v ℓ
  have huv : hT.IsAncestor r u v := ancestorAtDepth_isAncestor hT r v ℓ
  have hdu : T.dist r u = ℓ := dist_ancestorAtDepth hT (le_of_lt hℓ_lt_d)
  have hur : u ≠ r := by
    intro heq
    rw [heq, SimpleGraph.dist_self] at hdu
    omega
  have hu_sec : d - ℓ + 1 ≤ (hT.sector r u).ncard := by
    have := dist_sub_add_one_le_ncard_sector hT huv
    rwa [hdu] at this
  have hu_mem : u ∈ specialSet hT r ε := by
    rw [mem_specialSet_iff_of_ne hT hur]
    refine ⟨⟨i, hdu.symm⟩, ?_⟩
    rw [hdu]
    have hℓB : (ℓ : ℝ) ≤ (B : ℝ) := by exact_mod_cast hi_le
    have h1 : (1 + ε) * (ℓ : ℝ) ≤ (d : ℝ) + 1 := by
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < 1 + ε)).mp (hℓB.trans hB_le_div)
      linarith
    have h2 : ε * (ℓ : ℝ) ≤ ((d - ℓ + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub (le_of_lt hℓ_lt_d), Nat.cast_one]
      linarith
    exact h2.trans (by exact_mod_cast hu_sec)
  -- Step 4: Bound `T.dist (S(v)) v ≤ d - ℓ`.
  have hSv_le : T.dist (nearestSpecial hT r ε v) v ≤ d - ℓ := by
    have hanc := nearestSpecial_isAncestor hT r ε v
    have hmax := dist_le_dist_nearestSpecial hT r ε huv hu_mem
    have happ := hT.uniquePath_append_of_mem_support hanc
    have hlen := congrArg SimpleGraph.Walk.length happ
    rw [SimpleGraph.Walk.length_append, hT.uniquePath_length_eq_dist r _,
      hT.uniquePath_length_eq_dist _ v, hT.uniquePath_length_eq_dist r v] at hlen
    omega
  suffices ((d - ℓ : ℕ) : ℝ) ≤ (2 * ε / (1 + ε)) * (d : ℝ) from
    (Nat.cast_le.mpr hSv_le).trans this
  rw [Nat.cast_sub (le_of_lt hℓ_lt_d)]
  have h1pε_pos : (0 : ℝ) < 1 + ε := by linarith
  -- Step 5: Split on `ℓ = B` vs `ℓ < B`.
  by_cases hℓB : ℓ = B
  · rw [hℓB, div_mul_eq_mul_div, le_div_iff₀ h1pε_pos]
    have h1 : (d : ℝ) + 1 < ((B : ℝ) + 1) * (1 + ε) := (div_lt_iff₀ h1pε_pos).mp hdiv_lt_B1
    have hd2r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    nlinarith
  · have hℓ_lt_B : ℓ < B := lt_of_le_of_ne hi_le hℓB
    have hpow_lt_B : (1 + ε) ^ i < (B : ℝ) := by
      have h1 : (1 + ε) ^ i < (ℓ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (ℓ : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast hℓ_lt_B
      linarith
    have hB1_le_pow : (B : ℝ) + 1 ≤ (1 + ε) ^ (i + 1) := by
      have h1 := Nat.floor_le (by positivity : (0 : ℝ) ≤ (1 + ε) ^ (i + 1))
      have h2 : ((B + 1 : ℕ) : ℝ) ≤ (Nat.floor ((1 + ε) ^ (i + 1)) : ℝ) := by
        exact_mod_cast hi_next
      push_cast at h2
      linarith
    have hεB : 1 < ε * (B : ℝ) := by
      have hpow_succ : (1 + ε) ^ (i + 1) = (1 + ε) * (1 + ε) ^ i := by ring
      have h3 : (1 + ε) * (1 + ε) ^ i < (1 + ε) * (B : ℝ) :=
        mul_lt_mul_of_pos_left hpow_lt_B h1pε_pos
      linarith
    have hℓ1_gt : ((B : ℝ) + 1) / (1 + ε) < (ℓ : ℝ) + 1 := by
      have hpow_succ : (1 + ε) ^ (i + 1) = (1 + ε) * (1 + ε) ^ i := by ring
      have h1 : (1 + ε) ^ i < (ℓ : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ h1pε_pos]
      nlinarith
    by_cases hgap : B + 2 ≤ d
    · rw [div_mul_eq_mul_div, le_div_iff₀ h1pε_pos]
      have h1 : (d : ℝ) + 1 < ((B : ℝ) + 1) * (1 + ε) := (div_lt_iff₀ h1pε_pos).mp hdiv_lt_B1
      have h2 : (B : ℝ) + 1 < ((ℓ : ℝ) + 1) * (1 + ε) := (div_lt_iff₀ h1pε_pos).mp hℓ1_gt
      have hgapr : (B : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast hgap
      nlinarith
    · have hBd : B + 1 = d := by omega
      have hBdr : (B : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hBd
      have hεd_le : ε * (d : ℝ) ≤ 2 + ε := by
        have h1 : (B : ℝ) * (1 + ε) ≤ (d : ℝ) + 1 := (le_div_iff₀ h1pε_pos).mp hB_le_div
        nlinarith
      have hB_sub_lt : (B : ℝ) - (ℓ : ℝ) < 2 := by
        have h1 : (B : ℝ) + 1 < ((ℓ : ℝ) + 1) * (1 + ε) := (div_lt_iff₀ h1pε_pos).mp hℓ1_gt
        nlinarith
      have hB_sub_nat : B - ℓ < 2 := by
        have : ((B - ℓ : ℕ) : ℝ) < (2 : ℕ) := by
          rw [Nat.cast_sub (le_of_lt hℓ_lt_B)]
          simpa using hB_sub_lt
        exact_mod_cast this
      have hd_sub_eq : (d : ℝ) - (ℓ : ℝ) = 2 := by
        have : d - ℓ = 2 := by omega
        rw [← Nat.cast_sub (le_of_lt hℓ_lt_d), this]
        norm_num
      rw [hd_sub_eq, div_mul_eq_mul_div, le_div_iff₀ h1pε_pos]
      nlinarith

/-- **Repaired Lemma 4.2 (`\label{prop2}`, `main.tex:539-543`)**: For every special vertex
$u \in S \setminus \{r\}$ at level $\ell = \mathrm{level}(u)$ and every $\epsilon > 0$,
$|V(u)| \ge \max(1, \lfloor \epsilon \ell \rfloor)$. -/
theorem lemma_prop2 [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    {ε : ℝ} (hε0 : 0 < ε) {u : V} (hu : u ∈ specialSet hT r ε) (hur : u ≠ r) :
    max 1 (Nat.floor (ε * (T.dist r u : ℝ))) ≤ (specialRegion hT r ε u).ncard := by
  classical
  have hu_in_V : u ∈ specialRegion hT r ε u := nearestSpecial_eq_self hT r ε hu
  have hcard1 : 1 ≤ (specialRegion hT r ε u).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hu_in_V⟩
  refine max_le hcard1 ?_
  set ℓ := T.dist r u
  obtain ⟨⟨i0, hi0⟩, hsec_ge⟩ := (mem_specialSet_iff_of_ne hT hur).mp hu
  change Nat.floor ((1 + ε) ^ i0) = ℓ at hi0
  have hℓ_pos : 1 ≤ ℓ := by
    by_contra h0
    have hd0 : T.dist r u = 0 := by omega
    exact hur (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd0 |>.resolve_right
      (not_not.mpr (hT.connected r u))).symm
  let D : Finset V := Finset.univ.filter fun w ↦
    hT.IsAncestor r u w ∧ w ≠ u ∧ w ∈ specialSet hT r ε
  by_cases hD : D.Nonempty
  · -- Case 1: There exists a minimum-depth strict descendant `w ∈ S` of `u`.
    obtain ⟨w, hwD, hw_min⟩ := D.exists_min_image (fun w ↦ T.dist r w) hD
    obtain ⟨huw, hwu_ne, hwS⟩ := (Finset.mem_filter.mp hwD).2
    have hwr : w ≠ r := ne_root_of_mem_sector hT hur huw
    obtain ⟨⟨j, hj⟩, _⟩ := (mem_specialSet_iff_of_ne hT hwr).mp hwS
    set ℓ' := T.dist r w
    change Nat.floor ((1 + ε) ^ j) = ℓ' at hj
    have hℓ_lt : ℓ < ℓ' := by
      have := hT.vertexLength_lt_of_isAncestor_ne huw hwu_ne.symm
      rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this
      exact this
    -- Take the largest `i` with `⌊(1 + ε)^i⌋ ≤ ℓ` (hence `⌊(1 + ε)^i⌋ = ℓ`).
    obtain ⟨i, hi_le, hi_next⟩ := exists_max_floor_pow_le hε0 hℓ_pos
    have h1pε : (1 : ℝ) ≤ 1 + ε := by linarith
    have hi_eq : Nat.floor ((1 + ε) ^ i) = ℓ := by
      refine le_antisymm hi_le ?_
      by_contra hlt
      push Not at hlt
      have hi_lt : i < i0 := by
        by_contra hge
        push Not at hge
        have hfl := Nat.floor_mono (pow_le_pow_right₀ h1pε hge)
        omega
      have hle' : Nat.floor ((1 + ε) ^ (i + 1)) ≤ ℓ := by
        rw [← hi0]
        exact Nat.floor_mono (pow_le_pow_right₀ h1pε hi_lt)
      omega
    have hi_lt_j : i < j := by
      by_contra hge
      push Not at hge
      have hfl := Nat.floor_mono (pow_le_pow_right₀ h1pε hge)
      omega
    have hnext_le_ℓ' : Nat.floor ((1 + ε) ^ (i + 1)) ≤ ℓ' := by
      rw [← hj]
      exact Nat.floor_mono (pow_le_pow_right₀ h1pε hi_lt_j)
    have hfl_ge : ℓ + Nat.floor (ε * (ℓ : ℝ)) ≤ ℓ' := by
      have hpow_ge : (ℓ : ℝ) ≤ (1 + ε) ^ i := by
        have := Nat.floor_le (by positivity : (0 : ℝ) ≤ (1 + ε) ^ i)
        rw [hi_eq] at this
        exact this
      have hsucc_ge : (ℓ : ℝ) + ε * (ℓ : ℝ) ≤ (1 + ε) ^ (i + 1) := by
        have h1 : (1 + ε) ^ (i + 1) = (1 + ε) * (1 + ε) ^ i := by ring
        nlinarith
      have h2 : ℓ + Nat.floor (ε * (ℓ : ℝ)) ≤ Nat.floor ((1 + ε) ^ (i + 1)) := by
        refine Nat.le_floor ?_
        have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ ε * (ℓ : ℝ))
        push_cast
        linarith
      exact h2.trans hnext_le_ℓ'
    -- Every ancestor of `w` at depth `k ∈ [ℓ, ℓ')` belongs to `specialRegion hT r ε u`.
    have hfinV : (specialRegion hT r ε u).Finite := Set.toFinite _
    rw [Set.ncard_eq_toFinset_card _ hfinV]
    let f : ℕ → V := fun k ↦ ancestorAtDepth hT r w k
    have hcard_Ico : (Finset.Ico ℓ ℓ').card ≤ hfinV.toFinset.card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_Ico] at hk
        rw [Finset.mem_coe, Set.Finite.mem_toFinset, mem_specialRegion_iff]
        have hkw : hT.IsAncestor r (f k) w := ancestorAtDepth_isAncestor hT r w k
        have hdk : T.dist r (f k) = k := dist_ancestorAtDepth hT (le_of_lt hk.2)
        have huk : hT.IsAncestor r u (f k) :=
          isAncestor_of_isAncestor_of_dist_le hT huw hkw (by omega)
        have hge := dist_le_dist_nearestSpecial hT r ε huk hu
        have hS_anc := nearestSpecial_isAncestor hT r ε (f k)
        have hS_mem := nearestSpecial_mem hT r ε (f k)
        have hS_dist_le : T.dist r (nearestSpecial hT r ε (f k)) ≤ k := by
          have := hT.vertexLength_le_of_isAncestor hS_anc
          rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def, hdk] at this
          exact this
        have hS_eq_u : nearestSpecial hT r ε (f k) = u := by
          by_contra hne
          have hu_S : hT.IsAncestor r u (nearestSpecial hT r ε (f k)) :=
            isAncestor_of_isAncestor_of_dist_le hT huk hS_anc hge
          have hS_in_D : nearestSpecial hT r ε (f k) ∈ D :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_S, hne, hS_mem⟩
          have hmin := hw_min _ hS_in_D
          omega
        exact hS_eq_u
      · intro k₁ hk₁ k₂ hk₂ hfeq
        rw [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂
        have hd1 : T.dist r (f k₁) = k₁ := dist_ancestorAtDepth hT (le_of_lt hk₁.2)
        have hd2 : T.dist r (f k₂) = k₂ := dist_ancestorAtDepth hT (le_of_lt hk₂.2)
        rw [← hd1, ← hd2, hfeq]
    rw [Nat.card_Ico] at hcard_Ico
    omega
  · -- Case 2: No strict descendant of `u` is in `S`, so `T_r(u) ⊆ V(u)`.
    have hsub : hT.sector r u ⊆ specialRegion hT r ε u := by
      intro w hw
      rw [mem_specialRegion_iff]
      have hge := dist_le_dist_nearestSpecial hT r ε hw hu
      have hS_anc := nearestSpecial_isAncestor hT r ε w
      have hS_mem := nearestSpecial_mem hT r ε w
      by_contra hne
      have hu_S : hT.IsAncestor r u (nearestSpecial hT r ε w) :=
        isAncestor_of_isAncestor_of_dist_le hT hw hS_anc hge
      exact hD ⟨nearestSpecial hT r ε w,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_S, hne, hS_mem⟩⟩
    have hcard_le : (hT.sector r u).ncard ≤ (specialRegion hT r ε u).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    have hfl_le : Nat.floor (ε * (ℓ : ℝ)) ≤ (hT.sector r u).ncard :=
      Nat.floor_le_of_le (by exact_mod_cast hsec_ge)
    exact hfl_le.trans hcard_le

/-- Half-constant form of repaired Lemma 4.2: for every $u \in S$ and $\epsilon > 0$,
$\frac{\epsilon}{2} \mathrm{level}(u) \le |V(u)|$. -/
theorem lemma_prop2_half [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    {ε : ℝ} (hε0 : 0 < ε) {u : V} (hu : u ∈ specialSet hT r ε) :
    (ε / 2) * (T.dist r u : ℝ) ≤ ((specialRegion hT r ε u).ncard : ℝ) := by
  by_cases hur : u = r
  · subst hur
    simp [SimpleGraph.dist_self]
  · have hbound := lemma_prop2 hT r hε0 hu hur
    have h1 : (1 : ℝ) ≤ ((specialRegion hT r ε u).ncard : ℝ) := by
      exact_mod_cast (le_max_left 1 _).trans hbound
    have hfl : (Nat.floor (ε * (T.dist r u : ℝ)) : ℝ) ≤ ((specialRegion hT r ε u).ncard : ℝ) := by
      exact_mod_cast (le_max_right 1 _).trans hbound
    have hlt := Nat.lt_floor_add_one (ε * (T.dist r u : ℝ))
    by_cases h2 : ε * (T.dist r u : ℝ) < 2
    · linarith
    · linarith

/-- Key consequence of Lemma 4.2 (`main.tex:544-548`): summing $\mathrm{level}(u)$ over all
special vertices $u \in S$ is bounded by $\frac{2n}{\epsilon}$. -/
theorem sum_level_specialSet_le [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    {ε : ℝ} (hε0 : 0 < ε) :
    ∑ u ∈ (Set.toFinite (specialSet hT r ε)).toFinset, (T.dist r u : ℝ) ≤
      (2 / ε) * (Fintype.card V : ℝ) := by
  classical
  let Sfin := (Set.toFinite (specialSet hT r ε)).toFinset
  have hfinR : ∀ u : V, (specialRegion hT r ε u).Finite := fun _ ↦ Set.toFinite _
  have hsum_V : ∑ u ∈ Sfin, (specialRegion hT r ε u).ncard ≤ Fintype.card V := by
    calc
      ∑ u ∈ Sfin, (specialRegion hT r ε u).ncard
          = ∑ u ∈ Sfin, (hfinR u).toFinset.card :=
            Finset.sum_congr rfl fun u _ ↦ Set.ncard_eq_toFinset_card _ (hfinR u)
      _ = (Sfin.biUnion fun u ↦ (hfinR u).toFinset).card := by
            rw [Finset.card_biUnion]
            intro u _ w _ huw
            change Disjoint (hfinR u).toFinset (hfinR w).toFinset
            rw [Finset.disjoint_left]
            intro v hvu hvw
            exact Set.disjoint_left.mp (pairwise_disjoint_specialRegion hT r ε huw)
              ((hfinR u).mem_toFinset.mp hvu) ((hfinR w).mem_toFinset.mp hvw)
      _ ≤ Fintype.card V := Finset.card_le_univ _
  have hsum_half : (ε / 2) * ∑ u ∈ Sfin, (T.dist r u : ℝ) ≤ (Fintype.card V : ℝ) := by
    rw [Finset.mul_sum]
    calc
      ∑ u ∈ Sfin, (ε / 2) * (T.dist r u : ℝ)
          ≤ ∑ u ∈ Sfin, ((specialRegion hT r ε u).ncard : ℝ) := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            exact lemma_prop2_half hT r hε0 ((Set.toFinite _).mem_toFinset.mp hu)
      _ = ((∑ u ∈ Sfin, (specialRegion hT r ε u).ncard : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (Fintype.card V : ℝ) := by exact_mod_cast hsum_V
  have hdiv : ∑ u ∈ Sfin, (T.dist r u : ℝ) ≤ (Fintype.card V : ℝ) / (ε / 2) :=
    (le_div_iff₀' (by linarith : (0 : ℝ) < ε / 2)).mpr hsum_half
  have heq : (Fintype.card V : ℝ) / (ε / 2) = (2 / ε) * (Fintype.card V : ℝ) := by
    field_simp
  linarith

end SpecialVerticesSection

/-! ### Public Case-1 Counterexamples to Literal Lemmas 4.1 & 4.2 (`main.tex:514, 533-543`) -/

section Counterexamples

/-- Standard path graph `P_n` on `Fin n` with edges between `i` and `i + 1`. -/
def finPathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by omega⟩

private theorem finPathGraph_adj_succ {n : ℕ} (a : Fin n) (hlt : a.1 + 1 < n) :
    (finPathGraph n).Adj a ⟨a.1 + 1, hlt⟩ :=
  Or.inl rfl

private def finPathWalkAux (n : ℕ) :
    ∀ (d : ℕ) (a b : Fin n), a.1 + d = b.1 → (finPathGraph n).Walk a b
  | 0, a, b, h =>
    have heq : a = b := Fin.ext (by omega)
    heq ▸ SimpleGraph.Walk.nil
  | d + 1, a, b, h =>
    have hlt : a.1 + 1 < n := by omega
    SimpleGraph.Walk.cons (finPathGraph_adj_succ a hlt)
      (finPathWalkAux n d ⟨a.1 + 1, hlt⟩ b (by dsimp only; omega))

private theorem finPathWalkAux_length (n : ℕ) :
    ∀ (d : ℕ) (a b : Fin n) (h : a.1 + d = b.1), (finPathWalkAux n d a b h).length = d
  | 0, a, b, h => by
    have heq : a = b := Fin.ext (by omega)
    subst heq; rfl
  | d + 1, a, b, h => by
    dsimp only [finPathWalkAux]
    rw [SimpleGraph.Walk.length_cons, finPathWalkAux_length n d]

private theorem finPathWalkAux_mem_support (n : ℕ) :
    ∀ (d : ℕ) (a b : Fin n) (h : a.1 + d = b.1) (w : Fin n),
      w ∈ (finPathWalkAux n d a b h).support ↔ a.1 ≤ w.1 ∧ w.1 ≤ b.1
  | 0, a, b, h, w => by
    have heq : a = b := Fin.ext (by omega)
    subst heq
    simp only [finPathWalkAux, SimpleGraph.Walk.support_nil, List.mem_singleton]
    exact ⟨fun hw ↦ by subst hw; exact ⟨le_rfl, le_rfl⟩, fun ⟨h1, h2⟩ ↦ Fin.ext (by omega)⟩
  | d + 1, a, b, h, w => by
    dsimp only [finPathWalkAux]
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, finPathWalkAux_mem_support n d]
    dsimp only
    constructor
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, by omega⟩
      · exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hwa : w.1 = a.1
      · exact Or.inl (Fin.ext hwa)
      · exact Or.inr ⟨by omega, h2⟩

private theorem finPathWalkAux_isPath (n : ℕ) :
    ∀ (d : ℕ) (a b : Fin n) (h : a.1 + d = b.1), (finPathWalkAux n d a b h).IsPath
  | 0, a, b, h => by
    have heq : a = b := Fin.ext (by omega)
    subst heq
    exact SimpleGraph.Walk.IsPath.nil
  | d + 1, a, b, h => by
    dsimp only [finPathWalkAux]
    refine SimpleGraph.Walk.IsPath.cons (finPathWalkAux_isPath n d _ b _) ?_
    rw [finPathWalkAux_mem_support]
    dsimp only
    omega

private def finPathWalk (n : ℕ) (a b : Fin n) (hab : a.1 ≤ b.1) : (finPathGraph n).Walk a b :=
  finPathWalkAux n (b.1 - a.1) a b (by omega)

private theorem finPathWalk_length (n : ℕ) (a b : Fin n) (hab : a.1 ≤ b.1) :
    (finPathWalk n a b hab).length = b.1 - a.1 :=
  finPathWalkAux_length n (b.1 - a.1) a b (by omega)

private theorem finPathGraph_dist_ge {n : ℕ} {a b : Fin n} (p : (finPathGraph n).Walk a b) :
    b.1 - a.1 ≤ p.length ∧ a.1 - b.1 ≤ p.length := by
  induction p with
  | nil => simp
  | @cons x y z hxy q ih =>
    simp only [SimpleGraph.Walk.length_cons]
    rcases hxy with h1 | h2 <;> omega

/-- The path graph `finPathGraph n` is a tree whenever `0 < n`. -/
theorem finPathGraph_isTree {n : ℕ} (hn : 0 < n) : (finPathGraph n).IsTree := by
  have hconn : (finPathGraph n).Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    rcases le_total a.1 b.1 with h | h
    · exact ⟨finPathWalk n a b h⟩
    · exact ⟨(finPathWalk n b a h).reverse⟩
  have hacyc : (finPathGraph n).IsAcyclic := by
    intro u c hc
    have hne : c.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨m, hm_mem, hm_max⟩ := c.support.toFinset.exists_max_image (fun x : Fin n ↦ x.1) hne
    have hm_supp : m ∈ c.support := List.mem_toFinset.mp hm_mem
    let c' := c.rotate m hm_supp
    have hc' : c'.IsCycle := hc.rotate hm_supp
    have hlen3 : 3 ≤ c'.length := hc'.three_le_length
    have hadj1 : (finPathGraph n).Adj m (c'.getVert 1) := by
      simpa using c'.adj_getVert_succ (i := 0) (by omega)
    have hadj2 : (finPathGraph n).Adj (c'.getVert (c'.length - 1)) m := by
      have h := c'.adj_getVert_succ (i := c'.length - 1) (by omega)
      have heq : c'.length - 1 + 1 = c'.length := by omega
      rw [heq, SimpleGraph.Walk.getVert_length] at h
      exact h
    have hle1 : (c'.getVert 1).1 ≤ m.1 := by
      apply hm_max
      rw [List.mem_toFinset]
      exact (SimpleGraph.Walk.mem_support_rotate_iff c m hm_supp).mp (c'.getVert_mem_support 1)
    have hle2 : (c'.getVert (c'.length - 1)).1 ≤ m.1 := by
      apply hm_max
      rw [List.mem_toFinset]
      exact (SimpleGraph.Walk.mem_support_rotate_iff c m hm_supp).mp
        (c'.getVert_mem_support (c'.length - 1))
    have hv1 : (c'.getVert 1).1 + 1 = m.1 := by
      rcases hadj1 with h | h <;> omega
    have hv2 : (c'.getVert (c'.length - 1)).1 + 1 = m.1 := by
      rcases hadj2 with h | h <;> omega
    have heq : c'.getVert 1 = c'.getVert (c'.length - 1) := Fin.ext (by omega)
    have hnodup : c'.support.tail.Nodup := hc'.support_nodup
    have htail_len : c'.support.tail.length = c'.length := by
      simp [SimpleGraph.Walk.length_support]
    have h1_lt : 0 < c'.support.tail.length := by omega
    have h2_lt : c'.length - 2 < c'.support.tail.length := by omega
    have hget : ∀ k (hk : k < c'.support.tail.length),
        c'.support.tail[k]'hk = c'.getVert (k + 1) := by
      intro k hk
      rw [List.getElem_tail]
      have hopt := c'.getVert_eq_support_getElem? (n := k + 1) (by omega)
      rw [List.getElem?_eq_getElem (by rw [SimpleGraph.Walk.length_support]; omega)] at hopt
      exact (Option.some.inj hopt).symm
    have hidx : (0 : ℕ) = c'.length - 2 :=
      (List.Nodup.getElem_inj_iff hnodup).mp (by
        rw [hget 0 h1_lt, hget (c'.length - 2) h2_lt]
        have : c'.length - 2 + 1 = c'.length - 1 := by omega
        rw [this]
        exact heq)
    omega
  exact ⟨hconn, hacyc⟩

private theorem finPathGraph_dist_zero {n : ℕ} (hn : 0 < n) (v : Fin n) :
    (finPathGraph n).dist ⟨0, hn⟩ v = v.1 := by
  refine le_antisymm ?_ ?_
  · have h := (finPathGraph n).dist_le (finPathWalk n ⟨0, hn⟩ v (Nat.zero_le _))
    simpa [finPathWalk_length] using h
  · obtain ⟨p, hp⟩ := (finPathGraph_isTree hn).connected ⟨0, hn⟩ v |>.exists_walk_length_eq_dist
    have hge := (finPathGraph_dist_ge p).1
    dsimp only at hge
    omega

private theorem finPathGraph_isAncestor_zero {n : ℕ} (hn : 0 < n) (u v : Fin n) :
    (finPathGraph_isTree hn).IsAncestor ⟨0, hn⟩ u v ↔ u.1 ≤ v.1 := by
  have hT := finPathGraph_isTree hn
  have huniq : hT.uniquePath ⟨0, hn⟩ v = finPathWalk n ⟨0, hn⟩ v (Nat.zero_le _) :=
    (hT.uniquePath_eq_of_isPath
      (finPathWalkAux_isPath n (v.1 - 0) ⟨0, hn⟩ v (by dsimp only; omega))).symm
  change u ∈ (hT.uniquePath ⟨0, hn⟩ v).support ↔ u.1 ≤ v.1
  rw [huniq, finPathWalk, finPathWalkAux_mem_support]
  simp

private theorem finPathGraph_ncard_sector_zero {n : ℕ} (hn : 0 < n) (u : Fin n) :
    ((finPathGraph_isTree hn).sector ⟨0, hn⟩ u).ncard = n - u.1 := by
  classical
  have hT := finPathGraph_isTree hn
  have hfin : (hT.sector ⟨0, hn⟩ u).Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have heq : hfin.toFinset = (Finset.Ico u.1 n).attach.image
      (fun k ↦ (⟨k.1, (Finset.mem_Ico.mp k.2).2⟩ : Fin n)) := by
    ext v
    simp only [Set.Finite.mem_toFinset, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, Finset.mem_Ico]
    change hT.IsAncestor ⟨0, hn⟩ u v ↔ _
    rw [finPathGraph_isAncestor_zero hn u v]
    constructor
    · intro hle
      exact ⟨v.1, ⟨hle, v.2⟩, rfl⟩
    · rintro ⟨k, ⟨huk, _⟩, hk⟩
      have : k = v.1 := congrArg Fin.val hk
      omega
  rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Nat.card_Ico]

/-- **Public Counterexample to Literal Lemma 4.1 (`main.tex:514, 533-538`)**: On the 6-vertex path
graph `finPathGraph 6` rooted at `0` with height $h = 5$ and $\epsilon = 1/10 \in (0, 1)$, the
endpoint $v = 5$ lies outside `specialSetStrict` (which excludes level $h$), its nearest ancestor
in `specialSetStrict` is $S_{\mathrm{strict}}(5) = 4$, and
$\delta(5, 4) = 1 > \frac{10}{11} = \frac{2\epsilon}{1+\epsilon} \mathrm{level}(5)$. -/
theorem counterexample_prop1_strict :
    let hT := finPathGraph_isTree (n := 6) (by norm_num)
    let r : Fin 6 := ⟨0, by norm_num⟩
    let v : Fin 6 := ⟨5, by norm_num⟩
    let ε : ℝ := 1 / 10
    0 < ε ∧ ε < 1 ∧ v ∉ specialSetStrict hT r ε ∧
      ((2 * ε / (1 + ε)) * ((finPathGraph 6).dist r v : ℝ) <
        ((finPathGraph 6).dist (nearestSpecialStrict hT r ε v) v : ℝ)) := by
  intro hT r v ε
  have hh : bfsHeight hT r = 5 := by
    unfold bfsHeight
    refine le_antisymm ?_ ?_
    · rw [Finset.sup_le_iff]
      intro w _
      rw [finPathGraph_dist_zero (by norm_num) w]
      omega
    · have hle := Finset.le_sup (f := fun w : Fin 6 ↦ (finPathGraph 6).dist r w)
        (Finset.mem_univ v)
      rw [finPathGraph_dist_zero (by norm_num) v] at hle
      exact hle
  have hdv : (finPathGraph 6).dist r v = 5 := finPathGraph_dist_zero (by norm_num) v
  have hv_not : v ∉ specialSetStrict hT r ε := by
    rintro ⟨⟨_, _, hlt⟩, _⟩
    rw [hdv, hh] at hlt
    omega
  have hdist_ge1 : 1 ≤ (finPathGraph 6).dist (nearestSpecialStrict hT r ε v) v := by
    by_contra h0
    have hd0 : (finPathGraph 6).dist (nearestSpecialStrict hT r ε v) v = 0 := by omega
    have heq : nearestSpecialStrict hT r ε v = v :=
      (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd0).resolve_right
        (not_not.mpr (hT.connected _ _))
    classical
    unfold nearestSpecialStrict at heq
    dsimp only at heq
    split_ifs at heq with hne
    · have hmem := (Classical.choose_spec
        ((Finset.univ.filter fun u ↦ hT.IsAncestor r u v ∧ u ∈ specialSetStrict hT r ε)
          |>.exists_max_image (fun u ↦ (finPathGraph 6).dist r u) hne)).1
      exact hv_not (heq ▸ (Finset.mem_filter.mp hmem).2.2)
    · exact absurd (congrArg Fin.val heq) (by norm_num)
  refine ⟨by norm_num, by norm_num, hv_not, ?_⟩
  rw [hdv]
  have h1 : (1 : ℝ) ≤ ((finPathGraph 6).dist (nearestSpecialStrict hT r ε v) v : ℝ) := by
    exact_mod_cast hdist_ge1
  norm_num [ε]
  linarith

/-- **Public Counterexample to Literal Lemma 4.2 (`main.tex:539-543`)**: On the 11-vertex path
graph `finPathGraph 11` rooted at `0` with $\epsilon = 1/2 \in (0, 1)$, vertex $u = 5$ lies in
both `specialSet` and `specialSetStrict` at level $\ell = 5$, yet $w = 7 \in S$ (since
$\lfloor (3/2)^5 \rfloor = 7$ and $|T_r(7)| = 4 \ge 7/2$), forcing $V(5) = \{5, 6\}$ and
$|V(5)| = 2 < 5/2 = \epsilon \cdot \mathrm{level}(5)$. -/
theorem counterexample_prop2 :
    let hT := finPathGraph_isTree (n := 11) (by norm_num)
    let r : Fin 11 := ⟨0, by norm_num⟩
    let u : Fin 11 := ⟨5, by norm_num⟩
    let ε : ℝ := 1 / 2
    0 < ε ∧ ε < 1 ∧ u ∈ specialSet hT r ε ∧
      ((specialRegion hT r ε u).ncard : ℝ) < ε * ((finPathGraph 11).dist r u : ℝ) := by
  intro hT r u ε
  have hdu : (finPathGraph 11).dist r u = 5 := finPathGraph_dist_zero (by norm_num) u
  have hu_in : u ∈ specialSet hT r ε := by
    rw [mem_specialSet_iff_of_ne hT (by decide : u ≠ r), hdu,
      finPathGraph_ncard_sector_zero (by norm_num) u]
    refine ⟨⟨4, ?_⟩, by norm_num [ε]⟩
    have h1 : (5 : ℝ) ≤ (1 + ε) ^ (4 : ℕ) := by norm_num [ε]
    have h2 : (1 + ε) ^ (4 : ℕ) < (6 : ℝ) := by norm_num [ε]
    exact Nat.floor_eq_iff (by positivity) |>.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  let w : Fin 11 := ⟨7, by norm_num⟩
  have hdw : (finPathGraph 11).dist r w = 7 := finPathGraph_dist_zero (by norm_num) w
  have hw_in : w ∈ specialSet hT r ε := by
    rw [mem_specialSet_iff_of_ne hT (by decide : w ≠ r), hdw,
      finPathGraph_ncard_sector_zero (by norm_num) w]
    refine ⟨⟨5, ?_⟩, by norm_num [ε]⟩
    have h1 : (7 : ℝ) ≤ (1 + ε) ^ (5 : ℕ) := by norm_num [ε]
    have h2 : (1 + ε) ^ (5 : ℕ) < (8 : ℝ) := by norm_num [ε]
    exact Nat.floor_eq_iff (by positivity) |>.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  -- Every `x ∈ specialRegion hT r ε u` must have `5 ≤ x.1 < 7`, so `|V(u)| ≤ 2`.
  have hsub : specialRegion hT r ε u ⊆ {⟨5, by norm_num⟩, ⟨6, by norm_num⟩} := by
    intro x hx
    rw [mem_specialRegion_iff] at hx
    have hux : hT.IsAncestor r u x := hx ▸ nearestSpecial_isAncestor hT r ε x
    have h5 : 5 ≤ x.1 := (finPathGraph_isAncestor_zero (by norm_num) u x).mp hux
    have hlt7 : x.1 < 7 := by
      by_contra hge
      push Not at hge
      have hwx : hT.IsAncestor r w x := (finPathGraph_isAncestor_zero (by norm_num) w x).mpr hge
      have hle := dist_le_dist_nearestSpecial hT r ε hwx hw_in
      rw [hx, hdu, hdw] at hle
      omega
    have hcases : x.1 = 5 ∨ x.1 = 6 := by omega
    rcases hcases with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have hcard_le : (specialRegion hT r ε u).ncard ≤ 2 := by
    calc
      (specialRegion hT r ε u).ncard
          ≤ ({(⟨5, by norm_num⟩ : Fin 11), ⟨6, by norm_num⟩} : Set _).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 2 := by
        rw [Set.ncard_pair (by decide : (⟨5, by norm_num⟩ : Fin 11) ≠ ⟨6, by norm_num⟩)]
  refine ⟨by norm_num, by norm_num, hu_in, ?_⟩
  rw [hdu]
  have hcard_r : ((specialRegion hT r ε u).ncard : ℝ) ≤ 2 := by exact_mod_cast hcard_le
  norm_num [ε]
  linarith

end Counterexamples

/-! ### Definition 4.3 (Detours) and Observation 4.4 (Type II Monotonicity) -/

section DetoursSection

variable {V : Type*}

/-- **Definition 4.3 (`main.tex:577-585`)**: Given $x \prec y$ on $\mathbf{P}(r, y)$, a walk
`p_ab : G.Walk a b` is a *detour* for `(r, y, x)` if $r \preceq a \prec x \prec b \preceq y$,
$p_{a, b}$ meets $\mathbf{P}(r, y)$ only at $\{a, b\}$, and
$\mathbf{P}(r, a) :: p_{a, b} :: \mathbf{P}(b, y)$ achieves the shortest avoiding length
$\delta(r, y, x)$. -/
structure IsShortestDetour {G T : SimpleGraph V} {r : V}
    (hBFS : IsShortestPathTree G (fun _ _ ↦ 1) r T)
    (x y a b : V) (pab : G.Walk a b) : Prop where
  /-- Detour departure vertex `a` lies on $\mathbf{P}(r, y)$. -/
  a_anc : hBFS.isTree.IsAncestor r a y
  /-- Detour arrival vertex `b` lies on $\mathbf{P}(r, y)$. -/
  b_anc : hBFS.isTree.IsAncestor r b y
  /-- Departure vertex `a` strictly precedes the failed vertex `x`. -/
  a_lt_x : T.dist r a < T.dist r x
  /-- Arrival vertex `b` strictly follows the failed vertex `x`. -/
  x_lt_b : T.dist r x < T.dist r b
  /-- Detour `pab` intersects $\mathbf{P}(r, y)$ only at its endpoints `{a, b}`. -/
  meets_only_ends : ∀ w ∈ pab.support, w ∈ (hBFS.isTree.uniquePath r y).support → w = a ∨ w = b
  /-- Detour `pab` avoids the failed vertex `x`. -/
  avoids_x : x ∉ pab.support
  /-- The concatenated path $\mathbf{P}(r, a) :: p_{a, b} :: \mathbf{P}(b, y)$ achieves
  `edistAvoid G x r y`. -/
  optimal : ((T.dist r a + pab.length + (T.dist r y - T.dist r b) : ℕ) : ℕ∞) = edistAvoid G x r y

/-- Classification of detours relative to the previous special ancestor `v'` of `v`
(`main.tex:589-594`): Type I ($b \preceq v'$) vs Type II ($v' \prec b$). -/
inductive DetourType : Type where
  | typeI : DetourType
  | typeII : DetourType
  deriving DecidableEq

/-- **Existence of Shortest Detour Decomposition (Definition 4.3, `main.tex:577-585`)**: Whenever
$x \prec y$ on $\mathbf{P}(r, y)$ and $\delta(r, y, x) < \infty$, there exist vertices
$r \preceq a \prec x \prec b \preceq y$ and a detour walk `pab : G.Walk a b` satisfying
`IsShortestDetour hBFS x y a b pab`. -/
theorem exists_detour_decomp [Finite V] {G T : SimpleGraph V} {r x y : V}
    (hBFS : IsShortestPathTree G (fun _ _ ↦ 1) r T)
    (hxy : hBFS.isTree.IsAncestor r x y) (hne : x ≠ y)
    (hfin : edistAvoid G x r y ≠ ⊤) :
    ∃ (a b : V) (pab : G.Walk a b), IsShortestDetour hBFS x y a b pab := by
  obtain ⟨q, hqx, hqlen⟩ := exists_path_length_eq_edistAvoid hfin
  let A : Set V := {u | u ∈ (hBFS.isTree.uniquePath r y).support ∧ T.dist r u < T.dist r x}
  let B : Set V := {u | u ∈ (hBFS.isTree.uniquePath r y).support ∧ T.dist r x < T.dist r u}
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro w hwA hwB
    have h1 := hwA.2
    have h2 := hwB.2
    omega
  have hx_ne_r : x ≠ r := by
    intro hxr
    exact hqx (hxr ▸ q.1.start_mem_support)
  have hr_A : r ∈ A := by
    refine ⟨hBFS.isTree.isAncestor_root r y, ?_⟩
    rw [SimpleGraph.dist_self]
    by_contra h0
    have hd0 : T.dist r x = 0 := by omega
    exact hx_ne_r (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd0 |>.resolve_right
      (not_not.mpr (hBFS.isTree.connected r x))).symm
  have hy_B : y ∈ B := by
    refine ⟨hBFS.isTree.isAncestor_refl r y, ?_⟩
    have := hBFS.isTree.vertexLength_lt_of_isAncestor_ne hxy hne
    rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this
    exact this
  have hprefix_suffix : ∃ (a b : V) (pab : G.Walk a b),
      a ∈ A ∧ b ∈ B ∧
      (∀ w ∈ pab.support, w ∈ q.1.support) ∧
      (∀ w ∈ pab.support, w ∈ A ∪ B → w = a ∨ w = b) ∧
      T.dist r a + pab.length + (T.dist r y - T.dist r b) ≤ q.1.length := by
    classical
    have hsplitB : ∀ (n : ℕ) {u z : V} (p : G.Walk u z), p.length ≤ n → u ∉ B → z ∈ B →
        ∃ (b : V) (p₁ : G.Walk u b) (p₂ : G.Walk b z),
          b ∈ B ∧ (∀ w ∈ p₁.support, w ∈ p.support) ∧
          (∀ w ∈ p₁.support, w ∈ B → w = b) ∧ p₁.length + p₂.length = p.length := by
      intro n
      induction n with
      | zero =>
        intro u z p hlen hu hz
        cases p with
        | nil => exact (hu hz).elim
        | cons _ _ => simp at hlen
      | succ n ih =>
        intro u z p hlen hu hz
        cases p with
        | nil => exact (hu hz).elim
        | @cons _ m _ hum p' =>
          by_cases hm : m ∈ B
          · refine ⟨m, SimpleGraph.Walk.cons hum SimpleGraph.Walk.nil, p', hm, ?_, ?_,
              by simp; omega⟩
            · intro w hw
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
              rcases hw with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr p'.start_mem_support
            · intro w hw hwB
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl
              · exact (hu hwB).elim
              · rfl
          · simp only [SimpleGraph.Walk.length_cons] at hlen
            obtain ⟨b, p₁, p₂, hb, hsupp, huniqB, hsum⟩ := ih p' (by omega) hm hz
            refine ⟨b, SimpleGraph.Walk.cons hum p₁, p₂, hb, ?_, ?_, by
              simp only [SimpleGraph.Walk.length_cons]; omega⟩
            · intro w hw
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw ⊢
              rcases hw with rfl | hw'
              · exact Or.inl rfl
              · exact Or.inr (hsupp w hw')
            · intro w hw hwB
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
              rcases hw with rfl | hw'
              · exact (hu hwB).elim
              · exact huniqB w hw' hwB
    have hsplitA : ∀ (n : ℕ) {u z : V} (p : G.Walk u z), p.length ≤ n → u ∉ A → z ∈ A →
        ∃ (a : V) (p₁ : G.Walk u a) (p₂ : G.Walk a z),
          a ∈ A ∧ (∀ w ∈ p₁.support, w ∈ p.support) ∧
          (∀ w ∈ p₁.support, w ∈ A → w = a) ∧ p₁.length + p₂.length = p.length := by
      intro n
      induction n with
      | zero =>
        intro u z p hlen hu hz
        cases p with
        | nil => exact (hu hz).elim
        | cons _ _ => simp at hlen
      | succ n ih =>
        intro u z p hlen hu hz
        cases p with
        | nil => exact (hu hz).elim
        | @cons _ m _ hum p' =>
          by_cases hm : m ∈ A
          · refine ⟨m, SimpleGraph.Walk.cons hum SimpleGraph.Walk.nil, p', hm, ?_, ?_,
              by simp; omega⟩
            · intro w hw
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
              rcases hw with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr p'.start_mem_support
            · intro w hw hwA
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl
              · exact (hu hwA).elim
              · rfl
          · simp only [SimpleGraph.Walk.length_cons] at hlen
            obtain ⟨a, p₁, p₂, ha, hsupp, huniqA, hsum⟩ := ih p' (by omega) hm hz
            refine ⟨a, SimpleGraph.Walk.cons hum p₁, p₂, ha, ?_, ?_, by
              simp only [SimpleGraph.Walk.length_cons]; omega⟩
            · intro w hw
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw ⊢
              rcases hw with rfl | hw'
              · exact Or.inl rfl
              · exact Or.inr (hsupp w hw')
            · intro w hw hwA
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
              rcases hw with rfl | hw'
              · exact (hu hwA).elim
              · exact huniqA w hw' hwA
    obtain ⟨b, q₁, q₂, hb, hq₁_supp, hq₁_B, hq_sum⟩ :=
      hsplitB q.1.length q.1 le_rfl (Set.disjoint_left.mp hdisj hr_A) hy_B
    obtain ⟨a, r₁, r₂, ha, hr₁_supp, hr₁_A, hr_sum⟩ :=
      hsplitA q₁.reverse.length q₁.reverse le_rfl (Set.disjoint_right.mp hdisj hb) hr_A
    refine ⟨a, b, r₁.reverse, ha, hb, ?_, ?_, ?_⟩
    · intro w hw
      have hw1 : w ∈ r₁.support := by simpa [SimpleGraph.Walk.support_reverse] using hw
      have hw2 : w ∈ q₁.support := by simpa [SimpleGraph.Walk.support_reverse] using hr₁_supp w hw1
      exact hq₁_supp w hw2
    · intro w hw hwAB
      have hw1 : w ∈ r₁.support := by simpa [SimpleGraph.Walk.support_reverse] using hw
      rcases hwAB with hwA | hwB
      · exact Or.inl (hr₁_A w hw1 hwA)
      · have hw2 : w ∈ q₁.support := by
          simpa [SimpleGraph.Walk.support_reverse] using hr₁_supp w hw1
        exact Or.inr (hq₁_B w hw2 hwB)
    · -- `T.dist r a ≤ r₂.length` and `T.dist r y - T.dist r b ≤ q₂.length`.
      have hda_le : T.dist r a ≤ r₂.length := by
        have h1 : (T.dist r a : ℝ≥0∞) = wdist G (fun _ _ ↦ 1) r a := by
          rw [← hBFS.dist_eq a, walkWeight_mapLe, walkWeight_one,
            hBFS.isTree.uniquePath_length_eq_dist r a]
          simp
        have h2 : wdist G (fun _ _ ↦ 1) r a ≤ (walkWeight (fun _ _ ↦ 1) r₂.reverse : ℝ≥0∞) :=
          wdist_le _ r₂.reverse
        rw [← h1, walkWeight_one, SimpleGraph.Walk.length_reverse] at h2
        exact_mod_cast h2
      have hdb_le : T.dist r y - T.dist r b ≤ q₂.length := by
        have hby : T.dist b y = T.dist r y - T.dist r b := by
          have happ := hBFS.isTree.uniquePath_append_of_mem_support hb.1
          have hlen := congrArg SimpleGraph.Walk.length happ
          rw [SimpleGraph.Walk.length_append, hBFS.isTree.uniquePath_length_eq_dist r b,
            hBFS.isTree.uniquePath_length_eq_dist b y,
            hBFS.isTree.uniquePath_length_eq_dist r y] at hlen
          omega
        have h1 : (T.dist b y : ℝ≥0∞) = wdist G (fun _ _ ↦ 1) b y := by
          rw [← (hBFS.dist_eq_of_isAncestor hb.1).1, walkWeight_mapLe, walkWeight_one,
            hBFS.isTree.uniquePath_length_eq_dist b y]
          simp
        have h2 : wdist G (fun _ _ ↦ 1) b y ≤ (walkWeight (fun _ _ ↦ 1) q₂ : ℝ≥0∞) :=
          wdist_le _ q₂
        rw [← h1, walkWeight_one] at h2
        have h3 : T.dist b y ≤ q₂.length := by exact_mod_cast h2
        omega
      simp only [SimpleGraph.Walk.length_reverse] at hr_sum ⊢
      omega
  obtain ⟨a, b, pab, ha, hb, hpab_supp, hpab_AB, hlen_le⟩ := hprefix_suffix
  have hx_not_pab : x ∉ pab.support := fun h ↦ hqx (hpab_supp x h)
  have hmeets : ∀ w ∈ pab.support, w ∈ (hBFS.isTree.uniquePath r y).support → w = a ∨ w = b := by
    intro w hwp hwy
    have hwx : w ≠ x := fun h ↦ hx_not_pab (h ▸ hwp)
    have hdist_ne : T.dist r w ≠ T.dist r x := by
      intro heq
      exact hwx (hBFS.isTree.isAncestor_antisymm
        (isAncestor_of_isAncestor_of_dist_le hBFS.isTree hwy hxy (by omega))
        (isAncestor_of_isAncestor_of_dist_le hBFS.isTree hxy hwy (by omega)))
    have hwAB : w ∈ A ∪ B := by
      rcases lt_or_gt_of_ne hdist_ne with hlt | hgt
      · exact Or.inl ⟨hwy, hlt⟩
      · exact Or.inr ⟨hwy, hgt⟩
    exact hpab_AB w hwp hwAB
  -- Build the avoiding walk `P(r, a) ++ pab ++ P(b, y)` to prove `edistAvoid ≤ len`.
  let P_ra := (hBFS.isTree.uniquePath r a).mapLe hBFS.le
  let P_by := (hBFS.isTree.uniquePath b y).mapLe hBFS.le
  let comb := (P_ra.append pab).append P_by
  have hcomb_avoid : x ∉ comb.support := by
    intro hmem
    rcases (SimpleGraph.Walk.mem_support_append_iff (P_ra.append pab) P_by).mp hmem with h1 | h2
    · rcases (SimpleGraph.Walk.mem_support_append_iff P_ra pab).mp h1 with h1a | h1b
      · rw [SimpleGraph.Walk.support_mapLe_eq_support] at h1a
        have hle := hBFS.isTree.vertexLength_le_of_isAncestor h1a
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hle
        have := ha.2
        omega
      · exact hx_not_pab h1b
    · rw [SimpleGraph.Walk.support_mapLe_eq_support] at h2
      have hbx : hBFS.isTree.IsAncestor r b x := mem_sector_of_mem_uniquePath hBFS.isTree hb.1 h2
      have hle := hBFS.isTree.vertexLength_le_of_isAncestor hbx
      rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hle
      have := hb.2
      omega
  have hcomb_len : comb.length = T.dist r a + pab.length + (T.dist r y - T.dist r b) := by
    have hby : T.dist b y = T.dist r y - T.dist r b := by
      have happ := hBFS.isTree.uniquePath_append_of_mem_support hb.1
      have hlen := congrArg SimpleGraph.Walk.length happ
      rw [SimpleGraph.Walk.length_append, hBFS.isTree.uniquePath_length_eq_dist r b,
        hBFS.isTree.uniquePath_length_eq_dist b y,
        hBFS.isTree.uniquePath_length_eq_dist r y] at hlen
      omega
    simp [comb, P_ra, P_by, SimpleGraph.Walk.length_append, hBFS.isTree.uniquePath_length_eq_dist,
      hby]
  have hle_avoid : edistAvoid G x r y ≤ (comb.length : ℕ∞) := edistAvoid_le comb hcomb_avoid
  have hge_avoid : (comb.length : ℕ∞) ≤ edistAvoid G x r y := by
    rw [← hqlen, hcomb_len]
    exact_mod_cast hlen_le
  refine ⟨a, b, pab, ⟨ha.1, hb.1, ha.2, hb.2, hmeets, hx_not_pab, ?_⟩⟩
  rw [← hcomb_len]
  exact le_antisymm hge_avoid hle_avoid

/-- **Core Mechanism of Observation 4.4 (`main.tex:623-630`)**: If `pab` is a Type II shortest
detour for `(r, v, α₁)` relative to `v'` (i.e. `v' ≺ b` and `α₁ ≺ v'`), then for any deeper
ancestor `α₂` on `P(α₁, v')` (`α₁ ⪯ α₂ ⪯ v'`), the assembled avoiding walk
$\mathbf{P}(r, a) :: p_{a, b} :: \mathbf{P}(b, v)$ also avoids `α₂`, hence
$\delta(r, v, \alpha_2) \le \delta(r, v, \alpha_1)$. -/
theorem typeII_avoids_deeper {G T : SimpleGraph V} {r v v' α₁ α₂ a b : V}
    (hBFS : IsShortestPathTree G (fun _ _ ↦ 1) r T)
    (hv'v : hBFS.isTree.IsAncestor r v' v)
    (hα₂v' : hBFS.isTree.IsAncestor r α₂ v')
    (hα₁α₂ : T.dist r α₁ ≤ T.dist r α₂)
    {pab : G.Walk a b} (hdet : IsShortestDetour hBFS α₁ v a b pab)
    (htypeII : T.dist r v' < T.dist r b) :
    let comb := (((hBFS.isTree.uniquePath r a).mapLe hBFS.le).append pab).append
      ((hBFS.isTree.uniquePath b v).mapLe hBFS.le)
    α₂ ∉ comb.support ∧
      (comb.length : ℕ∞) = edistAvoid G α₁ r v ∧
      edistAvoid G α₂ r v ≤ edistAvoid G α₁ r v := by
  intro comb
  have hα₂v : hBFS.isTree.IsAncestor r α₂ v := hBFS.isTree.isAncestor_trans hα₂v' hv'v
  have hα₂_le_v' : T.dist r α₂ ≤ T.dist r v' := by
    have := hBFS.isTree.vertexLength_le_of_isAncestor hα₂v'
    rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this
    exact this
  have hcomb_avoid : α₂ ∉ comb.support := by
    intro hmem
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hmem with h1 | h2
    · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h1 with h1a | h1b
      · rw [SimpleGraph.Walk.support_mapLe_eq_support] at h1a
        have hle := hBFS.isTree.vertexLength_le_of_isAncestor h1a
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hle
        have := hdet.a_lt_x
        omega
      · rcases hdet.meets_only_ends α₂ h1b hα₂v with heq | heq
        · have := hdet.a_lt_x
          rw [heq] at hα₁α₂
          omega
        · rw [heq] at hα₂_le_v'
          omega
    · rw [SimpleGraph.Walk.support_mapLe_eq_support] at h2
      have hbα₂ : hBFS.isTree.IsAncestor r b α₂ :=
        mem_sector_of_mem_uniquePath hBFS.isTree hdet.b_anc h2
      have hle := hBFS.isTree.vertexLength_le_of_isAncestor hbα₂
      rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hle
      omega
  have hcomb_len : (comb.length : ℕ∞) = edistAvoid G α₁ r v := by
    have hbv : T.dist b v = T.dist r v - T.dist r b := by
      have happ := hBFS.isTree.uniquePath_append_of_mem_support hdet.b_anc
      have hlen := congrArg SimpleGraph.Walk.length happ
      rw [SimpleGraph.Walk.length_append, hBFS.isTree.uniquePath_length_eq_dist r b,
        hBFS.isTree.uniquePath_length_eq_dist b v,
        hBFS.isTree.uniquePath_length_eq_dist r v] at hlen
      omega
    have hcl : comb.length = T.dist r a + pab.length + (T.dist r v - T.dist r b) := by
      simp [comb, SimpleGraph.Walk.length_append, hBFS.isTree.uniquePath_length_eq_dist, hbv]
    rw [hcl, hdet.optimal]
  refine ⟨hcomb_avoid, hcomb_len, ?_⟩
  rw [← hcomb_len]
  exact edistAvoid_le comb hcomb_avoid

/-- **Observation 4.4 (`main.tex:623-630`)**: If $\alpha_1, \dots, \alpha_t$ are ancestors of
$v'$ in increasing order of level such that each $\alpha_j$ admits a Type II shortest detour to
$v$, then $\delta(r, v, \alpha_1) \ge \dots \ge \delta(r, v, \alpha_t)$. -/
theorem obs_typeII_antitone {G T : SimpleGraph V} {r v v' : V}
    (hBFS : IsShortestPathTree G (fun _ _ ↦ 1) r T)
    (hv'v : hBFS.isTree.IsAncestor r v' v)
    {t : ℕ} (α : Fin t → V)
    (hα_anc : ∀ i : Fin t, hBFS.isTree.IsAncestor r (α i) v')
    (hα_mono : Monotone fun i : Fin t ↦ T.dist r (α i))
    (hα_typeII : ∀ i : Fin t,
      ∃ (a b : V) (pab : G.Walk a b),
        IsShortestDetour hBFS (α i) v a b pab ∧ T.dist r v' < T.dist r b) :
    Antitone fun i : Fin t ↦ edistAvoid G (α i) r v := by
  intro i j hij
  obtain ⟨a, b, pab, hdet, hII⟩ := hα_typeII i
  exact (typeII_avoids_deeper hBFS hv'v (hα_anc j) (hα_mono hij) hdet hII).2.2

end DetoursSection

end Papers.arxiv_1001_0824

end
