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

import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.1 (Part 2): Augmented Graphs $G_r(O_i)$ and Theorem 3.4 (`PathOracle`)

This module completes Section 3.1 (`main.tex:361-428`) of Khanna and Baswana (`arXiv:1001.0824`):

- **Augmented graph $G_r(O_i)$** (`OVert`, `augORootWeight`, `augOGraph`, `augOWeight`,
  `isPosWeight_augOWeight`): compresses $U_i$ and $D_i$ into edges incident to $r$.
- **Lemma 3.2 (`lemma_O_i`, `main.tex:390-394`)**: exact shortest paths from
  $r$ in $G_r(O_i)$ yield $\alpha$-approximate avoiding shortest paths to all $v \in O_i$.
- **Observation 3.3 (`obs_generic_t`, `main.tex:396-403`)**: any
  $(1+\epsilon)$-approximate oracle on $D_i$ extends to all of $V$ via $G_r(O_i)$ and $T_r$.
- **Induced-graph exactness (`wdist_augOGraph_U_only_eq`, `main.tex:344-348`)**: omitting $D_i$
  edges recovers exact distances in $G[U_i \cup O_i]$.
- **Theorem 3.4 (`PathOracle`, `PathOracle.queryWalk`, `theorem_path`,
  `main.tex:422-428`)**: concrete $O(n)$-space (`≤ 10n` words), $O(m + n\log n)$-preprocessing
  oracle reporting 3-approximate shortest paths from $r$ avoiding any vertex on $\mathbf{P}(r, t)$.
-/

open scoped ENNReal BigOperators

public section

namespace Papers.arxiv_1001_0824

/-! ### Augmented Graph $G_r(O_i)$, Lemma 3.2, and Observation 3.3 -/

section SubproblemO

variable {V : Type*}

/-- Vertex type of the augmented graph $G_r(O_i)$: $O_i \cup \{r\}$ (`main.tex:375-388`). -/
abbrev OVert {T : SimpleGraph V} (hT : T.IsTree) (r t : V) (i : ℕ) : Type _ :=
  {v : V // v ∈ partO hT r t i ∨ v = r}

/-- Auxiliary edge weight from `r` to `o ∈ O_i` in $G_r(O_i)$ using exact distances on $U_i$ and
an $\alpha$-approximate distance map `dApprox` on $D_i$ (`main.tex:377-387`). -/
noncomputable def augORootWeight (G : SimpleGraph V) (w : V → V → NNReal)
    {T : SimpleGraph V} (hT : T.IsTree) (r t : V) (i : ℕ)
    (dApprox : V → ℝ≥0∞) (o : V) : ℝ≥0∞ :=
  min
    (⨅ (u : V) (_ : u ∈ partU hT r t i) (_ : G.Adj u o), wdist G w r u + (w u o : ℝ≥0∞))
    (⨅ (u : V) (_ : u ∈ partD hT r t i) (_ : G.Adj u o), dApprox u + (w u o : ℝ≥0∞))

/-- The augmented graph $G_r(O_i)$ on $O_i \cup \{r\}$ (`main.tex:375-388`), keeping an edge
`(r, o)` whenever `augORootWeight < ⊤`. -/
def augOGraph (G : SimpleGraph V) (w : V → V → NNReal) {T : SimpleGraph V} (hT : T.IsTree)
    (r t : V) (i : ℕ) (dApprox : V → ℝ≥0∞) : SimpleGraph (OVert hT r t i) where
  Adj a b :=
    (a.1 ∈ partO hT r t i ∧ b.1 ∈ partO hT r t i ∧ G.Adj a.1 b.1) ∨
    (a.1 = r ∧ b.1 ∈ partO hT r t i ∧ b.1 ≠ r ∧ augORootWeight G w hT r t i dApprox b.1 ≠ ⊤) ∨
    (b.1 = r ∧ a.1 ∈ partO hT r t i ∧ a.1 ≠ r ∧ augORootWeight G w hT r t i dApprox a.1 ≠ ⊤)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨ha, hb, hab⟩ | ⟨hr, hb, hne, hfin⟩ | ⟨hr, ha, hne, hfin⟩
    · exact Or.inl ⟨hb, ha, hab.symm⟩
    · exact Or.inr (Or.inr ⟨hr, hb, hne, hfin⟩)
    · exact Or.inr (Or.inl ⟨hr, ha, hne, hfin⟩)⟩
  loopless := ⟨fun a ha ↦ by
    rcases ha with ⟨_, _, hab⟩ | ⟨hr, _, hne, _⟩ | ⟨hr, _, hne, _⟩
    · exact G.loopless.irrefl a.1 hab
    · exact hne hr
    · exact hne hr⟩

/-- Edge weight function on $G_r(O_i)$ (`main.tex:377-387`). -/
noncomputable def augOWeight (G : SimpleGraph V) (w : V → V → NNReal)
    {T : SimpleGraph V} (hT : T.IsTree) (r t : V) (i : ℕ)
    (dApprox : V → ℝ≥0∞) (a b : OVert hT r t i) : NNReal := by
  classical
  exact if a.1 = r ∧ b.1 ≠ r then (augORootWeight G w hT r t i dApprox b.1).toNNReal
    else if b.1 = r ∧ a.1 ≠ r then (augORootWeight G w hT r t i dApprox a.1).toNNReal
    else w a.1 b.1

private theorem augOWeight_of_ne_root (G : SimpleGraph V) (w : V → V → NNReal)
    {T : SimpleGraph V} (hT : T.IsTree) {r t : V} {i : ℕ} {dApprox : V → ℝ≥0∞}
    {a b : OVert hT r t i} (ha : a.1 ≠ r) (hb : b.1 ≠ r) :
    augOWeight G w hT r t i dApprox a b = w a.1 b.1 := by
  classical
  unfold augOWeight; simp [ha, hb]

private theorem augOWeight_of_left_root (G : SimpleGraph V) (w : V → V → NNReal)
    {T : SimpleGraph V} (hT : T.IsTree) {r t : V} {i : ℕ} {dApprox : V → ℝ≥0∞}
    {a b : OVert hT r t i} (ha : a.1 = r) (hb : b.1 ≠ r) :
    augOWeight G w hT r t i dApprox a b = (augORootWeight G w hT r t i dApprox b.1).toNNReal := by
  classical
  unfold augOWeight; simp [ha, hb]

private theorem augOWeight_of_right_root (G : SimpleGraph V) (w : V → V → NNReal)
    {T : SimpleGraph V} (hT : T.IsTree) {r t : V} {i : ℕ} {dApprox : V → ℝ≥0∞}
    {a b : OVert hT r t i} (ha : a.1 ≠ r) (hb : b.1 = r) :
    augOWeight G w hT r t i dApprox a b = (augORootWeight G w hT r t i dApprox a.1).toNNReal := by
  classical
  unfold augOWeight; simp [ha, hb]

/-- `augOWeight` is a positive symmetric edge weight on `augOGraph`. -/
theorem isPosWeight_augOWeight [Finite V] {G T : SimpleGraph V} {w : V → V → NNReal}
    {r t : V} (hSPT : IsShortestPathTree G w r T) (hw : IsPosWeight G w)
    {i : ℕ} (hi : i ≤ (hSPT.isTree.uniquePath r t).length) (dApprox : V → ℝ≥0∞) :
    IsPosWeight (augOGraph G w hSPT.isTree r t i dApprox)
      (augOWeight G w hSPT.isTree r t i dApprox) := by
  classical
  have hpos_root : ∀ o : V, augORootWeight G w hSPT.isTree r t i dApprox o ≠ ⊤ →
      0 < (augORootWeight G w hSPT.isTree r t i dApprox o).toNNReal := by
    intro o hfin
    have hgt0 : 0 < augORootWeight G w hSPT.isTree r t i dApprox o := by
      have : Fintype V := Fintype.ofFinite V
      let inc := Finset.univ.filter fun u : V ↦ G.Adj u o
      by_cases hinc : inc.Nonempty
      · obtain ⟨u0, hu0, hmin⟩ := inc.exists_min_image (fun u ↦ w u o) hinc
        have hw0 : (0 : ℝ≥0∞) < (w u0 o : ℝ≥0∞) :=
          ENNReal.coe_pos.mpr (hw.pos (Finset.mem_filter.mp hu0).2)
        refine lt_of_lt_of_le hw0 (le_min ?_ ?_)
        · refine le_iInf fun u ↦ le_iInf fun _ ↦ le_iInf fun huo ↦ ?_
          have hle := hmin u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huo⟩)
          exact (ENNReal.coe_le_coe.mpr hle).trans le_add_self
        · refine le_iInf fun u ↦ le_iInf fun _ ↦ le_iInf fun huo ↦ ?_
          have hle := hmin u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huo⟩)
          exact (ENNReal.coe_le_coe.mpr hle).trans le_add_self
      · exfalso
        apply hfin
        unfold augORootWeight
        rw [min_eq_top]
        constructor <;>
          · simp only [iInf_eq_top]
            intro u _ huo
            exact (hinc ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huo⟩⟩).elim
    by_contra hle0
    rw [not_lt, nonpos_iff_eq_zero] at hle0
    exact hgt0.ne' (by rw [← ENNReal.coe_toNNReal hfin, hle0, ENNReal.coe_zero])
  refine ⟨?_, ?_⟩
  · intro a b hab
    rcases hab with ⟨ha, hb, hadj⟩ | ⟨har, _, hbn, hfin⟩ | ⟨hbr, _, han, hfin⟩
    · rw [augOWeight_of_ne_root G w hSPT.isTree
        (ne_root_of_mem_partO hSPT.isTree hi ha) (ne_root_of_mem_partO hSPT.isTree hi hb)]
      exact hw.pos hadj
    · rw [augOWeight_of_left_root G w hSPT.isTree har hbn]
      exact hpos_root b.1 hfin
    · rw [augOWeight_of_right_root G w hSPT.isTree han hbr]
      exact hpos_root a.1 hfin
  · intro a b
    dsimp only [augOWeight]
    by_cases ha : a.1 = r <;> by_cases hb : b.1 = r <;> simp [ha, hb, hw.symm]

/-- **Lemma 3.2 (`\label{O_i-lemma}`, `main.tex:390-394`)**: Given any stretch $\alpha \ge 1$ and
any $\alpha$-approximate distance map `dApprox` on $D_i$ avoiding $x_i$ (i.e.,
$\delta(r, u, x_i) \le \hat{\delta}(r, u, x_i) \le \alpha \delta(r, u, x_i)$ for all $u \in D_i$),
exact shortest-path distances from $r$ in $G_r(O_i)$ are $\alpha$-approximate shortest-path
distances from $r$ to all $v \in O_i$ avoiding $x_i$. -/
theorem lemma_O_i {G T : SimpleGraph V} {w : V → V → NNReal}
    {r t : V} (hSPT : IsShortestPathTree G w r T) (hw : IsPosWeight G w)
    {i : ℕ} (hi0 : 0 < i) (hi : i ≤ (hSPT.isTree.uniquePath r t).length)
    {α : NNReal} (hα : 1 ≤ α) {dApprox : V → ℝ≥0∞}
    (hD_lo : ∀ u ∈ partD hSPT.isTree r t i,
      wdistAvoid G w (pathVert hSPT.isTree r t i) r u ≤ dApprox u)
    (hD_hi : ∀ u ∈ partD hSPT.isTree r t i,
      dApprox u ≤ (α : ℝ≥0∞) * wdistAvoid G w (pathVert hSPT.isTree r t i) r u)
    {v : V} (hv : v ∈ partO hSPT.isTree r t i) :
    wdistAvoid G w (pathVert hSPT.isTree r t i) r v ≤
        wdist (augOGraph G w hSPT.isTree r t i dApprox)
          (augOWeight G w hSPT.isTree r t i dApprox) ⟨r, Or.inr rfl⟩ ⟨v, Or.inl hv⟩ ∧
      wdist (augOGraph G w hSPT.isTree r t i dApprox)
          (augOWeight G w hSPT.isTree r t i dApprox) ⟨r, Or.inr rfl⟩ ⟨v, Or.inl hv⟩ ≤
        (α : ℝ≥0∞) * wdistAvoid G w (pathVert hSPT.isTree r t i) r v := by
  let xi := pathVert hSPT.isTree r t i
  have hxi_ne_r : xi ≠ r := pathVert_ne_root_of_pos hSPT.isTree r t hi0 hi
  have hxi_not_O : xi ∉ partO hSPT.isTree r t i := fun h ↦
    ((mem_partO_iff hSPT.isTree).mp h).2.1 rfl
  have hxi_not_U : xi ∉ partU hSPT.isTree r t i := fun h ↦
    ((mem_partU_iff hSPT.isTree).mp h) (hSPT.isTree.self_mem_sector r xi)
  have hxi_not_D : xi ∉ partD hSPT.isTree r t i := pathVert_not_mem_partD hSPT.isTree r t i
  have hα_coe : (1 : ℝ≥0∞) ≤ (α : ℝ≥0∞) := by exact_mod_cast hα
  have hα_ne0 : (α : ℝ≥0∞) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hα_coe)
  constructor
  · -- Lower bound: every walk in `G_r(O_i)` from `r` to `v` has weight `≥ wdistAvoid G w xi r v`.
    refine le_wdist fun q ↦ ?_
    suffices ∀ (a b : OVert hSPT.isTree r t i)
        (q : (augOGraph G w hSPT.isTree r t i dApprox).Walk a b),
        wdistAvoid G w xi a.1 b.1 ≤
          (walkWeight (augOWeight G w hSPT.isTree r t i dApprox) q : ℝ≥0∞) from
      this ⟨r, Or.inr rfl⟩ ⟨v, Or.inl hv⟩ q
    intro a b q
    induction q with
    | @nil a =>
      have ha_ne : a.1 ≠ xi := by
        rcases a.2 with haO | har
        · exact fun h ↦ hxi_not_O (h ▸ haO)
        · exact har.symm ▸ hxi_ne_r.symm
      rw [wdistAvoid_self_of_ne G w ha_ne]
      exact zero_le
    | @cons a b c hab q ih =>
      refine (wdistAvoid_triangle G w xi a.1 b.1 c.1).trans ?_
      rw [walkWeight_cons, ENNReal.coe_add]
      refine add_le_add ?_ ih
      rcases hab with ⟨haO, hbO, hadj⟩ | ⟨har, hbO, hbn, hfin⟩ | ⟨hbr, haO, han, hfin⟩
      · have han : a.1 ≠ r := ne_root_of_mem_partO hSPT.isTree hi haO
        have hbn : b.1 ≠ r := ne_root_of_mem_partO hSPT.isTree hi hbO
        rw [augOWeight_of_ne_root G w hSPT.isTree han hbn]
        exact wdistAvoid_le_of_adj w hadj (fun h ↦ hxi_not_O (h ▸ haO))
          (fun h ↦ hxi_not_O (h ▸ hbO))
      · rw [augOWeight_of_left_root G w hSPT.isTree har hbn, ENNReal.coe_toNNReal hfin, har]
        unfold augORootWeight
        refine le_min ?_ ?_
        · refine le_iInf fun u ↦ le_iInf fun huU ↦ le_iInf fun huo ↦ ?_
          have hru : wdistAvoid G w xi r u = wdist G w r u :=
            hSPT.wdistAvoid_eq_of_not_isAncestor ((mem_partU_iff hSPT.isTree).mp huU)
          rw [← hru]
          exact (wdistAvoid_triangle G w xi r u b.1).trans
            (add_le_add le_rfl (wdistAvoid_le_of_adj w huo (fun h ↦ hxi_not_U (h ▸ huU))
              (fun h ↦ hxi_not_O (h ▸ hbO))))
        · refine le_iInf fun u ↦ le_iInf fun huD ↦ le_iInf fun huo ↦ ?_
          exact (wdistAvoid_triangle G w xi r u b.1).trans
            (add_le_add (hD_lo u huD) (wdistAvoid_le_of_adj w huo (fun h ↦ hxi_not_D (h ▸ huD))
              (fun h ↦ hxi_not_O (h ▸ hbO))))
      · rw [augOWeight_of_right_root G w hSPT.isTree han hbr, ENNReal.coe_toNNReal hfin, hbr,
          wdistAvoid_comm hw.symm]
        unfold augORootWeight
        refine le_min ?_ ?_
        · refine le_iInf fun u ↦ le_iInf fun huU ↦ le_iInf fun huo ↦ ?_
          have hru : wdistAvoid G w xi r u = wdist G w r u :=
            hSPT.wdistAvoid_eq_of_not_isAncestor ((mem_partU_iff hSPT.isTree).mp huU)
          rw [← hru]
          exact (wdistAvoid_triangle G w xi r u a.1).trans
            (add_le_add le_rfl (wdistAvoid_le_of_adj w huo (fun h ↦ hxi_not_U (h ▸ huU))
              (fun h ↦ hxi_not_O (h ▸ haO))))
        · refine le_iInf fun u ↦ le_iInf fun huD ↦ le_iInf fun huo ↦ ?_
          exact (wdistAvoid_triangle G w xi r u a.1).trans
            (add_le_add (hD_lo u huD) (wdistAvoid_le_of_adj w huo (fun h ↦ hxi_not_D (h ▸ huD))
              (fun h ↦ hxi_not_O (h ▸ haO))))
  · -- Upper bound: divide by `α` and apply `le_wdistAvoid`.
    rw [← ENNReal.div_le_iff' hα_ne0 ENNReal.coe_ne_top]
    refine le_wdistAvoid fun p hpxi ↦ ?_
    rw [ENNReal.div_le_iff' hα_ne0 ENNReal.coe_ne_top]
    suffices ∀ (k : ℕ) (a : V) (ha : a ∈ partU hSPT.isTree r t i ∪ partD hSPT.isTree r t i)
        (q : G.Walk a v), q.length ≤ k → xi ∉ q.support →
        wdist (augOGraph G w hSPT.isTree r t i dApprox)
          (augOWeight G w hSPT.isTree r t i dApprox) ⟨r, Or.inr rfl⟩ ⟨v, Or.inl hv⟩ ≤
          (α : ℝ≥0∞) * (wdistAvoid G w xi r a + (walkWeight w q : ℝ≥0∞)) by
      have hrU : r ∈ partU hSPT.isTree r t i ∪ partD hSPT.isTree r t i :=
        Or.inl ((mem_partU_iff hSPT.isTree).mpr (not_mem_sector_root hSPT.isTree hxi_ne_r))
      have h0 := this p.length r hrU p le_rfl hpxi
      rwa [wdistAvoid_self_of_ne G w hxi_ne_r.symm, zero_add] at h0
    intro k
    induction k with
    | zero =>
      intro a ha q hlen _
      cases q with
      | nil =>
        rcases ha with haU | haD
        · exact (((mem_partU_iff hSPT.isTree).mp haU) ((mem_partO_iff hSPT.isTree).mp hv).1).elim
        · exact (((mem_partO_iff hSPT.isTree).mp hv).2.2 haD).elim
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro a ha q hlen hqxi
      cases q with
      | nil =>
        rcases ha with haU | haD
        · exact (((mem_partU_iff hSPT.isTree).mp haU) ((mem_partO_iff hSPT.isTree).mp hv).1).elim
        · exact (((mem_partO_iff hSPT.isTree).mp hv).2.2 haD).elim
      | @cons _ b _ hab q =>
        have hqxi' : xi ∉ q.support := fun h ↦ hqxi (by simp [h])
        have hbn_xi : b ≠ xi := fun h ↦ hqxi' (h ▸ q.start_mem_support)
        have han_xi : a ≠ xi := fun h ↦ hqxi (by simp [h])
        by_cases hb : b ∈ partO hSPT.isTree r t i
        · by_cases hall : ∀ z ∈ q.support, z ∈ partO hSPT.isTree r t i
          · -- Lift `q` into `augOGraph`, preceded by edge `(r, b)`.
            have hroot_le : augORootWeight G w hSPT.isTree r t i dApprox b ≤
                (α : ℝ≥0∞) * (wdistAvoid G w xi r a + (w a b : ℝ≥0∞)) := by
              rcases ha with haU | haD
              · have h1 : augORootWeight G w hSPT.isTree r t i dApprox b ≤
                    wdist G w r a + (w a b : ℝ≥0∞) :=
                  (min_le_left _ _).trans (iInf₂_le_of_le a haU (iInf_le _ hab))
                have h2 : wdist G w r a = wdistAvoid G w xi r a :=
                  (hSPT.wdistAvoid_eq_of_not_isAncestor ((mem_partU_iff hSPT.isTree).mp haU)).symm
                rw [h2] at h1
                exact h1.trans (by
                  calc
                    wdistAvoid G w xi r a + (w a b : ℝ≥0∞)
                        = 1 * (wdistAvoid G w xi r a + (w a b : ℝ≥0∞)) := (one_mul _).symm
                    _ ≤ (α : ℝ≥0∞) * (wdistAvoid G w xi r a + (w a b : ℝ≥0∞)) :=
                      mul_le_mul_of_nonneg_right hα_coe zero_le)
              · have h1 : augORootWeight G w hSPT.isTree r t i dApprox b ≤
                    dApprox a + (w a b : ℝ≥0∞) :=
                  (min_le_right _ _).trans (iInf₂_le_of_le a haD (iInf_le _ hab))
                have h2 : (w a b : ℝ≥0∞) ≤ (α : ℝ≥0∞) * (w a b : ℝ≥0∞) := by
                  calc
                    (w a b : ℝ≥0∞) = 1 * (w a b : ℝ≥0∞) := (one_mul _).symm
                    _ ≤ (α : ℝ≥0∞) * (w a b : ℝ≥0∞) := mul_le_mul_of_nonneg_right hα_coe zero_le
                exact h1.trans ((add_le_add (hD_hi a haD) h2).trans_eq (mul_add _ _ _).symm)
            by_cases hfin_root : augORootWeight G w hSPT.isTree r t i dApprox b = ⊤
            · rw [hfin_root] at hroot_le
              have htop : (α : ℝ≥0∞) * (wdistAvoid G w xi r a + (w a b : ℝ≥0∞)) = ⊤ :=
                top_unique hroot_le
              have htop' : (α : ℝ≥0∞) * (wdistAvoid G w xi r a +
                  (walkWeight w (SimpleGraph.Walk.cons hab q) : ℝ≥0∞)) = ⊤ := by
                refine top_unique ?_
                rw [← htop]
                refine mul_le_mul_of_nonneg_left ?_ zero_le
                rw [walkWeight_cons, ENNReal.coe_add, ← add_assoc]
                exact le_self_add
              rw [htop']
              exact le_top
            · have liftO : ∀ {u z : V} (hu : u ∈ partO hSPT.isTree r t i)
                  (hz : z ∈ partO hSPT.isTree r t i) (q' : G.Walk u z),
                  (∀ s ∈ q'.support, s ∈ partO hSPT.isTree r t i) →
                  ∃ qA : (augOGraph G w hSPT.isTree r t i dApprox).Walk
                      ⟨u, Or.inl hu⟩ ⟨z, Or.inl hz⟩,
                    walkWeight (augOWeight G w hSPT.isTree r t i dApprox) qA = walkWeight w q' := by
                intro u z hu hz q' hall'
                induction q' with
                | nil => exact ⟨SimpleGraph.Walk.nil, by simp⟩
                | @cons u' v' w' huv' q'' ih' =>
                  have hv' : v' ∈ partO hSPT.isTree r t i :=
                    hall' v' (by simp [q''.start_mem_support])
                  obtain ⟨qA'', hwA''⟩ := ih' hv' hz fun s hs ↦ hall' s (by simp [hs])
                  have hadjA : (augOGraph G w hSPT.isTree r t i dApprox).Adj
                      ⟨u', Or.inl hu⟩ ⟨v', Or.inl hv'⟩ := Or.inl ⟨hu, hv', huv'⟩
                  refine ⟨SimpleGraph.Walk.cons hadjA qA'', ?_⟩
                  rw [walkWeight_cons, walkWeight_cons, hwA'',
                    augOWeight_of_ne_root G w hSPT.isTree
                      (ne_root_of_mem_partO hSPT.isTree hi hu)
                      (ne_root_of_mem_partO hSPT.isTree hi hv')]
              obtain ⟨qA, hwA⟩ := liftO hb hv q hall
              have hbn_r : b ≠ r := ne_root_of_mem_partO hSPT.isTree hi hb
              have hadj_rb : (augOGraph G w hSPT.isTree r t i dApprox).Adj
                  ⟨r, Or.inr rfl⟩ ⟨b, Or.inl hb⟩ :=
                Or.inr (Or.inl ⟨rfl, hb, hbn_r, hfin_root⟩)
              have hq_le : (walkWeight w q : ℝ≥0∞) ≤ (α : ℝ≥0∞) * (walkWeight w q : ℝ≥0∞) := by
                calc
                  (walkWeight w q : ℝ≥0∞) = 1 * (walkWeight w q : ℝ≥0∞) := (one_mul _).symm
                  _ ≤ (α : ℝ≥0∞) * (walkWeight w q : ℝ≥0∞) :=
                    mul_le_mul_of_nonneg_right hα_coe zero_le
              calc
                wdist (augOGraph G w hSPT.isTree r t i dApprox)
                    (augOWeight G w hSPT.isTree r t i dApprox) ⟨r, Or.inr rfl⟩ ⟨v, Or.inl hv⟩
                    ≤ (walkWeight (augOWeight G w hSPT.isTree r t i dApprox)
                        (SimpleGraph.Walk.cons hadj_rb qA) : ℝ≥0∞) := wdist_le _ _
                _ = augORootWeight G w hSPT.isTree r t i dApprox b + (walkWeight w q : ℝ≥0∞) := by
                      rw [walkWeight_cons, ENNReal.coe_add, hwA,
                        augOWeight_of_left_root G w hSPT.isTree rfl hbn_r,
                        ENNReal.coe_toNNReal hfin_root]
                _ ≤ (α : ℝ≥0∞) * (wdistAvoid G w xi r a + (w a b : ℝ≥0∞)) +
                      (α : ℝ≥0∞) * (walkWeight w q : ℝ≥0∞) :=
                      add_le_add hroot_le hq_le
                _ = (α : ℝ≥0∞) * (wdistAvoid G w xi r a +
                      (walkWeight w (SimpleGraph.Walk.cons hab q) : ℝ≥0∞)) := by
                      rw [← mul_add, walkWeight_cons, ENNReal.coe_add, add_assoc]
          · classical
            push Not at hall
            obtain ⟨z, hz_supp, hz_out⟩ := hall
            have hz_ne : z ≠ xi := fun h ↦ hqxi' (h ▸ hz_supp)
            have hz_UD : z ∈ partU hSPT.isTree r t i ∪ partD hSPT.isTree r t i := by
              rcases mem_partU_or_eq_or_partD_or_partO hSPT.isTree r t i z with h | h | h | h
              · exact Or.inl h
              · exact (hz_ne h).elim
              · exact Or.inr h
              · exact (hz_out h).elim
            have hdrop_xi : xi ∉ (q.dropUntil z hz_supp).support := fun h ↦
              hqxi' (SimpleGraph.Walk.support_dropUntil_subset_support q hz_supp h)
            have hdrop_len : (q.dropUntil z hz_supp).length ≤ k := by
              have hspec := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec q hz_supp)
              rw [SimpleGraph.Walk.length_append] at hspec
              simp only [SimpleGraph.Walk.length_cons] at hlen
              omega
            have htake_xi : xi ∉ (SimpleGraph.Walk.cons hab (q.takeUntil z hz_supp)).support := by
              intro hmem
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
              rcases hmem with h1 | h2
              · exact han_xi h1.symm
              · exact hqxi' (SimpleGraph.Walk.support_takeUntil_subset_support q hz_supp h2)
            have htri : wdistAvoid G w xi r z ≤ wdistAvoid G w xi r a + (w a b : ℝ≥0∞) +
                (walkWeight w (q.takeUntil z hz_supp) : ℝ≥0∞) := by
              calc
                wdistAvoid G w xi r z ≤ wdistAvoid G w xi r a + wdistAvoid G w xi a z :=
                  wdistAvoid_triangle G w xi r a z
                _ ≤ wdistAvoid G w xi r a +
                      (walkWeight w (SimpleGraph.Walk.cons hab (q.takeUntil z hz_supp)) : ℝ≥0∞) :=
                  add_le_add le_rfl (wdistAvoid_le w _ htake_xi)
                _ = wdistAvoid G w xi r a + (w a b : ℝ≥0∞) +
                      (walkWeight w (q.takeUntil z hz_supp) : ℝ≥0∞) := by simp [add_assoc]
            have hsplit : (walkWeight w (q.takeUntil z hz_supp) : ℝ≥0∞) +
                (walkWeight w (q.dropUntil z hz_supp) : ℝ≥0∞) = (walkWeight w q : ℝ≥0∞) := by
              rw [← ENNReal.coe_add, walkWeight_takeUntil_add_dropUntil]
            calc
              wdist (augOGraph G w hSPT.isTree r t i dApprox)
                  (augOWeight G w hSPT.isTree r t i dApprox) ⟨r, Or.inr rfl⟩ ⟨v, Or.inl hv⟩
                  ≤ (α : ℝ≥0∞) * (wdistAvoid G w xi r z +
                      (walkWeight w (q.dropUntil z hz_supp) : ℝ≥0∞)) :=
                    ih z hz_UD (q.dropUntil z hz_supp) hdrop_len hdrop_xi
              _ ≤ (α : ℝ≥0∞) * ((wdistAvoid G w xi r a + (w a b : ℝ≥0∞) +
                    (walkWeight w (q.takeUntil z hz_supp) : ℝ≥0∞)) +
                    (walkWeight w (q.dropUntil z hz_supp) : ℝ≥0∞)) :=
                    mul_le_mul_of_nonneg_left (add_le_add htri le_rfl) zero_le
              _ = (α : ℝ≥0∞) * (wdistAvoid G w xi r a +
                    (walkWeight w (SimpleGraph.Walk.cons hab q) : ℝ≥0∞)) := by
                    rw [add_assoc (wdistAvoid G w xi r a + _), hsplit, walkWeight_cons,
                      ENNReal.coe_add, add_assoc]
        · have hb_UD : b ∈ partU hSPT.isTree r t i ∪ partD hSPT.isTree r t i := by
            rcases mem_partU_or_eq_or_partD_or_partO hSPT.isTree r t i b with h | h | h | h
            · exact Or.inl h
            · exact (hbn_xi h).elim
            · exact Or.inr h
            · exact (hb h).elim
          have hq_len : q.length ≤ k := by
            simp only [SimpleGraph.Walk.length_cons] at hlen; omega
          have htri : wdistAvoid G w xi r b ≤ wdistAvoid G w xi r a + (w a b : ℝ≥0∞) :=
            (wdistAvoid_triangle G w xi r a b).trans
              (add_le_add le_rfl (wdistAvoid_le_of_adj w hab han_xi hbn_xi))
          calc
            wdist (augOGraph G w hSPT.isTree r t i dApprox)
                (augOWeight G w hSPT.isTree r t i dApprox) ⟨r, Or.inr rfl⟩ ⟨v, Or.inl hv⟩
                ≤ (α : ℝ≥0∞) * (wdistAvoid G w xi r b + (walkWeight w q : ℝ≥0∞)) :=
                  ih b hb_UD q hq_len hqxi'
            _ ≤ (α : ℝ≥0∞) * ((wdistAvoid G w xi r a + (w a b : ℝ≥0∞)) +
                  (walkWeight w q : ℝ≥0∞)) :=
                  mul_le_mul_of_nonneg_left (add_le_add htri le_rfl) zero_le
            _ = (α : ℝ≥0∞) * (wdistAvoid G w xi r a +
                  (walkWeight w (SimpleGraph.Walk.cons hab q) : ℝ≥0∞)) := by
                  rw [walkWeight_cons, ENNReal.coe_add, add_assoc]

/-- Explicit walk expansion from $G_r(O_i)$ into an avoiding walk in `G`: given realizing walks
for `dApprox` on $D_i$, every walk from $r$ to $v \in O_i$ in $G_r(O_i)$ expands to an avoiding
walk in $G \setminus \{x_i\}$ of weight no larger than the $G_r(O_i)$ walk weight. -/
theorem exists_expandAugOWalk [Finite V] {G T : SimpleGraph V} {w : V → V → NNReal}
    {r t : V} (hSPT : IsShortestPathTree G w r T) (hw : IsPosWeight G w)
    {i : ℕ} (hi0 : 0 < i) (hi : i ≤ (hSPT.isTree.uniquePath r t).length)
    {dApprox : V → ℝ≥0∞}
    (hD_real : ∀ u ∈ partD hSPT.isTree r t i, dApprox u ≠ ⊤ →
      ∃ p : G.Walk r u, pathVert hSPT.isTree r t i ∉ p.support ∧
        (walkWeight w p : ℝ≥0∞) ≤ dApprox u)
    {v : V} (hv : v ∈ partO hSPT.isTree r t i)
    (q : (augOGraph G w hSPT.isTree r t i dApprox).Walk ⟨r, Or.inr rfl⟩ ⟨v, Or.inl hv⟩) :
    ∃ p : G.Walk r v, pathVert hSPT.isTree r t i ∉ p.support ∧
      walkWeight w p ≤ walkWeight (augOWeight G w hSPT.isTree r t i dApprox) q := by
  classical
  let xi := pathVert hSPT.isTree r t i
  have hxi_ne_r : xi ≠ r := pathVert_ne_root_of_pos hSPT.isTree r t hi0 hi
  have hxi_not_O : xi ∉ partO hSPT.isTree r t i := fun h ↦
    ((mem_partO_iff hSPT.isTree).mp h).2.1 rfl
  have hex_root : ∀ (o : V) (ho : o ∈ partO hSPT.isTree r t i)
      (hfin : augORootWeight G w hSPT.isTree r t i dApprox o ≠ ⊤),
      ∃ p : G.Walk r o, xi ∉ p.support ∧
        (walkWeight w p : ℝ≥0∞) ≤ augORootWeight G w hSPT.isTree r t i dApprox o := by
    intro o ho hfin
    have : Fintype V := Fintype.ofFinite V
    let cost : V → ℝ≥0∞ := fun u ↦
      if u ∈ partU hSPT.isTree r t i ∧ G.Adj u o then wdist G w r u + (w u o : ℝ≥0∞)
      else if u ∈ partD hSPT.isTree r t i ∧ G.Adj u o then dApprox u + (w u o : ℝ≥0∞)
      else ⊤
    have hneV : (Finset.univ : Finset V).Nonempty := ⟨r, Finset.mem_univ r⟩
    obtain ⟨u, _, humin⟩ := (Finset.univ : Finset V).exists_min_image cost hneV
    have hcost_le : cost u ≤ augORootWeight G w hSPT.isTree r t i dApprox o := by
      unfold augORootWeight
      refine le_min ?_ ?_
      · refine le_iInf fun u' ↦ le_iInf fun hu'U ↦ le_iInf fun hu'o ↦ ?_
        have h := humin u' (Finset.mem_univ u')
        simpa [cost, hu'U, hu'o] using h
      · refine le_iInf fun u' ↦ le_iInf fun hu'D ↦ le_iInf fun hu'o ↦ ?_
        have h := humin u' (Finset.mem_univ u')
        have hu'notU : u' ∉ partU hSPT.isTree r t i := fun hU ↦
          ((mem_partU_iff hSPT.isTree).mp hU) (partD_subset_sector hSPT.isTree r t i hu'D)
        simpa [cost, hu'notU, hu'D, hu'o] using h
    have hcost_fin : cost u ≠ ⊤ := ne_top_of_le_ne_top hfin hcost_le
    dsimp only [cost] at hcost_le hcost_fin
    split_ifs at hcost_le hcost_fin with hU hD
    · let p0 := ((hSPT.isTree.uniquePath r u).mapLe hSPT.le).concat hU.2
      refine ⟨p0, ?_, ?_⟩
      · intro hmem
        rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton,
          SimpleGraph.Walk.support_mapLe_eq_support] at hmem
        rcases hmem with h1 | h2
        · exact ((mem_partU_iff hSPT.isTree).mp hU.1) h1
        · exact hxi_not_O (h2 ▸ ho)
      · have hdu : (walkWeight w (hSPT.isTree.uniquePath r u) : ℝ≥0∞) = wdist G w r u := by
          rw [← walkWeight_mapLe hSPT.le, hSPT.dist_eq u]
        calc
          (walkWeight w p0 : ℝ≥0∞) = wdist G w r u + (w u o : ℝ≥0∞) := by
            simp [p0, SimpleGraph.Walk.concat_eq_append, hdu]
          _ ≤ augORootWeight G w hSPT.isTree r t i dApprox o := hcost_le
    · have hd_fin : dApprox u ≠ ⊤ := fun htop ↦ by simp [htop] at hcost_fin
      obtain ⟨pu, hpuxi, hpuw⟩ := hD_real u hD.1 hd_fin
      refine ⟨pu.concat hD.2, ?_, ?_⟩
      · intro hmem
        rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · exact hpuxi h1
        · exact hxi_not_O (h2 ▸ ho)
      · calc
          (walkWeight w (pu.concat hD.2) : ℝ≥0∞) = (walkWeight w pu : ℝ≥0∞) + (w u o : ℝ≥0∞) := by
            simp [SimpleGraph.Walk.concat_eq_append]
          _ ≤ dApprox u + (w u o : ℝ≥0∞) := add_le_add hpuw le_rfl
          _ ≤ augORootWeight G w hSPT.isTree r t i dApprox o := hcost_le
    · exact (hcost_fin rfl).elim
  suffices ∀ (a b : OVert hSPT.isTree r t i)
      (q : (augOGraph G w hSPT.isTree r t i dApprox).Walk a b),
      ∃ p : G.Walk a.1 b.1, xi ∉ p.support ∧
        walkWeight w p ≤ walkWeight (augOWeight G w hSPT.isTree r t i dApprox) q from
    this ⟨r, Or.inr rfl⟩ ⟨v, Or.inl hv⟩ q
  intro a b q
  induction q with
  | @nil a =>
    refine ⟨SimpleGraph.Walk.nil, ?_, by simp⟩
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton]
    rcases a.2 with haO | har
    · exact fun h ↦ hxi_not_O (h ▸ haO)
    · exact fun h ↦ hxi_ne_r (h.trans har)
  | @cons a b c hab q ih =>
    obtain ⟨p', hp'xi, hp'w⟩ := ih
    have hedge : ∃ e : G.Walk a.1 b.1, xi ∉ e.support ∧
        walkWeight w e ≤ augOWeight G w hSPT.isTree r t i dApprox a b := by
      rcases hab with ⟨haO, hbO, hadj⟩ | ⟨har, hbO, hbn, hfin⟩ | ⟨hbr, haO, han, hfin⟩
      · refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, ?_, ?_⟩
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false]
          rintro (h | h)
          · exact hxi_not_O (h ▸ haO)
          · exact hxi_not_O (h ▸ hbO)
        · rw [augOWeight_of_ne_root G w hSPT.isTree
            (ne_root_of_mem_partO hSPT.isTree hi haO) (ne_root_of_mem_partO hSPT.isTree hi hbO)]
          simp
      · obtain ⟨e0, he0xi, he0w⟩ := hex_root b.1 hbO hfin
        rw [augOWeight_of_left_root G w hSPT.isTree har hbn]
        refine ⟨e0.copy har.symm rfl, by simpa using he0xi, ?_⟩
        rw [walkWeight_copy]
        exact ENNReal.coe_le_coe.mp (he0w.trans_eq (ENNReal.coe_toNNReal hfin).symm)
      · obtain ⟨e0, he0xi, he0w⟩ := hex_root a.1 haO hfin
        rw [augOWeight_of_right_root G w hSPT.isTree han hbr]
        refine ⟨e0.reverse.copy rfl hbr.symm,
          by simpa [SimpleGraph.Walk.support_reverse] using he0xi, ?_⟩
        rw [walkWeight_copy, walkWeight_reverse hw.symm]
        exact ENNReal.coe_le_coe.mp (he0w.trans_eq (ENNReal.coe_toNNReal hfin).symm)
    obtain ⟨e, hexi, hew⟩ := hedge
    refine ⟨e.append p', ?_, ?_⟩
    · intro hmem
      rcases (SimpleGraph.Walk.mem_support_append_iff e p').mp hmem with h1 | h2
      · exact hexi h1
      · exact hp'xi h2
    · rw [walkWeight_append, walkWeight_cons]
      exact add_le_add hew hp'w

/-- **Observation 3.3 (`\label{generic-t}`, `main.tex:396-403`)**: Given any $(1+\epsilon)$-approx
avoiding walk oracle on $D_i$ upon failure of $x_i$ ($1 \le i \le k$, $\epsilon \ge 0$), combining
$T_r$ on $U_i$ with shortest paths in $G_r(O_i)$ yields $(1+\epsilon)$-approximate shortest
avoiding walks from $r$ to **all** vertices $v \in V$. -/
theorem obs_generic_t [Finite V] {G T : SimpleGraph V} {w : V → V → NNReal}
    {r t : V} (hSPT : IsShortestPathTree G w r T) (hw : IsPosWeight G w)
    {i : ℕ} (hi0 : 0 < i) (hi : i ≤ (hSPT.isTree.uniquePath r t).length)
    {ε : NNReal}
    (dWalk : ∀ u ∈ partD hSPT.isTree r t i,
      wdistAvoid G w (pathVert hSPT.isTree r t i) r u ≠ ⊤ →
      {p : G.Walk r u // pathVert hSPT.isTree r t i ∉ p.support ∧
        (walkWeight w p : ℝ≥0∞) ≤
          ((1 + ε : NNReal) : ℝ≥0∞) * wdistAvoid G w (pathVert hSPT.isTree r t i) r u}) :
    ∀ v : V, wdistAvoid G w (pathVert hSPT.isTree r t i) r v ≠ ⊤ →
      ∃ p : G.Walk r v, pathVert hSPT.isTree r t i ∉ p.support ∧
        (walkWeight w p : ℝ≥0∞) ≤
          ((1 + ε : NNReal) : ℝ≥0∞) * wdistAvoid G w (pathVert hSPT.isTree r t i) r v := by
  classical
  let xi := pathVert hSPT.isTree r t i
  let α : NNReal := 1 + ε
  have hα : 1 ≤ α := le_self_add
  have hα_coe : (1 : ℝ≥0∞) ≤ (α : ℝ≥0∞) := by exact_mod_cast hα
  let dApprox : V → ℝ≥0∞ := fun u ↦
    if hu : u ∈ partD hSPT.isTree r t i then
      if hfin : wdistAvoid G w xi r u ≠ ⊤ then (walkWeight w (dWalk u hu hfin).1 : ℝ≥0∞) else ⊤
    else ⊤
  have hD_lo : ∀ u ∈ partD hSPT.isTree r t i, wdistAvoid G w xi r u ≤ dApprox u := by
    intro u hu
    simp only [dApprox, hu, ↓reduceDIte]
    split_ifs with hfin
    · exact wdistAvoid_le w (dWalk u hu hfin).1 (dWalk u hu hfin).2.1
    · exact le_top
  have hD_hi : ∀ u ∈ partD hSPT.isTree r t i,
      dApprox u ≤ (α : ℝ≥0∞) * wdistAvoid G w xi r u := by
    intro u hu
    simp only [dApprox, hu, ↓reduceDIte]
    split_ifs with hfin
    · exact (dWalk u hu hfin).2.2
    · push Not at hfin
      rw [hfin, ENNReal.mul_top (ne_of_gt (lt_of_lt_of_le zero_lt_one hα_coe))]
  have hD_real : ∀ u ∈ partD hSPT.isTree r t i, dApprox u ≠ ⊤ →
      ∃ p : G.Walk r u, xi ∉ p.support ∧ (walkWeight w p : ℝ≥0∞) ≤ dApprox u := by
    intro u hu hd
    simp only [dApprox, hu, ↓reduceDIte] at hd ⊢
    split_ifs at hd ⊢ with hfin
    · exact ⟨(dWalk u hu hfin).1, (dWalk u hu hfin).2.1, le_rfl⟩
    · exact (hd rfl).elim
  intro v hv_fin
  rcases mem_partU_or_eq_or_partD_or_partO hSPT.isTree r t i v with hvU | rfl | hvD | hvO
  · refine ⟨(hSPT.isTree.uniquePath r v).mapLe hSPT.le, ?_, ?_⟩
    · rw [SimpleGraph.Walk.support_mapLe_eq_support]
      exact (mem_partU_iff hSPT.isTree).mp hvU
    · rw [hSPT.dist_eq v,
        ← hSPT.wdistAvoid_eq_of_not_isAncestor ((mem_partU_iff hSPT.isTree).mp hvU)]
      calc
        wdistAvoid G w xi r v = 1 * wdistAvoid G w xi r v := (one_mul _).symm
        _ ≤ (α : ℝ≥0∞) * wdistAvoid G w xi r v :=
          mul_le_mul_of_nonneg_right hα_coe zero_le
  · exact (hv_fin (wdistAvoid_eq_top_right G w xi r)).elim
  · exact ⟨(dWalk v hvD hv_fin).1, (dWalk v hvD hv_fin).2.1, (dWalk v hvD hv_fin).2.2⟩
  · have hO := lemma_O_i hSPT hw hi0 hi hα hD_lo hD_hi hvO
    have hr_O : (augOGraph G w hSPT.isTree r t i dApprox).Reachable ⟨r, Or.inr rfl⟩ ⟨v, Or.inl hvO⟩
      := (wdist_ne_top_iff _).mp
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hv_fin) hO.2)
    obtain ⟨q, hq⟩ := exists_path_walkWeight_eq_wdist _ hr_O
    obtain ⟨p, hpxi, hpw⟩ := exists_expandAugOWalk hSPT hw hi0 hi hD_real hvO q.1
    exact ⟨p, hpxi, (ENNReal.coe_le_coe.mpr hpw).trans (hq.trans_le hO.2)⟩

/-- Exactness of $T_r(O_i)$ (`main.tex:344-348`): setting `dApprox = fun _ ↦ ⊤` (keeping only
$U_i$-edges from $r$), distances in `augOGraph` equal `wdistInduced G w (U_i ∪ O_i) r v`. -/
theorem wdist_augOGraph_U_only_eq {G T : SimpleGraph V} {w : V → V → NNReal}
    {r t : V} (hSPT : IsShortestPathTree G w r T) (hw : IsPosWeight G w)
    {i : ℕ} (hi0 : 0 < i) (hi : i ≤ (hSPT.isTree.uniquePath r t).length)
    {v : V} (hv : v ∈ partO hSPT.isTree r t i) :
    wdist (augOGraph G w hSPT.isTree r t i (fun _ ↦ ⊤))
      (augOWeight G w hSPT.isTree r t i (fun _ ↦ ⊤)) ⟨r, Or.inr rfl⟩ ⟨v, Or.inl hv⟩ =
      wdistInduced G w (partU hSPT.isTree r t i ∪ partO hSPT.isTree r t i) r v := by
  let xi := pathVert hSPT.isTree r t i
  let UO := partU hSPT.isTree r t i ∪ partO hSPT.isTree r t i
  have hxi_ne_r : xi ≠ r := pathVert_ne_root_of_pos hSPT.isTree r t hi0 hi
  have htop_min : ∀ o : V, augORootWeight G w hSPT.isTree r t i (fun _ ↦ ⊤) o =
      ⨅ (u : V) (_ : u ∈ partU hSPT.isTree r t i) (_ : G.Adj u o),
        wdist G w r u + (w u o : ℝ≥0∞) := by
    intro o
    unfold augORootWeight
    have hD_top : (⨅ (u : V) (_ : u ∈ partD hSPT.isTree r t i) (_ : G.Adj u o),
        (⊤ : ℝ≥0∞) + (w u o : ℝ≥0∞)) = ⊤ := by simp
    rw [hD_top, min_top_right]
  refine le_antisymm ?_ ?_
  · refine le_wdistInduced fun p hp ↦ ?_
    suffices ∀ (k : ℕ) (a : V) (ha : a ∈ partU hSPT.isTree r t i) (q : G.Walk a v),
        q.length ≤ k → (∀ s ∈ q.support, s ∈ UO) →
        wdist (augOGraph G w hSPT.isTree r t i (fun _ ↦ ⊤))
          (augOWeight G w hSPT.isTree r t i (fun _ ↦ ⊤)) ⟨r, Or.inr rfl⟩ ⟨v, Or.inl hv⟩ ≤
          wdist G w r a + (walkWeight w q : ℝ≥0∞) by
      have h0 := this p.length r
        ((mem_partU_iff hSPT.isTree).mpr (not_mem_sector_root hSPT.isTree hxi_ne_r)) p le_rfl hp
      simpa using h0
    intro k
    induction k with
    | zero =>
      intro a ha q hlen _
      cases q with
      | nil =>
        exact (((mem_partU_iff hSPT.isTree).mp ha) ((mem_partO_iff hSPT.isTree).mp hv).1).elim
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro a ha q hlen hqUO
      cases q with
      | nil =>
        exact (((mem_partU_iff hSPT.isTree).mp ha) ((mem_partO_iff hSPT.isTree).mp hv).1).elim
      | @cons _ b _ hab q =>
        have hqUO' : ∀ s ∈ q.support, s ∈ UO := fun s hs ↦ hqUO s (by simp [hs])
        by_cases hb : b ∈ partO hSPT.isTree r t i
        · by_cases hall : ∀ s ∈ q.support, s ∈ partO hSPT.isTree r t i
          · have hroot_le : augORootWeight G w hSPT.isTree r t i (fun _ ↦ ⊤) b ≤
                wdist G w r a + (w a b : ℝ≥0∞) := by
              rw [htop_min]
              exact iInf₂_le_of_le a ha (iInf_le _ hab)
            have hfin_root : augORootWeight G w hSPT.isTree r t i (fun _ ↦ ⊤) b ≠ ⊤ :=
              ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
                ⟨(wdist_ne_top_iff w).mpr ((hSPT.isTree.connected r a).mono hSPT.le),
                  ENNReal.coe_ne_top⟩) hroot_le
            have liftO : ∀ {u z : V} (hu : u ∈ partO hSPT.isTree r t i)
                (hz : z ∈ partO hSPT.isTree r t i) (q' : G.Walk u z),
                (∀ s ∈ q'.support, s ∈ partO hSPT.isTree r t i) →
                ∃ qA : (augOGraph G w hSPT.isTree r t i (fun _ ↦ ⊤)).Walk
                    ⟨u, Or.inl hu⟩ ⟨z, Or.inl hz⟩,
                  walkWeight (augOWeight G w hSPT.isTree r t i (fun _ ↦ ⊤)) qA =
                    walkWeight w q' := by
              intro u z hu hz q' hall'
              induction q' with
              | nil => exact ⟨SimpleGraph.Walk.nil, by simp⟩
              | @cons u' v' w' huv' q'' ih' =>
                have hv' : v' ∈ partO hSPT.isTree r t i :=
                  hall' v' (by simp [q''.start_mem_support])
                obtain ⟨qA'', hwA''⟩ := ih' hv' hz fun s hs ↦ hall' s (by simp [hs])
                have hadjA : (augOGraph G w hSPT.isTree r t i (fun _ ↦ ⊤)).Adj
                    ⟨u', Or.inl hu⟩ ⟨v', Or.inl hv'⟩ := Or.inl ⟨hu, hv', huv'⟩
                refine ⟨SimpleGraph.Walk.cons hadjA qA'', ?_⟩
                rw [walkWeight_cons, walkWeight_cons, hwA'',
                  augOWeight_of_ne_root G w hSPT.isTree
                    (ne_root_of_mem_partO hSPT.isTree hi hu)
                    (ne_root_of_mem_partO hSPT.isTree hi hv')]
            obtain ⟨qA, hwA⟩ := liftO hb hv q hall
            have hbn_r : b ≠ r := ne_root_of_mem_partO hSPT.isTree hi hb
            have hadj_rb : (augOGraph G w hSPT.isTree r t i (fun _ ↦ ⊤)).Adj
                ⟨r, Or.inr rfl⟩ ⟨b, Or.inl hb⟩ :=
              Or.inr (Or.inl ⟨rfl, hb, hbn_r, hfin_root⟩)
            calc
              wdist (augOGraph G w hSPT.isTree r t i (fun _ ↦ ⊤))
                  (augOWeight G w hSPT.isTree r t i (fun _ ↦ ⊤)) ⟨r, Or.inr rfl⟩ ⟨v, Or.inl hv⟩
                  ≤ (walkWeight (augOWeight G w hSPT.isTree r t i (fun _ ↦ ⊤))
                      (SimpleGraph.Walk.cons hadj_rb qA) : ℝ≥0∞) := wdist_le _ _
              _ = augORootWeight G w hSPT.isTree r t i (fun _ ↦ ⊤) b + (walkWeight w q : ℝ≥0∞) := by
                    rw [walkWeight_cons, ENNReal.coe_add, hwA,
                      augOWeight_of_left_root G w hSPT.isTree rfl hbn_r,
                      ENNReal.coe_toNNReal hfin_root]
              _ ≤ (wdist G w r a + (w a b : ℝ≥0∞)) + (walkWeight w q : ℝ≥0∞) :=
                    add_le_add hroot_le le_rfl
              _ = wdist G w r a + (walkWeight w (SimpleGraph.Walk.cons hab q) : ℝ≥0∞) := by
                    rw [walkWeight_cons, ENNReal.coe_add, add_assoc]
          · classical
            push Not at hall
            obtain ⟨z, hz_supp, hz_notO⟩ := hall
            have hzU : z ∈ partU hSPT.isTree r t i := by
              rcases hqUO' z hz_supp with hU | hO
              · exact hU
              · exact (hz_notO hO).elim
            have hdrop_len : (q.dropUntil z hz_supp).length ≤ k := by
              have hspec := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec q hz_supp)
              rw [SimpleGraph.Walk.length_append] at hspec
              simp only [SimpleGraph.Walk.length_cons] at hlen; omega
            have hdrop_UO : ∀ s ∈ (q.dropUntil z hz_supp).support, s ∈ UO := fun s hs ↦
              hqUO' s (SimpleGraph.Walk.support_dropUntil_subset_support q hz_supp hs)
            have htri : wdist G w r z ≤ wdist G w r a + (w a b : ℝ≥0∞) +
                (walkWeight w (q.takeUntil z hz_supp) : ℝ≥0∞) := by
              calc
                wdist G w r z ≤ wdist G w r a + wdist G w a z := wdist_triangle G w r a z
                _ ≤ wdist G w r a +
                      (walkWeight w (SimpleGraph.Walk.cons hab (q.takeUntil z hz_supp)) : ℝ≥0∞) :=
                    add_le_add le_rfl (wdist_le w _)
                _ = wdist G w r a + (w a b : ℝ≥0∞) +
                      (walkWeight w (q.takeUntil z hz_supp) : ℝ≥0∞) := by simp [add_assoc]
            have hsplit : (walkWeight w (q.takeUntil z hz_supp) : ℝ≥0∞) +
                (walkWeight w (q.dropUntil z hz_supp) : ℝ≥0∞) = (walkWeight w q : ℝ≥0∞) := by
              rw [← ENNReal.coe_add, walkWeight_takeUntil_add_dropUntil]
            calc
              wdist (augOGraph G w hSPT.isTree r t i (fun _ ↦ ⊤))
                  (augOWeight G w hSPT.isTree r t i (fun _ ↦ ⊤)) ⟨r, Or.inr rfl⟩ ⟨v, Or.inl hv⟩
                  ≤ wdist G w r z + (walkWeight w (q.dropUntil z hz_supp) : ℝ≥0∞) :=
                    ih z hzU (q.dropUntil z hz_supp) hdrop_len hdrop_UO
              _ ≤ (wdist G w r a + (w a b : ℝ≥0∞) +
                    (walkWeight w (q.takeUntil z hz_supp) : ℝ≥0∞)) +
                    (walkWeight w (q.dropUntil z hz_supp) : ℝ≥0∞) := add_le_add htri le_rfl
              _ = wdist G w r a + (walkWeight w (SimpleGraph.Walk.cons hab q) : ℝ≥0∞) := by
                    rw [add_assoc (wdist G w r a + _), hsplit, walkWeight_cons, ENNReal.coe_add,
                      add_assoc]
        · have hbU : b ∈ partU hSPT.isTree r t i := by
            rcases hqUO' b q.start_mem_support with hU | hO
            · exact hU
            · exact (hb hO).elim
          have hq_len : q.length ≤ k := by simp only [SimpleGraph.Walk.length_cons] at hlen; omega
          have htri : wdist G w r b ≤ wdist G w r a + (w a b : ℝ≥0∞) :=
            (wdist_triangle G w r a b).trans (add_le_add le_rfl (wdist_le_of_adj w hab))
          calc
            wdist (augOGraph G w hSPT.isTree r t i (fun _ ↦ ⊤))
                (augOWeight G w hSPT.isTree r t i (fun _ ↦ ⊤)) ⟨r, Or.inr rfl⟩ ⟨v, Or.inl hv⟩
                ≤ wdist G w r b + (walkWeight w q : ℝ≥0∞) := ih b hbU q hq_len hqUO'
            _ ≤ (wdist G w r a + (w a b : ℝ≥0∞)) + (walkWeight w q : ℝ≥0∞) := add_le_add htri le_rfl
            _ = wdist G w r a + (walkWeight w (SimpleGraph.Walk.cons hab q) : ℝ≥0∞) := by
                  rw [walkWeight_cons, ENNReal.coe_add, add_assoc]
  · refine le_wdist fun q ↦ ?_
    suffices ∀ (a b : OVert hSPT.isTree r t i)
        (q : (augOGraph G w hSPT.isTree r t i (fun _ ↦ ⊤)).Walk a b),
        wdistInduced G w UO a.1 b.1 ≤
          (walkWeight (augOWeight G w hSPT.isTree r t i (fun _ ↦ ⊤)) q : ℝ≥0∞) from
      this ⟨r, Or.inr rfl⟩ ⟨v, Or.inl hv⟩ q
    intro a b q
    induction q with
    | @nil a =>
      have haUO : a.1 ∈ UO := by
        rcases a.2 with haO | har
        · exact Or.inr haO
        · exact Or.inl ((mem_partU_iff hSPT.isTree).mpr
            (har.symm ▸ not_mem_sector_root hSPT.isTree hxi_ne_r))
      have h0 : wdistInduced G w UO a.1 a.1 ≤ (walkWeight w (SimpleGraph.Walk.nil : G.Walk a.1 a.1)
          : ℝ≥0∞) :=
        wdistInduced_le w (S := UO) SimpleGraph.Walk.nil (fun s hs ↦ by
          rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hs
          exact hs ▸ haUO)
      simpa using h0
    | @cons a b c hab q ih =>
      refine (wdistInduced_triangle G w UO a.1 b.1 c.1).trans ?_
      rw [walkWeight_cons, ENNReal.coe_add]
      refine add_le_add ?_ ih
      rcases hab with ⟨haO, hbO, hadj⟩ | ⟨har, hbO, hbn, hfin⟩ | ⟨hbr, haO, han, hfin⟩
      · rw [augOWeight_of_ne_root G w hSPT.isTree
          (ne_root_of_mem_partO hSPT.isTree hi haO) (ne_root_of_mem_partO hSPT.isTree hi hbO)]
        have hstep := wdistInduced_le w (S := UO) (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
          (fun s hs ↦ by
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl
            · exact Or.inr haO
            · exact Or.inr hbO)
        simpa using hstep
      · rw [augOWeight_of_left_root G w hSPT.isTree har hbn, ENNReal.coe_toNNReal hfin, har,
          htop_min]
        refine le_iInf fun u ↦ le_iInf fun huU ↦ le_iInf fun huo ↦ ?_
        have hp_UO : ∀ s ∈ ((hSPT.isTree.uniquePath r u).mapLe hSPT.le).support, s ∈ UO := by
          intro s hs
          rw [SimpleGraph.Walk.support_mapLe_eq_support] at hs
          exact Or.inl ((mem_partU_iff hSPT.isTree).mpr
            (fun hxs ↦ ((mem_partU_iff hSPT.isTree).mp huU) (hSPT.isTree.isAncestor_trans hxs hs)))
        have hdu : (walkWeight w (hSPT.isTree.uniquePath r u) : ℝ≥0∞) = wdist G w r u := by
          rw [← walkWeight_mapLe hSPT.le, hSPT.dist_eq u]
        have hstep := wdistInduced_le w (S := UO)
          (((hSPT.isTree.uniquePath r u).mapLe hSPT.le).concat huo)
          (fun s hs ↦ by
            rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hs
            rcases hs with h1 | rfl
            · exact hp_UO s h1
            · exact Or.inr hbO)
        simpa [SimpleGraph.Walk.concat_eq_append, hdu] using hstep
      · rw [augOWeight_of_right_root G w hSPT.isTree han hbr, ENNReal.coe_toNNReal hfin, hbr,
          htop_min]
        refine le_iInf fun u ↦ le_iInf fun huU ↦ le_iInf fun huo ↦ ?_
        have hp_UO : ∀ s ∈ ((hSPT.isTree.uniquePath r u).mapLe hSPT.le).support, s ∈ UO := by
          intro s hs
          rw [SimpleGraph.Walk.support_mapLe_eq_support] at hs
          exact Or.inl ((mem_partU_iff hSPT.isTree).mpr
            (fun hxs ↦ ((mem_partU_iff hSPT.isTree).mp huU) (hSPT.isTree.isAncestor_trans hxs hs)))
        have hdu : (walkWeight w (hSPT.isTree.uniquePath r u) : ℝ≥0∞) = wdist G w r u := by
          rw [← walkWeight_mapLe hSPT.le, hSPT.dist_eq u]
        have hstep := wdistInduced_le w (S := UO)
          (SimpleGraph.Walk.cons huo.symm ((hSPT.isTree.uniquePath r u).mapLe hSPT.le).reverse)
          (fun s hs ↦ by
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hs
            rcases hs with rfl | h2
            · exact Or.inr haO
            · exact hp_UO s (by simpa [SimpleGraph.Walk.support_reverse] using h2))
        simpa [walkWeight_reverse hw.symm, hw.symm a.1 u, hdu, add_comm] using hstep

end SubproblemO

/-! ### Concrete $O(n)$-Space Data Structure and Theorem 3.4 -/

section PathOracleSection

variable {V : Type*}

/-- Concrete data structure for Theorem 3.4 (`\label{path-theorem}`, `main.tex:422-428`):
stores the shortest-path tree $T_r$, path vertex indices along $\mathbf{P}(r, t)$, the optimal
crossing edges $(y_i, z_i)$ (Lemma 3.1), the induced $O_i$-trees $T_r(O_i)$, and the shortest-path
trees of $G_r(O_i)$ (Lemma 3.2) together with their expansion walks. -/
structure PathOracle [Fintype V] (G : SimpleGraph V) (w : V → V → NNReal)
    (r t : V) (T : SimpleGraph V) (hSPT : IsShortestPathTree G w r T) where
  /-- Length $k = \mathrm{dist}_{T_r}(r, t)$ of the path $\mathbf{P}(r, t)$. -/
  pathLen : ℕ
  /-- `pathLen` equals the length of `uniquePath r t`. -/
  pathLen_eq : pathLen = (hSPT.isTree.uniquePath r t).length
  /-- Stored shortest avoiding walk $\mathbf{P}(r, x_{i+1}, x_i)$ encoded via crossing edge
  $(y_i, z_i)$ and $T_r(O_i)$ for each $1 \le i < k$. -/
  nextWalk : ∀ i : Fin pathLen,
    Option {p : G.Walk r (pathVert hSPT.isTree r t (i.1 + 1)) //
      pathVert hSPT.isTree r t i.1 ∉ p.support}
  /-- Stored 3-approximate avoiding walk to each $v \in O_i$ retrieved from $G_r(O_i)$'s
  shortest-path tree for each $1 \le i \le k$. -/
  oWalk : ∀ (i : Fin (pathLen + 1)) (v : V), v ∈ partO hSPT.isTree r t i.1 →
    Option {p : G.Walk r v // pathVert hSPT.isTree r t i.1 ∉ p.support}
  /-- Word count of stored tree/LCA/index arrays ($4n$), crossing edges ($2(k+1)$), and
  $T_r(O_i)$ + $G_r(O_i)$ parent/witness pointers ($4 \sum_i |O_i|$). -/
  spaceWords : ℕ :=
    4 * Fintype.card V + 2 * (pathLen + 1) +
      4 * ∑ i : Fin ((hSPT.isTree.uniquePath r t).length + 1), (partO hSPT.isTree r t i.1).ncard
  /-- Preprocessing operation count for scanning edges and running Dijkstra on each $G_r(O_i)$
  and $T_r(O_i)$. -/
  preprocessWork : ℕ :=
    G.edgeSet.ncard +
      ∑ i : Fin ((hSPT.isTree.uniquePath r t).length + 1),
        ((incidentEdges G (partO hSPT.isTree r t i.1)).ncard +
          (partO hSPT.isTree r t i.1).ncard * (Nat.log 2 (Fintype.card V) + 1)) +
      Fintype.card V * (Nat.log 2 (Fintype.card V) + 1)
  /-- `spaceWords` equals the exact concrete table-size formula. -/
  spaceWords_eq : spaceWords =
    4 * Fintype.card V + 2 * (pathLen + 1) +
      4 * ∑ i : Fin ((hSPT.isTree.uniquePath r t).length + 1), (partO hSPT.isTree r t i.1).ncard
  /-- `preprocessWork` equals the exact concrete work-sum formula. -/
  preprocessWork_eq : preprocessWork =
    G.edgeSet.ncard +
      ∑ i : Fin ((hSPT.isTree.uniquePath r t).length + 1),
        ((incidentEdges G (partO hSPT.isTree r t i.1)).ncard +
          (partO hSPT.isTree r t i.1).ncard * (Nat.log 2 (Fintype.card V) + 1)) +
      Fintype.card V * (Nat.log 2 (Fintype.card V) + 1)

/-- Query answering algorithm of Section 3.1 (`main.tex:412-421`): given target `v` and failed
vertex `x = x_i` on $\mathbf{P}(r, t)$, inspects `lca hT r v x` to classify `v` into $U_i$,
$D_i$, or $O_i$ and returns the corresponding avoiding walk from `r` to `v`. -/
noncomputable def PathOracle.queryWalk [Fintype V] {G : SimpleGraph V} {w : V → V → NNReal}
    {r t : V} {T : SimpleGraph V} {hSPT : IsShortestPathTree G w r T}
    (O : PathOracle G w r t T hSPT) (v : V) (i : Fin (O.pathLen + 1)) :
    Option (G.Walk r v) := by
  classical
  let xi := pathVert hSPT.isTree r t i.1
  exact
    if i.1 = 0 then none
    else if lca hSPT.isTree r v xi ≠ xi then
      some ((hSPT.isTree.uniquePath r v).mapLe hSPT.le)
    else if v = xi then none
    else if v ∈ partD hSPT.isTree r t i.1 then
      if hlt : i.1 < O.pathLen then
        match O.nextWalk ⟨i.1, hlt⟩ with
        | none => none
        | some ⟨p, _⟩ =>
          some (p.append
            ((hSPT.isTree.uniquePath (pathVert hSPT.isTree r t (i.1 + 1)) v).mapLe hSPT.le))
      else none
    else
      if ho : v ∈ partO hSPT.isTree r t i.1 then
        (O.oWalk i v ho).map Subtype.val
      else none

/-- **Theorem 3.4 (`\label{path-theorem}`, `main.tex:422-428`)**: An undirected weighted graph
$G = (V, E)$, a source $r \in V$, and a shortest path $\mathbf{P}(r, t) \in T_r$ can be processed
in $O(m + n\log n)$ work to build a concrete data structure of $O(n)$ space (`≤ 10n` words) that
reports a 3-approximate shortest path from $r$ to any $v \in V$ avoiding any failed vertex
$x_i \in \mathbf{P}(r, t)$. -/
theorem theorem_path [Fintype V] {G T : SimpleGraph V} {w : V → V → NNReal}
    {r t : V} (hSPT : IsShortestPathTree G w r T) (hw : IsPosWeight G w) :
    ∃ O : PathOracle G w r t T hSPT,
      O.spaceWords ≤ 10 * Fintype.card V ∧
      O.preprocessWork ≤
        3 * G.edgeSet.ncard + 2 * Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) ∧
      ∀ (v : V) (i : Fin (O.pathLen + 1)),
        (O.queryWalk v i = none ↔ wdistAvoid G w (pathVert hSPT.isTree r t i.1) r v = ⊤) ∧
        (∀ p : G.Walk r v, O.queryWalk v i = some p →
          pathVert hSPT.isTree r t i.1 ∉ p.support ∧
          (walkWeight w p : ℝ≥0∞) ≤ 3 * wdistAvoid G w (pathVert hSPT.isTree r t i.1) r v) := by
  classical
  let k := (hSPT.isTree.uniquePath r t).length
  -- Step 1: Build optimal avoiding walk `P(r, x_{i+1}, x_i)` via Lemma 3.1 for each `1 ≤ i < k`.
  let nextW : ∀ i : Fin k,
      Option {p : G.Walk r (pathVert hSPT.isTree r t (i.1 + 1)) //
        pathVert hSPT.isTree r t i.1 ∉ p.support} := fun i ↦
    if hi0 : 0 < i.1 then
      if hfin : wdistAvoid G w (pathVert hSPT.isTree r t i.1) r
          (pathVert hSPT.isTree r t (i.1 + 1)) ≠ ⊤ then
        let h := lemma_obs_2 hSPT hw hi0 i.2 hfin
        let y := Classical.choose h
        let h1 := Classical.choose_spec h
        let z := Classical.choose h1
        let h2 := Classical.choose_spec h1
        let hy := Classical.choose h2
        let h3 := Classical.choose_spec h2
        let hz := Classical.choose h3
        let h4 := Classical.choose_spec h3
        let hyz := Classical.choose h4
        let h5 := Classical.choose_spec h4
        let P₁ := Classical.choose h5
        let h6 := Classical.choose_spec h5
        let P₂ := (hSPT.isTree.uniquePath z (pathVert hSPT.isTree r t (i.1 + 1))).mapLe hSPT.le
        some ⟨P₁.append (SimpleGraph.Walk.cons hyz P₂), h6.2.2.2.1⟩
      else none
    else none
  have hnextW_spec : ∀ (i : Fin k) (hi0 : 0 < i.1),
      (nextW i = none ↔
        wdistAvoid G w (pathVert hSPT.isTree r t i.1) r
          (pathVert hSPT.isTree r t (i.1 + 1)) = ⊤) ∧
      (∀ p hp, nextW i = some ⟨p, hp⟩ →
        (walkWeight w p : ℝ≥0∞) =
          wdistAvoid G w (pathVert hSPT.isTree r t i.1) r
            (pathVert hSPT.isTree r t (i.1 + 1))) := by
    intro i hi0
    simp only [nextW, hi0, ↓reduceDIte]
    split_ifs with hfin
    · refine ⟨by simp [hfin], fun p hp hsome ↦ ?_⟩
      have hpeq : p = _ := congrArg Subtype.val (Option.some.inj hsome).symm
      rw [hpeq]
      exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (lemma_obs_2 hSPT hw hi0 i.2 hfin))))))).2.2.2.2
    · push Not at hfin
      exact ⟨by simp [hfin], fun _ _ h ↦ by simp at h⟩
  -- Step 2: Build 3-approximate avoiding walk on `O_i` via Observation 3.3 / Lemma 3.2.
  have hdWalk : ∀ (i : Fin (k + 1)) (hi0 : 0 < i.1) (u : V),
      u ∈ partD hSPT.isTree r t i.1 →
      wdistAvoid G w (pathVert hSPT.isTree r t i.1) r u ≠ ⊤ →
      {p : G.Walk r u // pathVert hSPT.isTree r t i.1 ∉ p.support ∧
        (walkWeight w p : ℝ≥0∞) ≤
          ((1 + (2 : NNReal) : NNReal) : ℝ≥0∞) * wdistAvoid G w (pathVert hSPT.isTree r t i.1) r u}
      := by
    intro i hi0 u hu hfin_u
    have hilt : i.1 < k := lt_length_of_mem_partD hSPT.isTree hu
    have hfin_next : wdistAvoid G w (pathVert hSPT.isTree r t i.1) r
        (pathVert hSPT.isTree r t (i.1 + 1)) ≠ ⊤ :=
      (wdistAvoid_partD_ne_top_iff hSPT hw hilt hu).mp hfin_u
    have hsome : nextW ⟨i.1, hilt⟩ ≠ none := by
      rw [ne_eq, (hnextW_spec ⟨i.1, hilt⟩ hi0).1]
      exact hfin_next
    let qsub := Option.get (nextW ⟨i.1, hilt⟩) (Option.isSome_iff_ne_none.mpr hsome)
    have hq_eq : nextW ⟨i.1, hilt⟩ = some qsub := (Option.some_get _).symm
    have hq_wt : (walkWeight w qsub.1 : ℝ≥0∞) =
        wdistAvoid G w (pathVert hSPT.isTree r t i.1) r (pathVert hSPT.isTree r t (i.1 + 1)) :=
      (hnextW_spec ⟨i.1, hilt⟩ hi0).2 qsub.1 qsub.2 hq_eq
    have hu_sec : u ∈ hSPT.isTree.sector r (pathVert hSPT.isTree r t (i.1 + 1)) :=
      (mem_partD_iff hSPT.isTree hilt).mp hu
    let tail := (hSPT.isTree.uniquePath (pathVert hSPT.isTree r t (i.1 + 1)) u).mapLe hSPT.le
    have htail_avoid : pathVert hSPT.isTree r t i.1 ∉ tail.support := by
      rw [SimpleGraph.Walk.support_mapLe_eq_support]
      intro hmem
      have hsec := mem_sector_of_mem_uniquePath hSPT.isTree hu_sec hmem
      exact pathVert_not_mem_partD hSPT.isTree r t i.1 ((mem_partD_iff hSPT.isTree hilt).mpr hsec)
    refine ⟨qsub.1.append tail, ?_, ?_⟩
    · intro hmem
      rcases (SimpleGraph.Walk.mem_support_append_iff qsub.1 tail).mp hmem with h1 | h2
      · exact qsub.2 h1
      · exact htail_avoid h2
    · have h3 : ((1 + (2 : NNReal) : NNReal) : ℝ≥0∞) = 3 := by norm_num
      rw [h3, walkWeight_append, ENNReal.coe_add, hq_wt, (hSPT.dist_eq_of_isAncestor hu_sec).1]
      exact three_approx_partD hSPT hw hilt hu
  let oW : ∀ (i : Fin (k + 1)) (v : V), v ∈ partO hSPT.isTree r t i.1 →
      Option {p : G.Walk r v // pathVert hSPT.isTree r t i.1 ∉ p.support} := fun i v _ ↦
    if hi0 : 0 < i.1 then
      if hfin : wdistAvoid G w (pathVert hSPT.isTree r t i.1) r v ≠ ⊤ then
        let h := obs_generic_t hSPT hw hi0 (Nat.le_of_lt_succ i.2) (ε := 2) (hdWalk i hi0) v hfin
        some ⟨Classical.choose h, (Classical.choose_spec h).1⟩
      else none
    else none
  -- Step 3: Assemble the concrete `PathOracle`.
  let O : PathOracle G w r t T hSPT :=
    { pathLen := k
      pathLen_eq := rfl
      nextWalk := nextW
      oWalk := oW
      spaceWords_eq := rfl
      preprocessWork_eq := rfl }
  refine ⟨O, ?_, ?_, ?_⟩
  · -- Space bound: `4n + 2(k + 1) + 4 ∑ |O_i| ≤ 10n`.
    rw [O.spaceWords_eq]
    have hk_le : k + 1 ≤ Fintype.card V := by
      have hnd := (hSPT.isTree.uniquePath_isPath r t).support_nodup
      have hlen : (hSPT.isTree.uniquePath r t).support.length ≤ Fintype.card V := hnd.length_le_card
      rw [SimpleGraph.Walk.length_support] at hlen
      exact hlen
    have hO_sum := sum_ncard_partO_le hSPT.isTree r t
    dsimp only [O]
    omega
  · -- Preprocessing work bound: `m + ∑(|E(O_i)| + |O_i|(log n + 1)) + n(log n + 1)`.
    rw [O.preprocessWork_eq]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have hE_sum := sum_ncard_incidentEdges_partO_le G hSPT.isTree r t
    have hO_sum := sum_ncard_partO_le hSPT.isTree r t
    have hmul : (∑ i : Fin ((hSPT.isTree.uniquePath r t).length + 1),
        (partO hSPT.isTree r t i.1).ncard) * (Nat.log 2 (Fintype.card V) + 1) ≤
        Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) :=
      Nat.mul_le_mul_right _ hO_sum
    rw [two_mul (Fintype.card V), add_mul]
    omega
  · -- Query correctness for every `v` and every `i : Fin (k + 1)`.
    intro v i
    unfold PathOracle.queryWalk
    dsimp only [O]
    split_ifs with hi0 hlca hvx hvD hilt hvO
    · simp only [hi0, pathVert_zero, wdistAvoid_eq_top_left]
      simp
    · have hnot_anc : ¬ hSPT.isTree.IsAncestor r (pathVert hSPT.isTree r t i.1) v := fun h ↦
        hlca ((lca_eq_right_iff hSPT.isTree).mpr h)
      have hfin : wdistAvoid G w (pathVert hSPT.isTree r t i.1) r v ≠ ⊤ := by
        rw [hSPT.wdistAvoid_eq_of_not_isAncestor hnot_anc]
        exact (wdist_ne_top_iff w).mpr ((hSPT.isTree.connected r v).mono hSPT.le)
      refine ⟨by simp [hfin], fun p hp ↦ ?_⟩
      obtain rfl := Option.some.inj hp
      refine ⟨by rw [SimpleGraph.Walk.support_mapLe_eq_support]; exact hnot_anc, ?_⟩
      rw [hSPT.dist_eq v, ← hSPT.wdistAvoid_eq_of_not_isAncestor hnot_anc]
      calc
        wdistAvoid G w (pathVert hSPT.isTree r t i.1) r v
            = 1 * wdistAvoid G w (pathVert hSPT.isTree r t i.1) r v := (one_mul _).symm
        _ ≤ 3 * wdistAvoid G w (pathVert hSPT.isTree r t i.1) r v :=
          mul_le_mul_of_nonneg_right (by norm_num) zero_le
    · simp only [hvx, wdistAvoid_eq_top_right]
      simp
    · have hi0_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
      have hspec := hnextW_spec ⟨i.1, hilt⟩ hi0_pos
      cases hnw : nextW ⟨i.1, hilt⟩ with
      | none =>
        have htop_next : wdistAvoid G w (pathVert hSPT.isTree r t i.1) r
            (pathVert hSPT.isTree r t (i.1 + 1)) = ⊤ := hspec.1.mp hnw
        have htop_v : wdistAvoid G w (pathVert hSPT.isTree r t i.1) r v = ⊤ := by
          by_contra hfin_v
          exact ((wdistAvoid_partD_ne_top_iff hSPT hw hilt hvD).mp hfin_v) htop_next
        simp [htop_v]
      | some qsub =>
        rcases qsub with ⟨q, hq_avoid⟩
        have hq_wt := hspec.2 q hq_avoid hnw
        have hfin_next : wdistAvoid G w (pathVert hSPT.isTree r t i.1) r
            (pathVert hSPT.isTree r t (i.1 + 1)) ≠ ⊤ := by
          rw [← hq_wt]; exact ENNReal.coe_ne_top
        have hfin_v : wdistAvoid G w (pathVert hSPT.isTree r t i.1) r v ≠ ⊤ :=
          (wdistAvoid_partD_ne_top_iff hSPT hw hilt hvD).mpr hfin_next
        have hv_sec : v ∈ hSPT.isTree.sector r (pathVert hSPT.isTree r t (i.1 + 1)) :=
          (mem_partD_iff hSPT.isTree hilt).mp hvD
        refine ⟨by simp [hfin_v], fun p hp ↦ ?_⟩
        obtain rfl := Option.some.inj hp
        refine ⟨?_, ?_⟩
        · intro hmem
          rcases (SimpleGraph.Walk.mem_support_append_iff q _).mp hmem with h1 | h2
          · exact hq_avoid h1
          · rw [SimpleGraph.Walk.support_mapLe_eq_support] at h2
            have hsec := mem_sector_of_mem_uniquePath hSPT.isTree hv_sec h2
            exact pathVert_not_mem_partD hSPT.isTree r t i.1
              ((mem_partD_iff hSPT.isTree hilt).mpr hsec)
        · rw [walkWeight_append, ENNReal.coe_add, hq_wt,
            (hSPT.dist_eq_of_isAncestor hv_sec).1]
          exact three_approx_partD hSPT hw hilt hvD
    · exact (hilt (lt_length_of_mem_partD hSPT.isTree hvD)).elim
    · have hi0_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
      dsimp only [oW]
      simp only [hi0_pos, ↓reduceDIte]
      split_ifs with hfin_v
      · refine ⟨by simp [hfin_v], fun p hp ↦ ?_⟩
        obtain rfl := Option.some.inj hp
        have hsp := Classical.choose_spec
          (obs_generic_t hSPT hw hi0_pos (Nat.le_of_lt_succ i.2) (ε := 2)
            (hdWalk i hi0_pos) v hfin_v)
        have h3 : ((1 + (2 : NNReal) : NNReal) : ℝ≥0∞) = 3 := by norm_num
        exact ⟨hsp.1, h3 ▸ hsp.2⟩
      · push Not at hfin_v
        simp [hfin_v]
    · push Not at hlca
      have hanc : hSPT.isTree.IsAncestor r (pathVert hSPT.isTree r t i.1) v :=
        (lca_eq_right_iff hSPT.isTree).mp hlca
      exact (hvO ((mem_partO_iff hSPT.isTree).mpr ⟨hanc, hvx, hvD⟩)).elim

end PathOracleSection

end Papers.arxiv_1001_0824

end
