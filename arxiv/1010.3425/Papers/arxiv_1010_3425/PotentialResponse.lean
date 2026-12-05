module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: A. Philip Dawid and Vanessa Didelez,
"Identifying the consequences of dynamic treatment strategies: A decision-theoretic overview",
Statistics Surveys 4 (2010), 184-231, DOI: 10.1214/10-SS081, arXiv:1010.3425 (v1),
https://arxiv.org/abs/1010.3425. Original paper copyright (c) 2010 A. Philip Dawid and
Vanessa Didelez, licensed under Creative Commons Attribution 3.0 Unported (CC BY 3.0)
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6
of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/


public import Papers.arxiv_1010_3425.PointCondIndep

/-!
# Potential-Response Stability and Positivity Bridge (Section 10.1)

Formalization of the main stability and positivity theorems from Section 10.1 of `arXiv:1010.3425v1`
(`apd_vd_reformatted.tex`): interventional conditioning equivalence, Lemma 10.1, reduction to
decision-theoretic simple stability
(Theorem 10.2), and full-trajectory discrete absolute continuity under
`HasPRPositivity`, `HasPRConsistency`, and `HasPRSeqIgnorability`, under standard Lean axioms.

## Main declarations

- **Interventional conditioning and Lemma 10.1**:
  `pointCondIndep_interventional_of_hasPRConsistency`, `cylinderMarginal_obsSuffix_mul_eq`,
  `condProb_obsSuffix_eq_of_pos`, `condProb_obsSuffix_eq_of_hasPRPositivity`.
- **Stability and positivity reduction (Theorem 10.2)**: `isSimpleStable_potRegimeDist`,
  `isDiscreteAbsCont_potRegimeDist`.

## Source correspondence

Source: `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`):
- `\label{sec:conn}`, `\label{eq:equiv}`:
  `pointCondIndep_interventional_of_hasPRConsistency`, `cylinderMarginal_obsSuffix_mul_eq`,
  `condProb_obsSuffix_eq_of_pos`, `condProb_obsSuffix_eq_of_hasPRPositivity`,
  `isSimpleStable_potRegimeDist`, `isDiscreteAbsCont_potRegimeDist`.
-/

@[expose] public section

namespace Papers.arxiv_1010_3425

open Digraph ProbabilityTheory
open scoped BigOperators

/-! ### 3. Stability, Positivity, Identification, and Binary Witness -/

section PotRespStability
universe u
variable {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}

private lemma obsPrefix_false_iff_true_of_hasPRConsistency
    {p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ} {g : DynamicStrategy L A}
    (hcons : HasPRConsistency p g) {m k : ℕ} (hk : k ≤ m + 1) (l : ∀ i : Fin (N + 1), L i)
    {ω : ∀ q : PotRespVar N, potRespSpace L A q} (hω : 0 < p ω)
    (hact : ∀ v ∈ inRegime false (actPrefix N m), ω v = potStrategyConfig g l v) :
    (∀ v ∈ inRegime false (obsPrefix N k), ω v = potStrategyConfig g l v) ↔
      (∀ v ∈ inRegime true (obsPrefix N k), ω v = potStrategyConfig g l v) := by
  have hj_act : ∀ j : Fin N, j.1 < m → (show A j from ω (false, Sum.inr j)) = g.act j l :=
    fun j hj ↦ hact (false, Sum.inr j) (mem_inRegime_iff.mpr ⟨rfl, inr_mem_actPrefix_iff.mpr hj⟩)
  refine ⟨fun hfalse ⟨b, w⟩ hv ↦ ?_, fun htrue ↦ ?_⟩
  · obtain ⟨rfl, hw⟩ := mem_inRegime_iff.mp hv
    cases w with
    | inr _ => exact (inr_notMem_obsPrefix hw).elim
    | inl i =>
      have hi_lt := inl_mem_obsPrefix_iff.mp hw
      have hi_le : i.1 ≤ m := Nat.lt_succ_iff.mp (lt_of_lt_of_le hi_lt hk)
      have heq := hcons ω hω i fun j hj ↦ (hj_act j (lt_of_lt_of_le hj hi_le)).trans
        (g.dependsOn_prefix j fun r hr ↦ (hfalse (false, Sum.inl r) (mem_inRegime_iff.mpr
          ⟨rfl, inl_mem_obsPrefix_iff.mpr (lt_of_le_of_lt (hr.trans hj.le) hi_lt)⟩)).symm)
      exact heq.symm.trans (hfalse (false, Sum.inl i)
        (mem_inRegime_iff.mpr ⟨rfl, inl_mem_obsPrefix_iff.mpr hi_lt⟩))
  · have hrec : ∀ n : ℕ, n < k → ∀ i : Fin (N + 1), i.1 = n → ω (false, Sum.inl i) = l i := by
      intro n; induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hn i hin
        have hi_le : i.1 ≤ m := Nat.lt_succ_iff.mp (lt_of_lt_of_le (hin ▸ hn) hk)
        have heq := hcons ω hω i fun j hj ↦ (hj_act j (lt_of_lt_of_le hj hi_le)).trans
          (g.dependsOn_prefix j fun r hr ↦
            (ih r.1 (hin ▸ lt_of_le_of_lt hr hj) (lt_trans (hin ▸ lt_of_le_of_lt hr hj) hn)
              r rfl).symm)
        exact heq.trans (htrue (true, Sum.inl i)
          (mem_inRegime_iff.mpr ⟨rfl, inl_mem_obsPrefix_iff.mpr (hin ▸ hn)⟩))
    intro ⟨b, w⟩ hv; obtain ⟨rfl, hw⟩ := mem_inRegime_iff.mp hv
    cases w with
    | inr _ => exact (inr_notMem_obsPrefix hw).elim
    | inl i => exact hrec i.1 (inl_mem_obsPrefix_iff.mp hw) i rfl

private lemma forall_union_iff {X : Type*} {α : X → Type*} {ω z : ∀ x, α x} (U V : Set X) :
    (∀ v ∈ U ∪ V, ω v = z v) ↔ (∀ v ∈ U, ω v = z v) ∧ (∀ v ∈ V, ω v = z v) :=
  ⟨fun h ↦ ⟨fun v hv ↦ h v (.inl hv), fun v hv ↦ h v (.inr hv)⟩,
    fun ⟨h₁, h₂⟩ v hv ↦ hv.elim (h₁ v) (h₂ v)⟩

variable [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]

private lemma cylinderMarginal_false_histBeforeAct_eq
    {p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {g : DynamicStrategy L A} (hcons : HasPRConsistency p g) (m : ℕ)
    (l : ∀ i : Fin (N + 1), L i) :
    cylinderMarginal p (inRegime false (histBeforeAct N m)) (potStrategyConfig g l) =
      cylinderMarginal p (inRegime true (obsPrefix N (m + 1)) ∪ inRegime false (actPrefix N m))
        (potStrategyConfig g l) := by
  rw [cylinderMarginal_eq_eventProb, cylinderMarginal_eq_eventProb]
  refine eventProb_congr_pos (fun ω hω ↦ ?_) hp
  simp only [Set.mem_ofPred_eq, histBeforeAct_def, inRegime_union, forall_union_iff]
  exact and_congr_left (obsPrefix_false_iff_true_of_hasPRConsistency hcons le_rfl l hω)

private lemma cylinderMarginal_false_histAfterAct_eq
    {p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {g : DynamicStrategy L A} (hcons : HasPRConsistency p g) (m : ℕ)
    (l : ∀ i : Fin (N + 1), L i) :
    cylinderMarginal p (inRegime false (histAfterAct N m)) (potStrategyConfig g l) =
      cylinderMarginal p (inRegime true (obsPrefix N m) ∪ inRegime false (actPrefix N m))
        (potStrategyConfig g l) := by
  rw [cylinderMarginal_eq_eventProb, cylinderMarginal_eq_eventProb]
  refine eventProb_congr_pos (fun ω hω ↦ ?_) hp
  simp only [Set.mem_ofPred_eq, histAfterAct_def, inRegime_union, forall_union_iff]
  exact and_congr_left (obsPrefix_false_iff_true_of_hasPRConsistency hcons (Nat.le_succ m) l hω)

/-- Interventional conditioning form of sequential ignorability. -/
theorem pointCondIndep_interventional_of_hasPRConsistency
    {p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {g : DynamicStrategy L A} (hcons : HasPRConsistency p g) (hign : HasPRSeqIgnorability p g)
    (j : Fin N) (l : ∀ i : Fin (N + 1), L i) :
    PointCondIndep p {(false, Sum.inr j)} (inRegime true (obsSuffix N (j.1 + 1)))
      (inRegime true (obsPrefix N (j.1 + 1)) ∪ inRegime false (actPrefix N j.1))
      (potStrategyConfig g l) := by
  refine (PointCondIndep.congr_cond hp _ _ fun ω hω ↦ ?_).mp (hign.pointCondIndep hp j l)
  rw [histBeforeAct_def, inRegime_union, forall_union_iff, forall_union_iff]
  exact and_congr_left (obsPrefix_false_iff_true_of_hasPRConsistency hcons le_rfl l hω)

private lemma sum_obsSuffix_cylinderMarginal
    (p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ) (g : DynamicStrategy L A)
    {m k : ℕ} (hmk : m ≤ k) (l : ∀ i : Fin (N + 1), L i) :
    (∑ u : ∀ i : {i : Fin (N + 1) // k ≤ i.1}, L i.1,
      cylinderMarginal p (inRegime true (obsPrefix N (N + 1)) ∪ inRegime false (actPrefix N m))
        (potStrategyConfig g (fun i ↦ if hi : k ≤ i.1 then u ⟨i, hi⟩ else l i))) =
      cylinderMarginal p (inRegime true (obsPrefix N k) ∪ inRegime false (actPrefix N m))
        (potStrategyConfig g l) := by
  classical
  let upd (u : ∀ i : {i : Fin (N + 1) // k ≤ i.1}, L i.1) (i : Fin (N + 1)) : L i :=
    if hi : k ≤ i.1 then u ⟨i, hi⟩ else l i
  have hact_eq : ∀ u (j : Fin N), j.1 < m → g.act j (upd u) = g.act j l := fun u j hj ↦
    g.dependsOn_prefix j fun i hi ↦
      dite_eq_right (not_le.mpr (lt_of_le_of_lt hi (lt_of_lt_of_le hj hmk)))
  simp_rw [cylinderMarginal_eq_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  let u₀ : ∀ i : {i : Fin (N + 1) // k ≤ i.1}, L i.1 := fun i ↦ ω (true, Sum.inl i.1)
  rw [Finset.sum_eq_single u₀]
  · refine ite_congr (propext ⟨fun hall ⟨b, w⟩ hv ↦ ?_, fun hall ⟨b, w⟩ hv ↦ ?_⟩)
        (fun _ ↦ rfl) (fun _ ↦ rfl)
    · rcases hv with hv_obs | hv_act
      · obtain ⟨rfl, hw⟩ := mem_inRegime_iff.mp hv_obs
        cases w with
        | inr _ => exact (inr_notMem_obsPrefix hw).elim
        | inl i =>
          have hik : ¬ k ≤ i.1 := not_le.mpr (inl_mem_obsPrefix_iff.mp hw)
          have h := hall (true, Sum.inl i)
            (.inl (mem_inRegime_iff.mpr ⟨rfl, inl_mem_obsPrefix_iff.mpr i.2⟩))
          simpa [potStrategyConfig_apply, DynamicStrategy.traj_inl, upd, hik] using h
      · obtain ⟨rfl, hw⟩ := mem_inRegime_iff.mp hv_act
        cases w with
        | inl _ => exact (inl_notMem_actPrefix hw).elim
        | inr j =>
          have h := hall (false, Sum.inr j) (.inr (mem_inRegime_iff.mpr ⟨rfl, hw⟩))
          rw [potStrategyConfig_apply, DynamicStrategy.traj_inr] at h ⊢
          exact h.trans (hact_eq u₀ j (inr_mem_actPrefix_iff.mp hw))
    · rcases hv with hv_obs | hv_act
      · obtain ⟨rfl, hw⟩ := mem_inRegime_iff.mp hv_obs
        cases w with
        | inr _ => exact (inr_notMem_obsPrefix hw).elim
        | inl i =>
          change ω (true, Sum.inl i) = upd u₀ i
          by_cases hik : k ≤ i.1
          · exact (dite_eq_left (t := fun h : k ≤ i.1 ↦ u₀ ⟨i, h⟩) (e := fun _ ↦ l i) hik).symm
          · have h := hall (true, Sum.inl i) (.inl (mem_inRegime_iff.mpr
              ⟨rfl, inl_mem_obsPrefix_iff.mpr (lt_of_not_ge hik)⟩))
            exact (show ω (true, Sum.inl i) = l i from h).trans
              (dite_eq_right (t := fun h : k ≤ i.1 ↦ u₀ ⟨i, h⟩) (e := fun _ ↦ l i) hik).symm
      · obtain ⟨rfl, hw⟩ := mem_inRegime_iff.mp hv_act
        cases w with
        | inl _ => exact (inl_notMem_actPrefix hw).elim
        | inr j =>
          have h := hall (false, Sum.inr j) (.inr (mem_inRegime_iff.mpr ⟨rfl, hw⟩))
          rw [potStrategyConfig_apply, DynamicStrategy.traj_inr] at h ⊢
          exact h.trans (hact_eq u₀ j (inr_mem_actPrefix_iff.mp hw)).symm
  · intro u _ hne; refine ite_eq_right fun hall ↦ hne (funext fun ⟨i, hik⟩ ↦ ?_)
    have h := hall (true, Sum.inl i)
      (.inl (mem_inRegime_iff.mpr ⟨rfl, inl_mem_obsPrefix_iff.mpr i.2⟩))
    change ω (true, Sum.inl i) = upd u i at h
    have hd : upd u i = u ⟨i, hik⟩ :=
      dite_eq_left (t := fun h : k ≤ i.1 ↦ u ⟨i, h⟩) (e := fun _ ↦ l i) hik
    exact hd.symm.trans h.symm
  · exact fun hm ↦ (hm (Finset.mem_univ _)).elim

private lemma cylinderMarginal_obsSuffix_step_mul_eq
    {p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ} (g : DynamicStrategy L A)
    {m k : ℕ} (hm : m ≤ k) (l : ∀ i : Fin (N + 1), L i)
    (hbase : ∀ lu : ∀ i : Fin (N + 1), L i,
      cylinderMarginal p (inRegime true (obsPrefix N (N + 1)) ∪ inRegime false (actPrefix N m))
        (potStrategyConfig g lu) *
      cylinderMarginal p (inRegime true (obsPrefix N m)) (potStrategyConfig g lu) =
      cylinderMarginal p (inRegime true (obsPrefix N (N + 1))) (potStrategyConfig g lu) *
      cylinderMarginal p (inRegime true (obsPrefix N m) ∪ inRegime false (actPrefix N m))
        (potStrategyConfig g lu)) :
    cylinderMarginal p (inRegime true (obsPrefix N k) ∪ inRegime false (actPrefix N m))
        (potStrategyConfig g l) *
      cylinderMarginal p (inRegime true (obsPrefix N m)) (potStrategyConfig g l) =
    cylinderMarginal p (inRegime true (obsPrefix N k)) (potStrategyConfig g l) *
      cylinderMarginal p (inRegime true (obsPrefix N m) ∪ inRegime false (actPrefix N m))
        (potStrategyConfig g l) := by
  have h1 := sum_obsSuffix_cylinderMarginal p g hm l
  have h0 : (∑ u : ∀ i : {i : Fin (N + 1) // k ≤ i.1}, L i.1,
      cylinderMarginal p (inRegime true (obsPrefix N (N + 1)))
        (potStrategyConfig g (fun i ↦ if hi : k ≤ i.1 then u ⟨i, hi⟩ else l i))) =
      cylinderMarginal p (inRegime true (obsPrefix N k)) (potStrategyConfig g l) := by
    simpa [actPrefix_zero] using
      sum_obsSuffix_cylinderMarginal p g (m := 0) (k := k) (Nat.zero_le _) l
  rw [← h1, ← h0, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  let lu := fun i ↦ if hi : k ≤ i.1 then u ⟨i, hi⟩ else l i
  have hobs : ∀ v ∈ inRegime true (obsPrefix N m),
      potStrategyConfig g lu v = potStrategyConfig g l v := fun ⟨b, w⟩ hv ↦ by
    obtain ⟨rfl, hw⟩ := mem_inRegime_iff.mp hv
    cases w with
    | inr _ => exact (inr_notMem_obsPrefix hw).elim
    | inl i =>
      exact dite_eq_right (t := fun h : k ≤ i.1 ↦ u ⟨i, h⟩) (e := fun _ ↦ l i)
        (not_le.mpr (lt_of_lt_of_le (inl_mem_obsPrefix_iff.mp hw) hm))
  have hboth : ∀ v ∈ inRegime true (obsPrefix N m) ∪ inRegime false (actPrefix N m),
      potStrategyConfig g lu v = potStrategyConfig g l v := fun ⟨b, w⟩ hv ↦ by
    rcases hv with h | hvA
    · exact hobs (b, w) h
    · obtain ⟨rfl, hw⟩ := mem_inRegime_iff.mp hvA
      cases w with
      | inl _ => exact (inl_notMem_actPrefix hw).elim
      | inr r =>
        exact g.dependsOn_prefix r fun i hi ↦
          dite_eq_right (t := fun h : k ≤ i.1 ↦ u ⟨i, h⟩) (e := fun _ ↦ l i)
            (not_le.mpr
              (lt_of_lt_of_le (lt_of_le_of_lt hi (inr_mem_actPrefix_iff.mp hw)) hm))
  rw [← dependsOn_cylinderMarginal p _ hobs, ← dependsOn_cylinderMarginal p _ hboth]
  exact hbase lu

private lemma cylinderMarginal_eq_zero_of_sub {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] {p : (∀ v, α v) → ℝ} (hp : ∀ ω, 0 ≤ p ω) {S T : Set V} (hST : S ⊆ T)
    (x : ∀ v, α v) (h0 : cylinderMarginal p S x = 0) : cylinderMarginal p T x = 0 :=
  le_antisymm ((cylinderMarginal_mono_subset hp hST x).trans_eq h0) (cylinderMarginal_nonneg hp _ _)

/-- Division-free multiplicative form of future-trajectory independence. -/
theorem cylinderMarginal_obsSuffix_mul_eq
    {p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {g : DynamicStrategy L A} (hcons : HasPRConsistency p g) (hign : HasPRSeqIgnorability p g)
    {m : ℕ} (hm : m ≤ N) (l : ∀ i : Fin (N + 1), L i) :
    cylinderMarginal p (inRegime true (obsPrefix N (N + 1)) ∪ inRegime false (actPrefix N m))
        (potStrategyConfig g l) *
      cylinderMarginal p (inRegime true (obsPrefix N m)) (potStrategyConfig g l) =
    cylinderMarginal p (inRegime true (obsPrefix N (N + 1))) (potStrategyConfig g l) *
      cylinderMarginal p (inRegime true (obsPrefix N m) ∪ inRegime false (actPrefix N m))
        (potStrategyConfig g l) := by
  induction m generalizing l with
  | zero => simp [obsPrefix_zero, actPrefix_zero]
  | succ m ih =>
    let j : Fin N := ⟨m, Nat.lt_of_succ_le hm⟩
    have hm_le : m ≤ N := Nat.le_of_succ_le hm
    have hstep_m := cylinderMarginal_obsSuffix_step_mul_eq g (Nat.le_succ m) l (ih hm_le)
    have hdisj₁ : Disjoint ({(false, Sum.inr j)} : Set (PotRespVar N))
        (inRegime true (obsSuffix N (j.1 + 1))) := by simp
    have hdisj₂ : Disjoint ({(false, Sum.inr j)} : Set (PotRespVar N))
        (inRegime true (obsPrefix N (j.1 + 1)) ∪ inRegime false (actPrefix N j.1)) := by simp
    have hdisj₃ : Disjoint (inRegime true (obsSuffix N (j.1 + 1)))
        (inRegime true (obsPrefix N (j.1 + 1)) ∪ inRegime false (actPrefix N j.1)) :=
      Set.disjoint_left.mpr fun q hq₁ hq₂ ↦
        hq₂.elim (fun hq_p ↦ Set.disjoint_left.mp (disjoint_obsPrefix_obsSuffix N (j.1 + 1))
          (mem_inRegime_iff.mp hq_p).2 (mem_inRegime_iff.mp hq₁).2)
          fun hq_a ↦ Bool.false_ne_true
            ((mem_inRegime_iff.mp hq_a).1.symm.trans (mem_inRegime_iff.mp hq₁).1)
    have hci := (pointCondIndep_iff_cylinderMarginal_of_disjoint hdisj₁ hdisj₂ hdisj₃
      (potStrategyConfig g l)).mp
      (pointCondIndep_interventional_of_hasPRConsistency hp hcons hign j l)
      (potStrategyConfig g l) fun _ _ ↦ rfl
    have hins : insert (false, Sum.inr j) (inRegime false (actPrefix N m)) =
        inRegime false (actPrefix N (m + 1)) := by
      ext ⟨b, w⟩; cases b
      · cases w with
        | inl _ => simp
        | inr r =>
          simp only [Set.mem_insert_iff, Prod.mk.injEq, Sum.inr.injEq, mem_inRegime_iff,
            inr_mem_actPrefix_iff, true_and, Fin.ext_iff]
          change r.1 = m ∨ r.1 < m ↔ r.1 < m + 1
          omega
      · simp
    have hu_act : ({(false, Sum.inr j)} : Set (PotRespVar N)) ∪
        (inRegime true (obsPrefix N (m + 1)) ∪ inRegime false (actPrefix N m)) =
        inRegime true (obsPrefix N (m + 1)) ∪ inRegime false (actPrefix N (m + 1)) := by
      rw [Set.union_left_comm, Set.singleton_union, hins]
    have hu_suf : inRegime true (obsSuffix N (m + 1)) ∪
        (inRegime true (obsPrefix N (m + 1)) ∪ inRegime false (actPrefix N m)) =
        inRegime true (obsPrefix N (N + 1)) ∪ inRegime false (actPrefix N m) := by
      rw [← Set.union_assoc, Set.union_comm (inRegime true (obsSuffix N (m + 1))),
        ← inRegime_union, obsPrefix_union_obsSuffix]
    have hu_all : ({(false, Sum.inr j)} : Set (PotRespVar N)) ∪
        inRegime true (obsSuffix N (m + 1)) ∪
        (inRegime true (obsPrefix N (m + 1)) ∪ inRegime false (actPrefix N m)) =
        inRegime true (obsPrefix N (N + 1)) ∪ inRegime false (actPrefix N (m + 1)) := by
      rw [Set.union_assoc, hu_suf, Set.union_left_comm, Set.singleton_union, hins]
    dsimp only [j] at hci hu_act hu_all; rw [hu_all, hu_act, hu_suf] at hci
    set F := cylinderMarginal p (inRegime true (obsPrefix N (N + 1))) (potStrategyConfig g l)
    set FAm := cylinderMarginal p (inRegime true (obsPrefix N (N + 1)) ∪
      inRegime false (actPrefix N m)) (potStrategyConfig g l)
    set FAs := cylinderMarginal p (inRegime true (obsPrefix N (N + 1)) ∪
      inRegime false (actPrefix N (m + 1))) (potStrategyConfig g l)
    set Lm := cylinderMarginal p (inRegime true (obsPrefix N m)) (potStrategyConfig g l)
    set Ls := cylinderMarginal p (inRegime true (obsPrefix N (m + 1))) (potStrategyConfig g l)
    set LAm := cylinderMarginal p (inRegime true (obsPrefix N m) ∪ inRegime false (actPrefix N m))
      (potStrategyConfig g l)
    set LAsm := cylinderMarginal p (inRegime true (obsPrefix N (m + 1)) ∪
      inRegime false (actPrefix N m)) (potStrategyConfig g l)
    set LAss := cylinderMarginal p (inRegime true (obsPrefix N (m + 1)) ∪
      inRegime false (actPrefix N (m + 1))) (potStrategyConfig g l)
    have hmid : FAm * Ls = F * LAsm := by
      by_cases hLm0 : Lm = 0
      · have hLs0 : Ls = 0 := cylinderMarginal_eq_zero_of_sub hp
          (Set.image_mono (obsPrefix_mono (Nat.le_succ m))) _ hLm0
        have hFAm0 : FAm = 0 := cylinderMarginal_eq_zero_of_sub hp
          (Set.subset_union_of_subset_left
            (Set.image_mono (obsPrefix_mono (Nat.le_succ_of_le hm_le))) _) _ hLm0
        have hLAsm0 : LAsm = 0 := cylinderMarginal_eq_zero_of_sub hp
          (Set.subset_union_of_subset_left
            (Set.image_mono (obsPrefix_mono (Nat.le_succ m))) _) _ hLm0
        rw [hLs0, hFAm0, hLAsm0, mul_zero, mul_zero]
      · by_cases hLAm0 : LAm = 0
        · have hFAm0 : FAm = 0 := cylinderMarginal_eq_zero_of_sub hp
            (Set.union_subset_union_left _
              (Set.image_mono (obsPrefix_mono (Nat.le_succ_of_le hm_le)))) _ hLAm0
          have hLAsm0 : LAsm = 0 := cylinderMarginal_eq_zero_of_sub hp
            (Set.union_subset_union_left _ (Set.image_mono (obsPrefix_mono (Nat.le_succ m))))
            _ hLAm0
          rw [hFAm0, hLAsm0, zero_mul, mul_zero]
        · refine mul_right_cancel₀ (mul_ne_zero hLm0 hLAm0) ?_
          calc (FAm * Ls) * (Lm * LAm) = (FAm * Lm) * (Ls * LAm) := by ring
            _ = (F * LAm) * (LAsm * Lm) := by rw [ih hm_le l, ← hstep_m]
            _ = (F * LAsm) * (Lm * LAm) := by ring
    by_cases hLAsm0 : LAsm = 0
    · have hFAs0 : FAs = 0 := cylinderMarginal_eq_zero_of_sub hp
        (Set.union_subset_union (Set.image_mono (obsPrefix_mono (Nat.le_succ_of_le hm)))
          (Set.image_mono (actPrefix_mono (Nat.le_succ m)))) _ hLAsm0
      have hLAss0 : LAss = 0 := cylinderMarginal_eq_zero_of_sub hp
        (Set.union_subset_union_right _ (Set.image_mono (actPrefix_mono (Nat.le_succ m))))
        _ hLAsm0
      rw [hFAs0, hLAss0, zero_mul, mul_zero]
    · refine mul_right_cancel₀ hLAsm0 ?_
      calc (FAs * Ls) * LAsm = (FAs * LAsm) * Ls := by ring
        _ = (LAss * FAm) * Ls := by rw [hci]
        _ = LAss * (FAm * Ls) := by ring
        _ = LAss * (F * LAsm) := by rw [hmid]
        _ = (F * LAss) * LAsm := by ring

/-- Conditional-probability form. -/
theorem condProb_obsSuffix_eq_of_pos
    {p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {g : DynamicStrategy L A} (hcons : HasPRConsistency p g) (hign : HasPRSeqIgnorability p g)
    {m : ℕ} (hm : m ≤ N) {l : ∀ i : Fin (N + 1), L i}
    (hpos : 0 < cylinderMarginal p
      (inRegime true (obsPrefix N m) ∪ inRegime false (actPrefix N m)) (potStrategyConfig g l)) :
    cylinderMarginal p (inRegime true (obsPrefix N (N + 1)) ∪ inRegime false (actPrefix N m))
        (potStrategyConfig g l) /
      cylinderMarginal p (inRegime true (obsPrefix N m) ∪ inRegime false (actPrefix N m))
        (potStrategyConfig g l) =
    cylinderMarginal p (inRegime true (obsPrefix N (N + 1))) (potStrategyConfig g l) /
      cylinderMarginal p (inRegime true (obsPrefix N m)) (potStrategyConfig g l) :=
  (div_eq_div_iff hpos.ne'
    (hpos.trans_le (cylinderMarginal_mono_subset hp Set.subset_union_left _)).ne').mpr
    (cylinderMarginal_obsSuffix_mul_eq hp hcons hign hm l)

/-- Under `HasPRPositivity`, `L̄_{o,N} = l̄_N` positivity yields `condProb_obsSuffix_eq_of_pos`. -/
theorem condProb_obsSuffix_eq_of_hasPRPositivity
    {p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {g : DynamicStrategy L A} (hpos : HasPRPositivity p g) (hcons : HasPRConsistency p g)
    (hign : HasPRSeqIgnorability p g) {m : ℕ} (hm : m ≤ N) {l : ∀ i : Fin (N + 1), L i}
    (hle : 0 < cylinderMarginal (potRegimeDist p false) (obsPrefix N N) (g.traj l)) :
    cylinderMarginal p (inRegime true (obsPrefix N (N + 1)) ∪ inRegime false (actPrefix N m))
        (potStrategyConfig g l) /
      cylinderMarginal p (inRegime true (obsPrefix N m) ∪ inRegime false (actPrefix N m))
        (potStrategyConfig g l) =
    cylinderMarginal p (inRegime true (obsPrefix N (N + 1))) (potStrategyConfig g l) /
      cylinderMarginal p (inRegime true (obsPrefix N m)) (potStrategyConfig g l) := by
  have hN := hpos l hle
  rw [cylinderMarginal_potRegimeDist_traj, cylinderMarginal_false_histAfterAct_eq hp hcons] at hN
  exact condProb_obsSuffix_eq_of_pos hp hcons hign hm
    (hN.trans_le (cylinderMarginal_mono_subset hp (Set.union_subset_union
      (Set.image_mono (obsPrefix_mono hm)) (Set.image_mono (actPrefix_mono hm))) _))

private lemma cylinderMarginal_true_hist_eq
    {p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {g : DynamicStrategy L A} (hds : HasStrategyConstraint p g)
    (H : Set (SeqVar N)) (k : ℕ) (hsub : obsPrefix N k ⊆ H)
    (hle : ∀ i : Fin (N + 1), Sum.inl i ∈ H → i.1 < k)
    (hjlt : ∀ j : Fin N, Sum.inr j ∈ H → j.1 < k) (l : ∀ i : Fin (N + 1), L i) :
    cylinderMarginal (potRegimeDist p true) H (g.traj l) =
      cylinderMarginal p (inRegime true (obsPrefix N k)) (potStrategyConfig g l) := by
  rw [cylinderMarginal_potRegimeDist_traj, cylinderMarginal_eq_eventProb,
    cylinderMarginal_eq_eventProb]
  refine eventProb_congr_pos (fun ω hω ↦ ?_) hp
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hall q hq ↦ hall q (mem_inRegime_iff.mpr
      ⟨(mem_inRegime_iff.mp hq).1, hsub (mem_inRegime_iff.mp hq).2⟩), fun hall ⟨b, w⟩ hq ↦ ?_⟩
  obtain ⟨rfl, hw⟩ := mem_inRegime_iff.mp hq
  cases w with
  | inl r =>
    exact hall (true, Sum.inl r)
      (mem_inRegime_iff.mpr ⟨rfl, inl_mem_obsPrefix_iff.mpr (hle r hw)⟩)
  | inr j =>
    have heq : g.act j (fun r ↦ ω (true, Sum.inl r)) = g.act j l :=
      g.dependsOn_prefix j fun r hr ↦ hall (true, Sum.inl r) (mem_inRegime_iff.mpr
        ⟨rfl, inl_mem_obsPrefix_iff.mpr (lt_of_le_of_lt hr (hjlt j hw))⟩)
    exact (hds ω hω j).trans heq

/-- **Theorem 10.2**: simple stability under `IsProbDist p`,
`HasStrategyConstraint p g`, `HasPRConsistency p g`, and `HasPRSeqIgnorability p g` without
positivity. -/
theorem isSimpleStable_potRegimeDist
    {p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ} (hp : IsProbDist p)
    {g : DynamicStrategy L A} (hds : HasStrategyConstraint p g) (hcons : HasPRConsistency p g)
    (hign : HasPRSeqIgnorability p g) : IsSimpleStable (potRegimeDist p) := by
  intro i; rw [crossRegimeIndep_iff_eq_of_pos]; intro b₀ b₁ x hb₀ hb₁
  have hu : ({Sum.inl i} : Set (SeqVar N)) ∪ histAfterAct N i.1 = histBeforeAct N i.1 := by
    rw [Set.singleton_union, insert_inl_histAfterAct]
  rw [hu, ← obsStepCondProb_apply, ← obsStepCondProb_apply]
  suffices hmain : ∀ x, 0 < cylinderMarginal (potRegimeDist p true) (histAfterAct N i.1) x →
      0 < cylinderMarginal (potRegimeDist p false) (histAfterAct N i.1) x →
      obsStepCondProb (potRegimeDist p true) i x = obsStepCondProb (potRegimeDist p false) i x by
    cases b₀ <;> cases b₁ <;> first | rfl | exact hmain x hb₀ hb₁ | exact (hmain x hb₁ hb₀).symm
  intro x htrue hfalse
  let l : ∀ r : Fin (N + 1), L r := fun r ↦ x (Sum.inl r)
  have hact_match : ∀ j : Fin N, j.1 < i.1 → (show A j from x (Sum.inr j)) = g.act j l := by
    intro j hj
    have he_pos : 0 < cylinderMarginal (potRegimeDist p true) (histAfterAct N (j.1 + 1)) x :=
      htrue.trans_le (cylinderMarginal_mono_subset (isProbDist_potRegimeDist hp true).nonneg
        (histAfterAct_mono hj) x)
    have hdet := hds.isDeterministicRegime hp.nonneg j x
      (he_pos.trans_le (cylinderMarginal_mono_subset (isProbDist_potRegimeDist hp true).nonneg
        (histBeforeAct_subset_histAfterAct_succ N j.1) x))
    rw [actStepCondProb_apply] at hdet
    have hker : 0 < g.actionKernel j x := by
      rw [← hdet]
      exact div_pos he_pos (he_pos.trans_le (cylinderMarginal_mono_subset
        (isProbDist_potRegimeDist hp true).nonneg (histBeforeAct_subset_histAfterAct_succ N j.1) x))
    exact ((pos_actionKernel_iff g j x).mp hker).symm
  have hx_aft : ∀ v ∈ histAfterAct N i.1, g.traj l v = x v := fun v hv ↦ by
    cases v with | inl _ => rfl | inr j =>
      exact (hact_match j (inr_mem_histAfterAct_iff.mp hv)).symm
  have hdep_eq : ∀ b : Bool,
      obsStepCondProb (potRegimeDist p b) i x = obsStepCondProb (potRegimeDist p b) i (g.traj l) :=
    fun b ↦ dependsOn_obsStepCondProb _ i fun v hv ↦ by
      rw [← insert_inl_histAfterAct i] at hv
      rcases Set.mem_insert_iff.mp hv with rfl | hv_aft; exacts [rfl, (hx_aft v hv_aft).symm]
  rw [hdep_eq true, hdep_eq false, obsStepCondProb_apply, obsStepCondProb_apply,
    cylinderMarginal_true_hist_eq hp.nonneg hds (histBeforeAct N i.1) (i.1 + 1)
      Set.subset_union_left (fun r hr ↦ Nat.lt_succ_of_le (inl_mem_histBeforeAct_iff.mp hr))
      (fun j hj ↦ Nat.lt_succ_of_lt (inr_mem_histBeforeAct_iff.mp hj)) l,
    cylinderMarginal_true_hist_eq hp.nonneg hds (histAfterAct N i.1) i.1
      Set.subset_union_left (fun r hr ↦ inl_mem_histAfterAct_iff.mp hr)
      (fun j hj ↦ inr_mem_histAfterAct_iff.mp hj) l,
    cylinderMarginal_potRegimeDist_traj, cylinderMarginal_potRegimeDist_traj,
    cylinderMarginal_false_histBeforeAct_eq hp.nonneg hcons,
    cylinderMarginal_false_histAfterAct_eq hp.nonneg hcons]
  have hfalse_traj : 0 <
      cylinderMarginal (potRegimeDist p false) (histAfterAct N i.1) (g.traj l) := by
    rwa [dependsOn_cylinderMarginal _ (histAfterAct N i.1) hx_aft]
  rw [cylinderMarginal_potRegimeDist_traj, cylinderMarginal_false_histAfterAct_eq hp.nonneg hcons]
    at hfalse_traj
  have hLi : 0 < cylinderMarginal p (inRegime true (obsPrefix N i.1)) (potStrategyConfig g l) :=
    hfalse_traj.trans_le (cylinderMarginal_mono_subset hp.nonneg Set.subset_union_left _)
  symm; rw [div_eq_div_iff hfalse_traj.ne' hLi.ne']
  exact cylinderMarginal_obsSuffix_step_mul_eq g (Nat.le_succ i.1) l
    (cylinderMarginal_obsSuffix_mul_eq hp.nonneg hcons hign (Nat.le_of_lt_succ i.2))

/-- Full-trajectory discrete absolute continuity `IsDiscreteAbsCont (potRegimeDist p true)
(potRegimeDist p false)`. -/
theorem isDiscreteAbsCont_potRegimeDist
    {p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ} (hp : IsProbDist p)
    {g : DynamicStrategy L A} (hds : HasStrategyConstraint p g) (hpos : HasPRPositivity p g)
    (hcons : HasPRConsistency p g) (hign : HasPRSeqIgnorability p g) :
    IsDiscreteAbsCont (potRegimeDist p true) (potRegimeDist p false) := by
  classical
  rw [isDiscreteAbsCont_iff_pointwise (isProbDist_potRegimeDist hp true)
    (isProbDist_potRegimeDist hp false)]
  intro x hxe
  have hx_act : ∀ j : Fin N, (show A j from x (Sum.inr j)) = g.act j (fun i ↦ x (Sum.inl i)) := by
    rw [potRegimeDist_def, mapDist_apply] at hxe
    obtain ⟨ω, -, hω⟩ : ∃ ω ∈ Finset.univ, 0 < (if (fun v ↦ ω (true, v)) = x then p ω else 0) := by
      by_contra! hall
      exact hxe.ne' (Finset.sum_eq_zero fun ω h ↦
        le_antisymm (hall ω h) (by split_ifs; exacts [hp.nonneg ω, le_rfl]))
    have hω_eq : (fun v ↦ ω (true, v)) = x := by
      by_contra hne; rw [ite_eq_right hne] at hω; exact lt_irrefl 0 hω
    rw [ite_eq_left hω_eq] at hω
    intro j; simpa [← hω_eq] using hds ω hω j
  let l : ∀ i : Fin (N + 1), L i := fun i ↦ x (Sum.inl i)
  have hx_traj : x = g.traj l := funext fun v ↦ by
    cases v with | inl _ => rfl | inr j => exact hx_act j
  rw [hx_traj] at hxe ⊢
  have hfalse_obs : ∀ m : ℕ, m ≤ N →
      0 < cylinderMarginal (potRegimeDist p true) (obsPrefix N (m + 1)) (g.traj l) →
      0 < cylinderMarginal (potRegimeDist p false) (obsPrefix N (m + 1)) (g.traj l) := by
    intro m hm htrue_m
    induction m with
    | zero =>
      rw [cylinderMarginal_potRegimeDist_traj] at htrue_m ⊢
      have heq_0 : cylinderMarginal p (inRegime false (obsPrefix N 1)) (potStrategyConfig g l) =
          cylinderMarginal p (inRegime true (obsPrefix N 1)) (potStrategyConfig g l) := by
        rw [cylinderMarginal_eq_eventProb, cylinderMarginal_eq_eventProb]
        refine eventProb_congr_pos (fun ω hω ↦ ?_) hp.nonneg
        simp only [Set.mem_ofPred_eq]
        have h0 := hcons.baseline_eq hω
        refine ⟨fun hall ⟨b, w⟩ hq ↦ ?_, fun hall ⟨b, w⟩ hq ↦ ?_⟩ <;>
        · obtain ⟨rfl, hw⟩ := mem_inRegime_iff.mp hq
          cases w with
          | inr _ => exact (inr_notMem_obsPrefix hw).elim
          | inl i =>
            obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp (inl_mem_obsPrefix_iff.mp hw))
            first
            | exact h0.symm.trans (hall (false, Sum.inl 0)
                (mem_inRegime_iff.mpr ⟨rfl, inl_mem_obsPrefix_iff.mpr Nat.zero_lt_one⟩))
            | exact h0.trans (hall (true, Sum.inl 0)
                (mem_inRegime_iff.mpr ⟨rfl, inl_mem_obsPrefix_iff.mpr Nat.zero_lt_one⟩))
      rwa [heq_0]
    | succ m ih =>
      have hm_le : m + 1 ≤ N := hm
      have hfalse_m := ih (Nat.le_of_succ_le hm) (htrue_m.trans_le (cylinderMarginal_mono_subset
        (isProbDist_potRegimeDist hp true).nonneg (obsPrefix_mono (Nat.le_succ _)) _))
      have hfalse_aft := pos_of_cylinderMarginal_obsPrefix
        (isProbDist_potRegimeDist hp false).nonneg
        hm_le hpos hfalse_m fun r _ ↦ rfl
      rw [cylinderMarginal_potRegimeDist_traj,
        cylinderMarginal_false_histAfterAct_eq hp.nonneg hcons] at hfalse_aft
      have hmul_m2 := cylinderMarginal_obsSuffix_step_mul_eq g (Nat.le_succ (m + 1)) l
        (cylinderMarginal_obsSuffix_mul_eq hp.nonneg hcons hign hm_le)
      have htrue_m2 : 0 < cylinderMarginal p (inRegime true (obsPrefix N (m + 2)))
          (potStrategyConfig g l) := by rwa [cylinderMarginal_potRegimeDist_traj] at htrue_m
      have hpos_m2 : 0 < cylinderMarginal p
          (inRegime true (obsPrefix N (m + 2)) ∪ inRegime false (actPrefix N (m + 1)))
          (potStrategyConfig g l) := by
        by_contra! hle
        have h0 := le_antisymm hle (cylinderMarginal_nonneg hp.nonneg _ _)
        have hp' := mul_pos htrue_m2 hfalse_aft
        rw [← hmul_m2, h0, zero_mul] at hp'; exact lt_irrefl 0 hp'
      rw [← cylinderMarginal_false_histBeforeAct_eq hp.nonneg hcons (m + 1) l] at hpos_m2
      have hs := hpos_m2.trans_le (cylinderMarginal_mono_subset hp.nonneg
        (Set.image_mono Set.subset_union_left) _)
      change 0 < cylinderMarginal p (inRegime false (obsPrefix N (m + 2))) (potStrategyConfig g l)
        at hs
      rwa [← cylinderMarginal_potRegimeDist_traj] at hs
  have htrue_obsN : 0 < cylinderMarginal (potRegimeDist p true) (obsPrefix N (N + 1)) (g.traj l) :=
    hxe.trans_le (by
      rw [← cylinderMarginal_univ (potRegimeDist p true) (g.traj l)]
      exact cylinderMarginal_mono_subset (isProbDist_potRegimeDist hp true).nonneg
        (Set.subset_univ _) _)
  have hfalse_aftN := hpos l ((hfalse_obs N le_rfl htrue_obsN).trans_le
    (cylinderMarginal_mono_subset (isProbDist_potRegimeDist hp false).nonneg
      (obsPrefix_mono (Nat.le_succ N)) _))
  rw [cylinderMarginal_potRegimeDist_traj,
    cylinderMarginal_false_histAfterAct_eq hp.nonneg hcons] at hfalse_aftN
  have htrue_N : 0 < cylinderMarginal p (inRegime true (obsPrefix N (N + 1)))
      (potStrategyConfig g l) := by rwa [cylinderMarginal_potRegimeDist_traj] at htrue_obsN
  have hpos_full : 0 < cylinderMarginal p
      (inRegime true (obsPrefix N (N + 1)) ∪ inRegime false (actPrefix N N))
      (potStrategyConfig g l) := by
    by_contra! hle
    have h0 := le_antisymm hle (cylinderMarginal_nonneg hp.nonneg _ _)
    have hp' := mul_pos htrue_N hfalse_aftN
    rw [← cylinderMarginal_obsSuffix_mul_eq hp.nonneg hcons hign le_rfl l, h0, zero_mul] at hp'
    exact lt_irrefl 0 hp'
  have hfalse_befN : 0 < cylinderMarginal p (inRegime false (histBeforeAct N N))
      (potStrategyConfig g l) := by rwa [cylinderMarginal_false_histBeforeAct_eq hp.nonneg hcons]
  rwa [histBeforeAct_last, ← cylinderMarginal_potRegimeDist_traj, cylinderMarginal_univ]
    at hfalse_befN


end PotRespStability

end Papers.arxiv_1010_3425
