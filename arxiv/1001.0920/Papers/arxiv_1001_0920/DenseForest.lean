module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Ocan Sankur, Warren Schudy,
   "Online Correlation Clustering", arXiv:1001.0920, https://arxiv.org/abs/1001.0920. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_0920.DenseDefs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Online Correlation Clustering: Forest `ℱ`, Truncated Forests `ℱ_i`, and `lemma:dense=F`

Formalization of the forest `ℱ`, truncated forests `ℱ_i`, Lemma `lemma:restriction_of_Ci`,
and Lemma `lemma:dense=F` (`main.tex:326-359`, `481-489`) of Claire Mathieu, Ocan Sankur, and
Warren Schudy, *"Online Correlation Clustering"* (`arXiv:1001.0920`, STACS 2010).

## Main definitions

- `forestParent`, `forestRoot`, `levelOf`, `treeRootOf`: parent/root maps for forest `ℱ` and
  truncated forests `ℱ_i`.
- `forestClustering`, `forestClusterOf`, `extensionCluster`: clusterings `ℱ_i`, tree clusters
  `𝒞_j(B)`, and extensions `C_i'`.

## Main results

- `forestClustering_last`: `ℱ_K = \widehat{OPT}_K`.
- `lemma_restriction_of_Ci` (`lemma:restriction_of_Ci`): `𝒞_{i-1}(B)` and `𝒞_i(B)` agree on
  `(t_{i-1}, t_K]`.
- `extensionCluster_partial_inj`: partial-injection property of `C_i ↦ C_i'` on nonempty images.
- `lemma_dense_eq_F` (`lemma:dense=F`): Algorithm `Dense` outputs `ℱ = ℱ_1` on `[0, t_K)` and
  singletons on `[t_K, n)`.
- `cost_denseAlg_le_forest`: cost of `Dense` on `G` bounded by `cost G_{t_K} ℱ` plus new pairs.
-/

public section

namespace Papers.arxiv_1001_0920

/-! ### Forest `ℱ`, Truncated Forests `ℱ_i`, and `lemma:restriction_of_Ci` (`main.tex:326-359`) -/

/-- Parent pointer in forest `ℱ`: node `(k, A)` at level `k` (`A ∈ natParts (\widehat{OPT}_k)`)
is a child of `(k + 1, B)` iff `B ∈ natParts (\widehat{OPT}_{k+1})` and `A` is half-contained
in `B` (`main.tex:326-328`). -/
public noncomputable def forestParent (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (k : ℕ) (A : Finset ℕ) : Option (ℕ × Finset ℕ) :=
  if h : k + 1 < (updateTimes α τ approx G).length then
    match findHalfContainer (hatOptAt α τ approx G (k + 1) h) A with
    | some B => some (k + 1, B)
    | none => none
  else none

/-- Characterization of `forestParent = some (k', B)`. -/
public theorem forestParent_eq_some_iff (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (k : ℕ) (A : Finset ℕ) (k' : ℕ) (B : Finset ℕ) :
    forestParent α τ approx G k A = some (k', B) ↔
      ∃ h : k + 1 < (updateTimes α τ approx G).length,
        k' = k + 1 ∧ B ∈ natParts (hatOptAt α τ approx G (k + 1) h) ∧
        isHalfContained A B := by
  unfold forestParent
  split_ifs with h
  · cases hfc : findHalfContainer (hatOptAt α τ approx G (k + 1) h) A with
    | none =>
      simp only [reduceCtorEq, false_iff, not_exists, not_and]
      intro _ _ hB hhc
      exact (findHalfContainer_eq_none_iff _ _).1 hfc B hB hhc
    | some B₀ =>
      have hspec := (findHalfContainer_eq_some_iff _ _ _).1 hfc
      simp only [Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨h, rfl, hspec.1, hspec.2⟩
      · rintro ⟨_, rfl, hB, hhc⟩
        exact ⟨rfl, isHalfContained_unique_natParts _ hspec.1 hB hspec.2 hhc⟩
  · simp [h]

/-- Characterization of `forestParent = none`. -/
public theorem forestParent_eq_none_iff (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (k : ℕ) (A : Finset ℕ) :
    forestParent α τ approx G k A = none ↔
      ∀ h : k + 1 < (updateTimes α τ approx G).length,
        ∀ B ∈ natParts (hatOptAt α τ approx G (k + 1) h), ¬ isHalfContained A B := by
  unfold forestParent
  split_ifs with h
  · cases hfc : findHalfContainer (hatOptAt α τ approx G (k + 1) h) A with
    | none =>
      simp only [true_iff]
      intro _ B hB; exact (findHalfContainer_eq_none_iff _ _).1 hfc B hB
    | some B₀ =>
      have hspec := (findHalfContainer_eq_some_iff _ _ _).1 hfc
      simp only [reduceCtorEq, false_iff, not_forall, not_not]
      exact ⟨h, B₀, hspec.1, hspec.2⟩
  · simp [h]

/-- Helper climbing `forestParent` for at most `fuel` steps to reach the root of the tree in `ℱ`. -/
private noncomputable def forestRootAux (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) : ℕ → ℕ → Finset ℕ → ℕ × Finset ℕ
  | 0, k, A => (k, A)
  | fuel + 1, k, A =>
    match forestParent α τ approx G k A with
    | some (k', B) => forestRootAux α τ approx G fuel k' B
    | none => (k, A)

/-- The unique root `(r, R)` of the tree of forest `ℱ` containing node `(k, A)`. -/
public noncomputable def forestRoot (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (k : ℕ) (A : Finset ℕ) : ℕ × Finset ℕ :=
  forestRootAux α τ approx G ((updateTimes α τ approx G).length - 1 - k) k A

private theorem forestRootAux_extra_fuel (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    ∀ (f₁ f₂ k : ℕ) (A : Finset ℕ),
      (updateTimes α τ approx G).length - 1 - k ≤ f₁ →
      (updateTimes α τ approx G).length - 1 - k ≤ f₂ →
      forestRootAux α τ approx G f₁ k A = forestRootAux α τ approx G f₂ k A := by
  intro f₁
  induction f₁ with
  | zero =>
    intro f₂ k A h1 _
    have hno : forestParent α τ approx G k A = none := by
      rw [forestParent_eq_none_iff]; intro h; omega
    cases f₂ with
    | zero => rfl
    | succ f₂' => simp [forestRootAux, hno]
  | succ f₁' ih =>
    intro f₂ k A h1 h2
    cases hpar : forestParent α τ approx G k A with
    | none =>
      cases f₂ with
      | zero => simp [forestRootAux, hpar]
      | succ f₂' => simp [forestRootAux, hpar]
    | some p =>
      rcases p with ⟨k', B⟩
      have hk' := (forestParent_eq_some_iff α τ approx G k A k' B).1 hpar
      rcases hk' with ⟨hlt, rfl, _, _⟩
      cases f₂ with
      | zero => omega
      | succ f₂' =>
        simp only [forestRootAux, hpar]
        exact ih f₂' (k + 1) B (by omega) (by omega)

/-- Stepping one edge up `forestParent` preserves `forestRoot`. -/
public theorem forestRoot_eq_of_parent (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) {k k' : ℕ} {A B : Finset ℕ}
    (hpar : forestParent α τ approx G k A = some (k', B)) :
    forestRoot α τ approx G k A = forestRoot α τ approx G k' B := by
  have hk' := (forestParent_eq_some_iff α τ approx G k A k' B).1 hpar
  rcases hk' with ⟨hlt, rfl, _, _⟩
  unfold forestRoot
  have hsub : (updateTimes α τ approx G).length - 1 - k =
      ((updateTimes α τ approx G).length - 1 - (k + 1)) + 1 := by omega
  rw [hsub]
  simp only [forestRootAux, hpar]

/-- If `forestParent = none`, then `(k, A)` is its own root. -/
public theorem forestRoot_of_parent_none (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) {k : ℕ} {A : Finset ℕ}
    (hpar : forestParent α τ approx G k A = none) :
    forestRoot α τ approx G k A = (k, A) := by
  unfold forestRoot
  cases h : (updateTimes α τ approx G).length - 1 - k with
  | zero => rfl
  | succ f => simp [forestRootAux, hpar]

/-- At the top level `K - 1`, every node is its own root. -/
public theorem forestRoot_top (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (A : Finset ℕ) :
    forestRoot α τ approx G ((updateTimes α τ approx G).length - 1) A =
      ((updateTimes α τ approx G).length - 1, A) := by
  apply forestRoot_of_parent_none
  rw [forestParent_eq_none_iff]
  intro h; omega

/-- Variant of `forestRoot_top` for any level `k = K - 1`. -/
public theorem forestRoot_of_eq_top (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) {k : ℕ} (hk : k = (updateTimes α τ approx G).length - 1)
    (A : Finset ℕ) :
    forestRoot α τ approx G k A = (k, A) := by
  subst hk
  exact forestRoot_top α τ approx G A

/-- Every root `(r, R) = forestRoot k A` satisfies `k ≤ r` and (when `k < K`) `r < K`. -/
public theorem forestRoot_level_bounds (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) {k : ℕ} (hk : k < (updateTimes α τ approx G).length)
    (A : Finset ℕ) :
    k ≤ (forestRoot α τ approx G k A).1 ∧
    (forestRoot α τ approx G k A).1 < (updateTimes α τ approx G).length := by
  unfold forestRoot
  suffices h : ∀ (f k : ℕ) (A : Finset ℕ),
      k < (updateTimes α τ approx G).length →
      k ≤ (forestRootAux α τ approx G f k A).1 ∧
      (forestRootAux α τ approx G f k A).1 < (updateTimes α τ approx G).length by
    exact h _ k A hk
  intro f
  induction f with
  | zero => intro k A hk; exact ⟨le_refl k, hk⟩
  | succ f ih =>
    intro k A hk
    simp only [forestRootAux]
    cases hpar : forestParent α τ approx G k A with
    | none => exact ⟨le_refl k, hk⟩
    | some p =>
      rcases p with ⟨k', B⟩
      obtain ⟨hlt, rfl, _, _⟩ := (forestParent_eq_some_iff α τ approx G k A k' B).1 hpar
      dsimp only
      have ⟨h1, h2⟩ := ih (k + 1) B hlt
      exact ⟨by omega, h2⟩

/-- The level `k ≥ i` at which vertex `x < t_K` enters the truncated forest `ℱ_i`:
the least `k ≥ i` with `x < ts[k]` (`main.tex:355-359`). -/
public noncomputable def levelOf (ts : List ℕ) (i : ℕ) (x : ℕ) : ℕ :=
  @dite _ (∃ (k : ℕ) (hk : k < ts.length), i ≤ k ∧ x < ts[k]'hk) (Classical.propDecidable _)
    (fun h ↦ @Nat.find (fun k ↦ ∃ hk : k < ts.length, i ≤ k ∧ x < ts[k]'hk)
      (fun _ ↦ Classical.propDecidable _) h)
    (fun _ ↦ i)

/-- Specification of `levelOf`: for `i < ts.length` and `x < ts[ts.length - 1]`,
`k = levelOf ts i x` satisfies `i ≤ k < ts.length`, `x < ts[k]`, and `ts[j] ≤ x` for `i ≤ j < k`. -/
public theorem levelOf_spec {ts : List ℕ} {i x : ℕ}
    (hi : i < ts.length) (hx : x < ts[ts.length - 1]'(by omega)) :
    let k := levelOf ts i x
    ∃ hk : k < ts.length, i ≤ k ∧ x < ts[k]'hk ∧
      (∀ j, (hj : j < ts.length) → i ≤ j → j < k → ts[j]'hj ≤ x) := by
  have hex : ∃ (k : ℕ) (hk : k < ts.length), i ≤ k ∧ x < ts[k]'hk :=
    ⟨ts.length - 1, by omega, by omega, hx⟩
  unfold levelOf
  simp only [hex, ↓reduceDIte]
  have hspec := @Nat.find_spec (fun k ↦ ∃ hk : k < ts.length, i ≤ k ∧ x < ts[k]'hk)
    (fun _ ↦ Classical.propDecidable _) hex
  rcases hspec with ⟨hk, hle, hlt⟩
  refine ⟨hk, hle, hlt, fun j hj hij hjk ↦ ?_⟩
  have hmin := @Nat.find_min (fun k ↦ ∃ hk : k < ts.length, i ≤ k ∧ x < ts[k]'hk)
    (fun _ ↦ Classical.propDecidable _) hex j hjk
  by_contra hltj
  push Not at hltj
  exact hmin ⟨hj, hij, hltj⟩

/-- If `x < ts[i]`, then `levelOf ts i x = i`. -/
public theorem levelOf_eq_self {ts : List ℕ} {i x : ℕ} (hi : i < ts.length)
    (hx : x < ts[i]'hi) (hxK : x < ts[ts.length - 1]'(by omega)) :
    levelOf ts i x = i := by
  obtain ⟨hk, hle, _, hmin⟩ := levelOf_spec hi hxK
  by_contra hne
  have hilt : i < levelOf ts i x := by omega
  have := hmin i hi (le_refl i) hilt
  omega

/-- If `i ≥ 1` and `ts[i - 1] ≤ x < ts[ts.length - 1]`, then `levelOf ts (i - 1) x = levelOf ts i x`
(core of `lemma:restriction_of_Ci`). -/
public theorem levelOf_pred_eq {ts : List ℕ} {i x : ℕ} (hi0 : 0 < i) (hi : i < ts.length)
    (hge : ts[i - 1]'(by omega) ≤ x) (hxK : x < ts[ts.length - 1]'(by omega)) :
    levelOf ts (i - 1) x = levelOf ts i x := by
  obtain ⟨hk1, hle1, hlt1, hmin1⟩ := levelOf_spec (i := i - 1) (by omega) hxK
  obtain ⟨hk2, hle2, hlt2, hmin2⟩ := levelOf_spec hi hxK
  have hne_pred : levelOf ts (i - 1) x ≠ i - 1 := by
    intro hEq
    have hlt' : x < ts[i - 1]'(by omega) := by simpa [hEq] using hlt1
    omega
  have hge_i : i ≤ levelOf ts (i - 1) x := by omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmin2 (levelOf ts (i - 1) x) hk1 hge_i hlt; omega
  · have := hmin1 (levelOf ts i x) hk2 (by omega) hgt; omega

/-- Tree root assigned to vertex `v : Fin t_K` in the truncated forest `ℱ_i`
(`main.tex:355-359`). -/
public noncomputable def treeRootOf (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (hK : 0 < (updateTimes α τ approx G).length)
    (i : ℕ) (hi : i < (updateTimes α τ approx G).length)
    (v : Fin ((updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by omega))) :
    ℕ × Finset ℕ :=
  let ts := updateTimes α τ approx G
  let hspec := levelOf_spec hi v.isLt
  let k := levelOf ts i v.val
  let hk : k < ts.length := hspec.choose
  let hvk : v.val < ts[k]'hk := hspec.choose_spec.2.1
  forestRoot α τ approx G k (toNatSet ((hatOptAt α τ approx G k hk).part ⟨v.val, hvk⟩))

/-- Formula for `treeRootOf` given an explicit level `k = levelOf ts i v.val` (avoids
`generalize_proofs`). -/
public theorem treeRootOf_eq_of_level (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (hK : 0 < (updateTimes α τ approx G).length)
    {i : ℕ} (hi : i < (updateTimes α τ approx G).length)
    (v : Fin ((updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by omega)))
    {k : ℕ} (hk : k < (updateTimes α τ approx G).length)
    (hvk : v.val < (updateTimes α τ approx G)[k]'hk)
    (hlev : levelOf (updateTimes α τ approx G) i v.val = k) :
    treeRootOf α τ approx G hK i hi v =
      forestRoot α τ approx G k (toNatSet ((hatOptAt α τ approx G k hk).part ⟨v.val, hvk⟩)) := by
  unfold treeRootOf
  dsimp only
  subst hlev
  rfl

/-- Formula for `treeRootOf` when `v.val < ts[i]`. -/
public theorem treeRootOf_of_lt (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (hK : 0 < (updateTimes α τ approx G).length)
    {i : ℕ} (hi : i < (updateTimes α τ approx G).length)
    (v : Fin ((updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by omega)))
    (hv : v.val < (updateTimes α τ approx G)[i]'hi) :
    treeRootOf α τ approx G hK i hi v =
      forestRoot α τ approx G i (toNatSet ((hatOptAt α τ approx G i hi).part ⟨v.val, hv⟩)) :=
  treeRootOf_eq_of_level α τ approx G hK hi v hi hv (levelOf_eq_self hi hv v.isLt)

/-- For `v.val ≥ ts[i - 1]`, `treeRootOf (i - 1) v = treeRootOf i v`
(pointwise core of `lemma:restriction_of_Ci`). -/
public theorem treeRootOf_pred_eq_of_ge (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (hK : 0 < (updateTimes α τ approx G).length)
    {i : ℕ} (hi0 : 0 < i) (hi : i < (updateTimes α τ approx G).length)
    (v : Fin ((updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by omega)))
    (hv : (updateTimes α τ approx G)[i - 1]'(by omega) ≤ v.val) :
    treeRootOf α τ approx G hK (i - 1) (by omega) v = treeRootOf α τ approx G hK i hi v := by
  obtain ⟨hk, _, hvk, _⟩ := levelOf_spec hi v.isLt
  have h1 := treeRootOf_eq_of_level α τ approx G hK (i := i - 1) (by omega) v hk hvk
    (levelOf_pred_eq hi0 hi hv v.isLt)
  have h2 := treeRootOf_eq_of_level α τ approx G hK hi v hk hvk rfl
  exact h1.trans h2.symm

/-- The clustering `ℱ_i` on `Fin t_K` for the truncated forest `ℱ_i` (`main.tex:355-359`):
`i = 0` is `ℱ = ℱ_1`, and `i = K - 1` is `ℱ_K = \widehat{OPT}_K`. -/
public noncomputable def forestClustering (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (hK : 0 < (updateTimes α τ approx G).length)
    (i : ℕ) (hi : i < (updateTimes α τ approx G).length) :
    Clustering ((updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by omega)) :=
  clusteringOfLabel (treeRootOf α τ approx G hK i hi)

/-- Two vertices share a cluster in `forestClustering i` iff they have the same `treeRootOf i`. -/
public theorem part_forestClustering_eq_iff (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (hK : 0 < (updateTimes α τ approx G).length)
    (i : ℕ) (hi : i < (updateTimes α τ approx G).length)
    (u v : Fin ((updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by omega))) :
    (forestClustering α τ approx G hK i hi).part u =
      (forestClustering α τ approx G hK i hi).part v ↔
      treeRootOf α τ approx G hK i hi u = treeRootOf α τ approx G hK i hi v :=
  part_clusteringOfLabel_eq_iff _ u v

/-- `ℱ_K = \widehat{OPT}_K` (`main.tex:359`): at the last level `K - 1`, `forestClustering` equals
`hatOptAt (K - 1)`. -/
public theorem forestClustering_last (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (hK : 0 < (updateTimes α τ approx G).length) :
    forestClustering α τ approx G hK ((updateTimes α τ approx G).length - 1) (by omega) =
      hatOptAt α τ approx G ((updateTimes α τ approx G).length - 1) (by omega) := by
  apply Finpartition.ext
  ext C
  constructor
  · intro hC
    rw [forestClustering, mem_parts_clusteringOfLabel] at hC
    rcases hC with ⟨u, rfl⟩
    have hEq : (clusteringOfLabel (treeRootOf α τ approx G hK
        ((updateTimes α τ approx G).length - 1) (by omega))).part u =
        (hatOptAt α τ approx G ((updateTimes α τ approx G).length - 1) (by omega)).part u := by
      ext v
      rw [mem_part_clusteringOfLabel,
        treeRootOf_of_lt α τ approx G hK (by omega) v v.isLt,
        treeRootOf_of_lt α τ approx G hK (by omega) u u.isLt,
        forestRoot_top, forestRoot_top, Prod.mk.injEq]
      simp only [true_and, (toNatSet_injective _).eq_iff]
      exact ((hatOptAt α τ approx G _ _).mem_part_iff_part_eq_part
        (Finset.mem_univ v) (Finset.mem_univ u)).symm
    rw [hEq]
    exact (hatOptAt α τ approx G _ _).part_mem.2 (Finset.mem_univ u)
  · intro hC
    obtain ⟨u, hu⟩ := (hatOptAt α τ approx G _ _).nonempty_of_mem_parts hC
    have huC := (hatOptAt α τ approx G _ _).part_eq_of_mem hC hu
    rw [forestClustering, mem_parts_clusteringOfLabel]
    refine ⟨u, ?_⟩
    ext v
    rw [mem_part_clusteringOfLabel,
      treeRootOf_of_lt α τ approx G hK (by omega) v v.isLt,
      treeRootOf_of_lt α τ approx G hK (by omega) u u.isLt,
      forestRoot_top, forestRoot_top, Prod.mk.injEq]
    simp only [true_and, (toNatSet_injective _).eq_iff, ← huC]
    exact (hatOptAt α τ approx G _ _).mem_part_iff_part_eq_part
      (Finset.mem_univ v) (Finset.mem_univ u)

/-- Cluster `𝒞_j(B)` associated with the tree of `ℱ_j` containing node `(k, B)` (`main.tex:481-485`,
possibly `∅` when `j < k` and no lower-level cluster attaches to `B` and `B ⊆ [0, t_j)`). -/
public noncomputable def forestClusterOf (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (hK : 0 < (updateTimes α τ approx G).length)
    (j : ℕ) (hj : j < (updateTimes α τ approx G).length) (k : ℕ) (B : Finset ℕ) :
    Finset (Fin ((updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by
      omega))) := by
  classical
  exact Finset.univ.filter
    (fun v ↦ treeRootOf α τ approx G hK j hj v = forestRoot α τ approx G k B)

/-- Membership in `forestClusterOf`. -/
public theorem mem_forestClusterOf_iff (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (hK : 0 < (updateTimes α τ approx G).length)
    (j : ℕ) (hj : j < (updateTimes α τ approx G).length) (k : ℕ) (B : Finset ℕ)
    (v : Fin ((updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by omega))) :
    v ∈ forestClusterOf α τ approx G hK j hj k B ↔
      treeRootOf α τ approx G hK j hj v = forestRoot α τ approx G k B := by
  classical
  unfold forestClusterOf
  simp

/-- **Lemma `lemma:restriction_of_Ci`** (`main.tex:486-489`):
For any `B ∈ \widehat{OPT}_i`, the restriction of `𝒞_{i-1}(B)` to `(t_{i-1}, t_K]` equals the
restriction of `𝒞_i(B)` to `(t_{i-1}, t_K]` (in 0-indexed coordinates, `[ts[i-1], t_K)`). -/
public theorem lemma_restriction_of_Ci (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (hK : 0 < (updateTimes α τ approx G).length)
    {i : ℕ} (hi0 : 0 < i) (hi : i < (updateTimes α τ approx G).length)
    (B : Finset ℕ)
    (v : Fin ((updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by omega)))
    (hv : (updateTimes α τ approx G)[i - 1]'(by omega) ≤ v.val) :
    v ∈ forestClusterOf α τ approx G hK (i - 1) (by omega) i B ↔
      v ∈ forestClusterOf α τ approx G hK i hi i B := by
  rw [mem_forestClusterOf_iff, mem_forestClusterOf_iff,
    treeRootOf_pred_eq_of_ge α τ approx G hK hi0 hi v hv]

/-- Extension `C_i'` of a cluster `C_i ∈ ℱ_i` to `ℱ_{i-1}` (`main.tex:483-485`, `500`):
if `C_i` is the cluster of root `R` in `ℱ_i`, its extension is `{v | treeRootOf (i - 1) v = R}`
(which is either `∅` or a cluster of `ℱ_{i-1}`). -/
public noncomputable def extensionCluster (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (hK : 0 < (updateTimes α τ approx G).length)
    {i : ℕ} (hi0 : 0 < i) (hi : i < (updateTimes α τ approx G).length)
    (C : Finset (Fin ((updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by
      omega)))) :
    Finset (Fin ((updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by
      omega))) := by
  classical
  exact if hne : C.Nonempty then
    Finset.univ.filter (fun v ↦
      treeRootOf α τ approx G hK (i - 1) (by omega) v =
      treeRootOf α τ approx G hK i hi hne.choose)
  else ∅

/-- Characterization of `extensionCluster` for a cluster `C ∈ (forestClustering i).parts`. -/
public theorem mem_extensionCluster_iff (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (hK : 0 < (updateTimes α τ approx G).length)
    {i : ℕ} (hi0 : 0 < i) (hi : i < (updateTimes α τ approx G).length)
    {C : Finset (Fin ((updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by
      omega)))}
    (hC : C ∈ (forestClustering α τ approx G hK i hi).parts)
    {u : Fin ((updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by omega))}
    (hu : u ∈ C)
    (v : Fin ((updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by omega))) :
    v ∈ extensionCluster α τ approx G hK hi0 hi C ↔
      treeRootOf α τ approx G hK (i - 1) (by omega) v =
      treeRootOf α τ approx G hK i hi u := by
  classical
  have hne : C.Nonempty := ⟨u, hu⟩
  unfold extensionCluster
  simp only [hne, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsame : treeRootOf α τ approx G hK i hi hne.choose =
      treeRootOf α τ approx G hK i hi u := by
    rw [← part_forestClustering_eq_iff α τ approx G hK i hi,
      (forestClustering α τ approx G hK i hi).part_eq_of_mem hC hne.choose_spec,
      (forestClustering α τ approx G hK i hi).part_eq_of_mem hC hu]
  rw [hsame]

/-- `extensionCluster` satisfies the hypotheses of `cost_diff_le_of_partial_injection`:
each `C ∈ ℱ_i` maps to `∅` or a cluster of `ℱ_{i-1}`, injectively on nonempty images. -/
public theorem extensionCluster_partial_inj (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (hK : 0 < (updateTimes α τ approx G).length)
    {i : ℕ} (hi0 : 0 < i) (hi : i < (updateTimes α τ approx G).length) :
    (∀ C ∈ (forestClustering α τ approx G hK i hi).parts,
      extensionCluster α τ approx G hK hi0 hi C = ∅ ∨
      extensionCluster α τ approx G hK hi0 hi C ∈
        (forestClustering α τ approx G hK (i - 1) (by omega)).parts) ∧
    (∀ C₁ ∈ (forestClustering α τ approx G hK i hi).parts,
     ∀ C₂ ∈ (forestClustering α τ approx G hK i hi).parts,
      extensionCluster α τ approx G hK hi0 hi C₁ ≠ ∅ →
      extensionCluster α τ approx G hK hi0 hi C₁ = extensionCluster α τ approx G hK hi0 hi C₂ →
      C₁ = C₂) := by
  refine ⟨fun C hC ↦ ?_, fun C₁ hC₁ C₂ hC₂ hne hEq ↦ ?_⟩
  · by_cases hemp : extensionCluster α τ approx G hK hi0 hi C = ∅
    · exact Or.inl hemp
    · right
      obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.2 hemp
      obtain ⟨u, hu⟩ := (forestClustering α τ approx G hK i hi).nonempty_of_mem_parts hC
      have hwR := (mem_extensionCluster_iff α τ approx G hK hi0 hi hC hu w).1 hw
      have hpart : extensionCluster α τ approx G hK hi0 hi C =
          (forestClustering α τ approx G hK (i - 1) (by omega)).part w := by
        ext v
        rw [mem_extensionCluster_iff α τ approx G hK hi0 hi hC hu v,
          (forestClustering α τ approx G hK (i - 1) (by omega)).mem_part_iff_part_eq_part
            (Finset.mem_univ v) (Finset.mem_univ w),
          part_forestClustering_eq_iff, hwR]
      rw [hpart]
      exact (forestClustering α τ approx G hK (i - 1) (by omega)).part_mem.2 (Finset.mem_univ w)
  · obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.2 hne
    obtain ⟨u₁, hu₁⟩ := (forestClustering α τ approx G hK i hi).nonempty_of_mem_parts hC₁
    obtain ⟨u₂, hu₂⟩ := (forestClustering α τ approx G hK i hi).nonempty_of_mem_parts hC₂
    have h1 := (mem_extensionCluster_iff α τ approx G hK hi0 hi hC₁ hu₁ w).1 hw
    have h2 := (mem_extensionCluster_iff α τ approx G hK hi0 hi hC₂ hu₂ w).1 (hEq ▸ hw)
    have hsame : (forestClustering α τ approx G hK i hi).part u₁ =
        (forestClustering α τ approx G hK i hi).part u₂ :=
      (part_forestClustering_eq_iff α τ approx G hK i hi u₁ u₂).2 (h1.symm.trans h2)
    rw [← (forestClustering α τ approx G hK i hi).part_eq_of_mem hC₁ hu₁,
      ← (forestClustering α τ approx G hK i hi).part_eq_of_mem hC₂ hu₂]
    exact hsame

/-! ### Equivalence of Algorithm `Dense` and Forest `ℱ` (`lemma:dense=F`, `main.tex:339-343`) -/

/-- Helper: equal `natParts` for two clusterings on equal-sized domains means equal `toNatSet`
parts for the same vertex index `x`. -/
private theorem toNatSet_part_eq_of_natParts_eq {t₁ t₂ : ℕ} (C₁ : Clustering t₁)
    (C₂ : Clustering t₂) (hP : natParts C₁ = natParts C₂) {x : ℕ} (hx₁ : x < t₁) (hx₂ : x < t₂) :
    toNatSet (C₁.part ⟨x, hx₁⟩) = toNatSet (C₂.part ⟨x, hx₂⟩) := by
  have hmem : toNatSet (C₁.part ⟨x, hx₁⟩) ∈ natParts C₂ := by
    rw [← hP, toNatSet_mem_natParts]
    exact C₁.part_mem.2 (Finset.mem_univ _)
  rw [mem_natParts] at hmem
  rcases hmem with ⟨A, hA, hAeq⟩
  have hxA : ⟨x, hx₂⟩ ∈ A := by
    rw [← val_mem_toNatSet, hAeq]
    exact (val_mem_toNatSet (C₁.part ⟨x, hx₁⟩) ⟨x, hx₁⟩).2 (C₁.mem_part_self.2 (Finset.mem_univ _))
  rw [← hAeq, C₂.part_eq_of_mem hA hxA]

/-- Prefix-invariance of `hatOptAt`: adding one vertex leaves all earlier `\widehat{OPT}_k`
identical as `Finset ℕ` partitions. -/
private theorem natParts_hatOptAt_prefix (α τ : ℝ) (approx : ApproxOpt α) :
    ∀ {m : ℕ} (G : SimpleGraph (Fin (m + 1))) (k : ℕ)
      (hk_prev : k < (updateTimes α τ approx (prefixGraph G m (Nat.le_succ m))).length)
      (hk_cur : k < (updateTimes α τ approx G).length),
      (updateTimes α τ approx (prefixGraph G m (Nat.le_succ m)))[k]'hk_prev =
        (updateTimes α τ approx G)[k]'hk_cur →
      natParts (hatOptAt α τ approx (prefixGraph G m (Nat.le_succ m)) k hk_prev) =
        natParts (hatOptAt α τ approx G k hk_cur) := by
  intro m G k
  induction k with
  | zero =>
    intro hk_prev hk_cur ht_eq
    rw [hatOptAt_zero, hatOptAt_zero, optAt_eq, optAt_eq]
    have hopt_eq : ∀ {t₁ t₂ : ℕ} (h12 : t₁ = t₂) (ht1 : t₁ ≤ m) (ht2 : t₂ ≤ m + 1),
        natParts (hatOptBase (epsOfAlpha α)
          (approx.run t₁ (prefixGraph (prefixGraph G m (Nat.le_succ m)) t₁ ht1))) =
        natParts (hatOptBase (epsOfAlpha α) (approx.run t₂ (prefixGraph G t₂ ht2))) := by
      intro t₁ t₂ h12 ht1 ht2
      subst h12
      have hGeq : prefixGraph (prefixGraph G m (Nat.le_succ m)) t₁ ht1 =
          prefixGraph G t₁ ht2 := by ext u v; simp [prefixGraph_adj]
      rw [hGeq]
    exact hopt_eq ht_eq _ _
  | succ k' ih =>
    intro hk_prev hk_cur ht_eq
    have hpre := updateTimes_isPrefix_succ α τ approx G
    have hk'_prev : k' < (updateTimes α τ approx (prefixGraph G m (Nat.le_succ m))).length :=
      Nat.lt_of_succ_lt hk_prev
    have hk'_cur : k' < (updateTimes α τ approx G).length := Nat.lt_of_succ_lt hk_cur
    have ht'_eq : (updateTimes α τ approx (prefixGraph G m (Nat.le_succ m)))[k']'hk'_prev =
        (updateTimes α τ approx G)[k']'hk'_cur := List.IsPrefix.getElem hpre hk'_prev
    have hih := ih hk'_prev hk'_cur ht'_eq
    rw [hatOptAt_succ, hatOptAt_succ, optAt_eq, optAt_eq]
    have hstep_eq : ∀ {t₁ t₂ : ℕ} (h12 : t₁ = t₂) (ht1 : t₁ ≤ m) (ht2 : t₂ ≤ m + 1)
        (P₁ P₂ : Finset (Finset ℕ)), P₁ = P₂ →
        natParts (hatOptStep (epsOfAlpha α) P₁
          (approx.run t₁ (prefixGraph (prefixGraph G m (Nat.le_succ m)) t₁ ht1))) =
        natParts (hatOptStep (epsOfAlpha α) P₂ (approx.run t₂ (prefixGraph G t₂ ht2))) := by
      intro t₁ t₂ h12 ht1 ht2 P₁ P₂ hP
      subst h12; subst hP
      have hGeq : prefixGraph (prefixGraph G m (Nat.le_succ m)) t₁ ht1 =
          prefixGraph G t₁ ht2 := by ext u v; simp [prefixGraph_adj]
      rw [hGeq]
    exact hstep_eq ht_eq _ _ _ _ hih

/-- Helper: `natParts (hatOptAt k)` depends only on `k`, not on the proof `hk`. -/
private theorem natParts_hatOptAt_congr (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) {k₁ k₂ : ℕ} (h12 : k₁ = k₂)
    (hk₁ : k₁ < (updateTimes α τ approx G).length)
    (hk₂ : k₂ < (updateTimes α τ approx G).length) :
    natParts (hatOptAt α τ approx G k₁ hk₁) = natParts (hatOptAt α τ approx G k₂ hk₂) := by
  subst h12; rfl

/-- Core inductive invariant linking `denseState` to `forestClustering 0` and `hatOptAt` at every
prefix length `n` (proves `lemma:dense=F`). -/
private theorem denseState_eq_forest_aux (α τ : ℝ) (approx : ApproxOpt α) :
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (hK : 0 < (updateTimes α τ approx G).length),
      let st := denseState α τ approx G
      let tK := (updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by omega)
      let htK : tK ≤ n := by
        have hlast := lastUpdateTime_eq_lastT α τ approx G hK
        change tK = st.lastT at hlast
        rw [hlast]; exact st.hlast
      st.lastHatParts =
        natParts (hatOptAt α τ approx G ((updateTimes α τ approx G).length - 1) (by omega)) ∧
      (∀ u v : Fin tK,
        st.clustering.part (Fin.castLE htK u) = st.clustering.part (Fin.castLE htK v) ↔
          treeRootOf α τ approx G hK 0 hK u = treeRootOf α τ approx G hK 0 hK v) ∧
      (∀ u : Fin tK,
        let r := treeRootOf α τ approx G hK 0 hK u
        if r.1 = (updateTimes α τ approx G).length - 1 then st.repr (Fin.castLE htK u) = some r.2
        else st.repr (Fin.castLE htK u) = none) := by
  intro n
  induction n with
  | zero =>
    intro G hK
    have hz := updateTimes_zero α τ approx G
    rw [hz] at hK; simp at hK
  | succ m ih =>
    intro G hK
    let Gprev := prefixGraph G m (Nat.le_succ m)
    let st := denseState α τ approx Gprev
    let st' := denseState α τ approx G
    have hGeq : prefixGraph G (m + 1) (le_refl _) = G := by ext u v; simp [prefixGraph_adj]
    rcases denseState_succ_cases α τ approx G with
      ⟨hzero, htimes', hlast', hclust', hhat', hrepr'⟩ |
      ⟨hzero, htimes', hlast', hclust', hhat', hrepr'⟩ |
      ⟨htimes', hlast', hclust', hhat', hrepr'⟩
    · -- Branch 1: first update time! st.lastT = 0, so st.times = [] and ts = [m + 1].
      have hzero' : st.lastT = 0 := hzero
      have hts_empty : st.times = [] := by
        cases hts : st.times with
        | nil => rfl
        | cons x xs =>
          exfalso
          have hlast := (updateTimes_props α τ approx Gprev).2.2.1
          have hmem := (updateTimes_props α τ approx Gprev).2.1
          have hge1 := (hmem _ (by rw [hts]; exact List.getLast_mem (List.cons_ne_nil x xs))).1
          rw [hts, List.getLast?_eq_some_getLast (List.cons_ne_nil x xs),
            Option.getD_some] at hlast
          change _ = st.lastT at hlast
          omega
      have hts_eq : updateTimes α τ approx G = [m + 1] := by
        rw [updateTimes_eq_times, htimes', hts_empty]; rfl
      have hlen : (updateTimes α τ approx G).length = 1 := by rw [hts_eq]; rfl
      have hhat0 : natParts (hatOptAt α τ approx G 0 hK) =
          natParts (hatOptBase (epsOfAlpha α) (approx.run (m + 1) G)) := by
        rw [hatOptAt_zero, optAt_eq]
        have haux : ∀ {t : ℕ} (ht : t = m + 1) (htn : t ≤ m + 1),
            natParts (hatOptBase (epsOfAlpha α) (approx.run t (prefixGraph G t htn))) =
              natParts (hatOptBase (epsOfAlpha α) (approx.run (m + 1) G)) := by
          intro t ht htn; subst ht; rw [hGeq]
        exact haux (by simp [hts_eq]) _
      let tK := (updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by omega)
      have htr : ∀ w : Fin tK,
          treeRootOf α τ approx G hK 0 hK w =
            (0, toNatSet ((hatOptBase (epsOfAlpha α) (approx.run (m + 1) G)).part
              ⟨w.val, by simpa [tK, hts_eq] using w.isLt⟩)) := by
        intro w
        have hw0 : w.val < (updateTimes α τ approx G)[0]'hK := by
          simpa [tK, hts_eq] using w.isLt
        rw [treeRootOf_of_lt α τ approx G hK hK w hw0,
          forestRoot_of_eq_top α τ approx G (by omega)]
        congr 1
        exact toNatSet_part_eq_of_natParts_eq _ _ hhat0 hw0 _
      refine ⟨?_, ?_, ?_⟩
      · change st'.lastHatParts =
          natParts (hatOptAt α τ approx G ((updateTimes α τ approx G).length - 1) (by omega))
        rw [hhat', ← hhat0]
        exact natParts_hatOptAt_congr α τ approx G (by omega) hK (by omega)
      · intro u v
        change st'.clustering.part _ = st'.clustering.part _ ↔ _
        rw [hclust', htr u, htr v, Prod.mk.injEq]
        simp only [true_and, (toNatSet_injective _).eq_iff]
        rfl
      · intro u
        dsimp only
        change (if (treeRootOf α τ approx G hK 0 hK u).1 = (updateTimes α τ approx G).length - 1
          then st'.repr _ = some _ else st'.repr _ = none)
        rw [htr u]
        split_ifs with hc
        · rw [hrepr']; rfl
        · exfalso; exact hc (by omega)
    · -- Branch 2: subsequent update time! st.lastT > 0, ts = st.times ++ [m + 1].
      have hts_ne : st.times ≠ [] := by
        intro hemp
        have hlast := (updateTimes_props α τ approx Gprev).2.2.1
        rw [hemp] at hlast; simp at hlast; exact hzero hlast.symm
      have hKprev : 0 < (updateTimes α τ approx Gprev).length := by
        rw [updateTimes_eq_times]; exact List.length_pos_of_ne_nil hts_ne
      obtain ⟨hprev_hat, hprev_clust, hprev_repr⟩ := ih Gprev hKprev
      have hts_eq : updateTimes α τ approx G = st.times ++ [m + 1] := by
        rw [updateTimes_eq_times]; exact htimes'
      have hprev_eq : updateTimes α τ approx Gprev = st.times :=
        updateTimes_eq_times α τ approx Gprev
      have hK_eq : (updateTimes α τ approx G).length = st.times.length + 1 := by
        rw [hts_eq, List.length_append, List.length_singleton]
      have hK_prev_len : (updateTimes α τ approx Gprev).length = st.times.length := by
        rw [hprev_eq]
      let tK := (updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by omega)
      let tKprev :=
        (updateTimes α τ approx Gprev)[(updateTimes α τ approx Gprev).length - 1]'(by omega)
      have hlast_val : tK = m + 1 := by simp [tK, hts_eq]
      have hprev_last : tKprev = st.lastT := lastUpdateTime_eq_lastT α τ approx Gprev hKprev
      have hpre := updateTimes_isPrefix_succ α τ approx G
      have hget_prev : ∀ (j : ℕ) (hj : j < (updateTimes α τ approx Gprev).length),
          (updateTimes α τ approx Gprev)[j]'hj =
            (updateTimes α τ approx G)[j]'(by omega) :=
        fun j hj ↦ List.IsPrefix.getElem hpre hj
      have hnat_prev : ∀ (j : ℕ) (hj : j < (updateTimes α τ approx Gprev).length),
          natParts (hatOptAt α τ approx Gprev j hj) =
            natParts (hatOptAt α τ approx G j (by omega)) :=
        fun j hj ↦ natParts_hatOptAt_prefix α τ approx G j hj (by omega) (hget_prev j hj)
      let hatCur := hatOptStep (epsOfAlpha α) st.lastHatParts (approx.run (m + 1) G)
      have hhatCur_eq : natParts (hatOptAt α τ approx G ((updateTimes α τ approx G).length - 1)
          (by omega)) = natParts hatCur := by
        have hidx : (updateTimes α τ approx G).length - 1 = (st.times.length - 1) + 1 := by omega
        rw [natParts_hatOptAt_congr α τ approx G hidx (by omega) (by omega),
          hatOptAt_succ, optAt_eq]
        have hPeq : natParts (hatOptAt α τ approx G (st.times.length - 1) (by omega)) =
            st.lastHatParts := by
          rw [hprev_hat]
          have h1 := hnat_prev ((updateTimes α τ approx Gprev).length - 1) (by omega)
          rw [h1]
          exact natParts_hatOptAt_congr α τ approx G (by omega) _ _
        have hteq : (updateTimes α τ approx G)[st.times.length - 1 + 1]'(by omega) = m + 1 := by
          have hc : (updateTimes α τ approx G)[st.times.length - 1 + 1]'(by omega) = tK := by
            dsimp only [tK]; congr 1; omega
          exact hc.trans hlast_val
        have haux : ∀ {t : ℕ} (ht : t = m + 1) (htn : t ≤ m + 1) (P : Finset (Finset ℕ)),
            P = st.lastHatParts →
            natParts (hatOptStep (epsOfAlpha α) P (approx.run t (prefixGraph G t htn))) =
              natParts hatCur := by
          intro t ht htn P hP; subst ht; subst hP; rw [hGeq]
        exact haux hteq _ _ hPeq
      have hroot_lift : ∀ (k : ℕ) (hk : k < st.times.length) (A : Finset ℕ),
          let rPrev := forestRoot α τ approx Gprev k A
          forestRoot α τ approx G k A =
            if rPrev.1 = st.times.length - 1 then
              match findHalfContainer hatCur rPrev.2 with
              | some D => (st.times.length, D)
              | none => rPrev
            else rPrev := by
        intro k hk A
        suffices h : ∀ (d k : ℕ) (hk : k < st.times.length) (A : Finset ℕ),
            st.times.length - 1 - k = d →
            let rPrev := forestRoot α τ approx Gprev k A
            forestRoot α τ approx G k A =
              if rPrev.1 = st.times.length - 1 then
                match findHalfContainer hatCur rPrev.2 with
                | some D => (st.times.length, D)
                | none => rPrev
              else rPrev by
          exact h (st.times.length - 1 - k) k hk A rfl
        intro d
        induction d with
        | zero =>
          intro k hk A hd
          have hk_eq : k = st.times.length - 1 := by omega
          subst hk_eq
          have hrPrev : forestRoot α τ approx Gprev (st.times.length - 1) A =
              (st.times.length - 1, A) :=
            forestRoot_of_eq_top α τ approx Gprev (by omega) A
          dsimp only
          rw [hrPrev]
          simp only [↓reduceIte]
          have hnat_top : ∀ h' : st.times.length - 1 + 1 < (updateTimes α τ approx G).length,
              natParts (hatOptAt α τ approx G (st.times.length - 1 + 1) h') = natParts hatCur := by
            intro h'
            rw [natParts_hatOptAt_congr α τ approx G
              (show st.times.length - 1 + 1 = (updateTimes α τ approx G).length - 1 by omega)
              h' (by omega)]
            exact hhatCur_eq
          cases hfc : findHalfContainer hatCur A with
          | some D =>
            have hDspec := (findHalfContainer_eq_some_iff hatCur A D).1 hfc
            have hpar : forestParent α τ approx G (st.times.length - 1) A =
                some (st.times.length, D) := by
              rw [forestParent_eq_some_iff]
              refine ⟨by omega, by omega, (hnat_top (by omega)).symm ▸ hDspec.1, hDspec.2⟩
            rw [forestRoot_eq_of_parent α τ approx G hpar,
              forestRoot_of_eq_top α τ approx G (by omega)]
          | none =>
            have hpar : forestParent α τ approx G (st.times.length - 1) A = none := by
              rw [forestParent_eq_none_iff]
              intro h' B hB hhc
              exact (findHalfContainer_eq_none_iff hatCur A).1 hfc B (hnat_top h' ▸ hB) hhc
            exact forestRoot_of_parent_none α τ approx G hpar
        | succ d' ihd =>
          intro k hk A hd
          have hk1 : k + 1 < st.times.length := by omega
          have hk1_prev : k + 1 < (updateTimes α τ approx Gprev).length := by omega
          have hpar_eq : forestParent α τ approx G k A = forestParent α τ approx Gprev k A := by
            cases hp : forestParent α τ approx Gprev k A with
            | none =>
              rw [forestParent_eq_none_iff] at hp ⊢
              intro _ B hB hhc
              exact hp hk1_prev B (hnat_prev (k + 1) hk1_prev ▸ hB) hhc
            | some q =>
              rcases q with ⟨k', B⟩
              obtain ⟨_, rfl, hB, hhc⟩ := (forestParent_eq_some_iff α τ approx Gprev k A k' B).1 hp
              rw [forestParent_eq_some_iff]
              exact ⟨by omega, rfl, hnat_prev (k + 1) hk1_prev ▸ hB, hhc⟩
          cases hp : forestParent α τ approx Gprev k A with
          | none =>
            have hrPrev := forestRoot_of_parent_none α τ approx Gprev hp
            have hrCur := forestRoot_of_parent_none α τ approx G (hpar_eq.trans hp)
            dsimp only
            rw [hrPrev, hrCur]
            have hne : k ≠ st.times.length - 1 := by omega
            simp [hne]
          | some q =>
            rcases q with ⟨k', B⟩
            obtain ⟨_, rfl, _, _⟩ := (forestParent_eq_some_iff α τ approx Gprev k A k' B).1 hp
            dsimp only
            rw [forestRoot_eq_of_parent α τ approx Gprev hp,
              forestRoot_eq_of_parent α τ approx G (hpar_eq.trans hp)]
            exact ihd (k + 1) hk1 B (by omega)
      -- Evaluate treeRootOf on G for every u : Fin tK without generalize_proofs!
      have htree_eval : ∀ u : Fin tK,
          if hu : u.val < st.lastT then
            let u' : Fin tKprev := ⟨u.val, by rw [hprev_last]; exact hu⟩
            let rPrev := treeRootOf α τ approx Gprev hKprev 0 hKprev u'
            treeRootOf α τ approx G hK 0 hK u =
              if rPrev.1 = st.times.length - 1 then
                match findHalfContainer hatCur rPrev.2 with
                | some D => (st.times.length, D)
                | none => rPrev
              else rPrev
          else
            treeRootOf α τ approx G hK 0 hK u =
              (st.times.length, toNatSet (hatCur.part
                ⟨u.val, by rw [← hlast_val]; exact u.isLt⟩)) := by
        intro u
        split_ifs with hu
        · let u' : Fin tKprev := ⟨u.val, by rw [hprev_last]; exact hu⟩
          have hu'lt : u.val < tKprev := by rw [hprev_last]; exact hu
          obtain ⟨hk1, _, hlt1, hmin1⟩ := levelOf_spec hKprev hu'lt
          obtain ⟨hk2, _, hlt2, hmin2⟩ := levelOf_spec hK u.isLt
          have hlev_eq : levelOf (updateTimes α τ approx G) 0 u.val =
              levelOf (updateTimes α τ approx Gprev) 0 u.val := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hk2' : levelOf (updateTimes α τ approx G) 0 u.val <
                  (updateTimes α τ approx Gprev).length := by omega
              have hlt2' : u.val < (updateTimes α τ approx Gprev)[
                  levelOf (updateTimes α τ approx G) 0 u.val]'hk2' := by
                rw [hget_prev _ hk2']; exact hlt2
              have := hmin1 _ hk2' (Nat.zero_le _) hlt; omega
            · have hle_u := hmin2 _ (by omega) (Nat.zero_le _) hgt
              rw [← hget_prev _ hk1] at hle_u
              omega
          let k := levelOf (updateTimes α τ approx Gprev) 0 u.val
          have hk_cur : k < (updateTimes α τ approx G).length := by omega
          have hlt_cur : u.val < (updateTimes α τ approx G)[k]'hk_cur := by
            rw [← hget_prev k hk1]; exact hlt1
          have h1 := treeRootOf_eq_of_level α τ approx G hK hK u hk_cur hlt_cur hlev_eq
          have h2 := treeRootOf_eq_of_level α τ approx Gprev hKprev hKprev u' hk1 hlt1 rfl
          dsimp only
          rw [h1, h2]
          have hpart_same := toNatSet_part_eq_of_natParts_eq _ _ (hnat_prev k hk1).symm hlt_cur hlt1
          rw [hpart_same]
          exact hroot_lift k (by omega) _
        · have huge : tKprev ≤ u.val := by rw [hprev_last]; omega
          obtain ⟨hk2, _, hlt2, _⟩ := levelOf_spec hK u.isLt
          have hlev_top : levelOf (updateTimes α τ approx G) 0 u.val = st.times.length := by
            by_contra hne
            have hlt_len : levelOf (updateTimes α τ approx G) 0 u.val <
                (updateTimes α τ approx Gprev).length := by omega
            have hle_last : (updateTimes α τ approx G)[
                levelOf (updateTimes α τ approx G) 0 u.val]'hk2 ≤ tKprev := by
              rw [← hget_prev _ hlt_len]
              by_cases hEq : levelOf (updateTimes α τ approx G) 0 u.val =
                  (updateTimes α τ approx Gprev).length - 1
              · exact le_of_eq (by dsimp only [tKprev]; congr 1)
              · exact le_of_lt (updateTimes_getElem_lt α τ approx Gprev
                  hlt_len (by omega) (by omega))
            omega
          have htop_idx : (updateTimes α τ approx G).length - 1 = st.times.length := by omega
          have hlt_top : u.val < tK := u.isLt
          rw [treeRootOf_eq_of_level α τ approx G hK hK u (by omega) hlt_top
            (hlev_top.trans htop_idx.symm), forestRoot_top]
          refine Prod.ext htop_idx ?_
          exact toNatSet_part_eq_of_natParts_eq _ _ hhatCur_eq hlt_top
            (by rw [← hlast_val]; exact u.isLt)
      -- Now all 3 conjuncts follow immediately!
      refine ⟨?_, ?_, ?_⟩
      · change st'.lastHatParts =
          natParts (hatOptAt α τ approx G ((updateTimes α τ approx G).length - 1) (by omega))
        rw [hhat', hhatCur_eq]
      · intro u v
        change st'.clustering.part _ = st'.clustering.part _ ↔ _
        rw [hclust', part_clusteringOfLabel_eq_iff]
        have huE := htree_eval u
        have hvE := htree_eval v
        have hlbl : ∀ (w : Fin tK) (hwle : tK ≤ m + 1),
            let w' : Fin (m + 1) := Fin.castLE hwle w
            let root := treeRootOf α τ approx G hK 0 hK w
            (if hv' : w'.val < st.lastT then
              match st.repr ⟨w'.val, lt_of_lt_of_le hv' st.hlast⟩ with
              | some A =>
                match findHalfContainer hatCur A with
                | some D => Sum.inl D
                | none => Sum.inr (st.clustering.part ⟨w'.val, lt_of_lt_of_le hv' st.hlast⟩)
              | none => Sum.inr (st.clustering.part ⟨w'.val, lt_of_lt_of_le hv' st.hlast⟩)
            else Sum.inl (toNatSet (hatCur.part w'))) =
            if htop : root.1 = st.times.length then Sum.inl root.2
            else Sum.inr (st.clustering.part ⟨w.val, lt_of_lt_of_le (by
              by_contra hge
              have hwe := htree_eval w
              simp only [hge, ↓reduceDIte] at hwe
              exact htop (congrArg Prod.fst hwe)) st.hlast⟩) := by
          intro w hwle
          have hwE := htree_eval w
          by_cases hw : w.val < st.lastT
          · simp only [hw, ↓reduceDIte] at hwE
            simp only [Fin.val_castLE, hw, ↓reduceDIte]
            let w0 : Fin tKprev := ⟨w.val, by rw [hprev_last]; exact hw⟩
            have hrepr_w := hprev_repr w0
            dsimp only at hrepr_w
            have hfin : (⟨w.val, lt_of_lt_of_le hw st.hlast⟩ : Fin m) =
                Fin.castLE (by rw [hprev_last]; exact st.hlast) w0 := Fin.ext rfl
            by_cases htop : (treeRootOf α τ approx Gprev hKprev 0 hKprev w0).1 = st.times.length - 1
            · have htop' : (treeRootOf α τ approx Gprev hKprev 0 hKprev w0).1 =
                  (updateTimes α τ approx Gprev).length - 1 := by omega
              simp only [htop', ↓reduceIte] at hrepr_w
              have htop_hw : (treeRootOf α τ approx Gprev hKprev 0 hKprev
                  ⟨w.val, show w.val < tKprev by rw [hprev_last]; exact hw⟩).1 =
                  st.times.length - 1 := htop
              simp only [htop_hw, ↓reduceIte] at hwE
              rw [hfin, hrepr_w]
              dsimp only
              cases hfc : findHalfContainer hatCur
                  (treeRootOf α τ approx Gprev hKprev 0 hKprev w0).2 with
              | some D =>
                rw [hfc] at hwE
                dsimp only at hwE ⊢
                split_ifs with hc
                · exact congrArg Sum.inl (congrArg Prod.snd hwE).symm
                · exfalso; exact hc (congrArg Prod.fst hwE)
              | none =>
                rw [hfc] at hwE
                dsimp only at hwE ⊢
                have hne : (treeRootOf α τ approx G hK 0 hK w).1 ≠ st.times.length := by
                  rw [hwE]; exact ne_of_lt (by
                    have : (treeRootOf α τ approx Gprev hKprev 0 hKprev w0).1 =
                        st.times.length - 1 := htop
                    omega)
                split_ifs with hc
                · exfalso; exact hne hc
                · exact congrArg Sum.inr (congrArg st.clustering.part hfin.symm)
            · have htop' : (treeRootOf α τ approx Gprev hKprev 0 hKprev w0).1 ≠
                  (updateTimes α τ approx Gprev).length - 1 := by omega
              simp only [htop', ↓reduceIte] at hrepr_w
              have htop_hw : (treeRootOf α τ approx Gprev hKprev 0 hKprev
                  ⟨w.val, show w.val < tKprev by rw [hprev_last]; exact hw⟩).1 ≠
                  st.times.length - 1 := htop
              simp only [htop_hw, ↓reduceIte] at hwE
              rw [hfin, hrepr_w]
              have hlt_len : (treeRootOf α τ approx Gprev hKprev 0 hKprev w0).1 <
                  st.times.length := by
                rw [← hK_prev_len]; unfold treeRootOf
                exact (forestRoot_level_bounds α τ approx Gprev
                  (levelOf_spec hKprev w0.isLt).1 _).2
              have hne : (treeRootOf α τ approx G hK 0 hK w).1 ≠ st.times.length := by
                rw [hwE]; exact ne_of_lt hlt_len
              split_ifs with hc
              · exfalso; exact hne hc
              · dsimp only; exact congrArg Sum.inr (congrArg _ hfin.symm)
          · simp only [hw, ↓reduceDIte] at hwE
            simp only [Fin.val_castLE, hw, ↓reduceDIte, hwE]
            rfl
        have hl_u := hlbl u (le_of_eq hlast_val)
        have hl_v := hlbl v (le_of_eq hlast_val)
        dsimp only at hl_u hl_v ⊢
        refine (Eq.congr hl_u hl_v).trans ?_
        by_cases hru : (treeRootOf α τ approx G hK 0 hK u).1 = st.times.length <;>
          by_cases hrv : (treeRootOf α τ approx G hK 0 hK v).1 = st.times.length
        · simp only [hru, hrv, ↓reduceDIte, Sum.inl.injEq]
          exact ⟨fun h ↦ Prod.ext (hru.trans hrv.symm) h, fun h ↦ congrArg Prod.snd h⟩
        · simp only [hru, hrv, ↓reduceDIte, reduceCtorEq, false_iff]
          intro h; exact hrv (congrArg Prod.fst h.symm |>.trans hru)
        · simp only [hru, hrv, ↓reduceDIte, reduceCtorEq, false_iff]
          intro h; exact hru (congrArg Prod.fst h |>.trans hrv)
        · simp only [hru, hrv, ↓reduceDIte, Sum.inr.injEq]
          have hult : u.val < st.lastT := by
            by_contra hge; simp only [hge, ↓reduceDIte] at huE; exact hru (congrArg Prod.fst huE)
          have hvlt : v.val < st.lastT := by
            by_contra hge; simp only [hge, ↓reduceDIte] at hvE; exact hrv (congrArg Prod.fst hvE)
          let u0 : Fin tKprev := ⟨u.val, by rw [hprev_last]; exact hult⟩
          let v0 : Fin tKprev := ⟨v.val, by rw [hprev_last]; exact hvlt⟩
          have hru_eq : treeRootOf α τ approx G hK 0 hK u =
              treeRootOf α τ approx Gprev hKprev 0 hKprev u0 := by
            simp only [hult, ↓reduceDIte] at huE
            split_ifs at huE with ht
            · cases hfc : findHalfContainer hatCur
                  (treeRootOf α τ approx Gprev hKprev 0 hKprev u0).2 with
              | some D => rw [hfc] at huE; exact (hru (congrArg Prod.fst huE)).elim
              | none => rw [hfc] at huE; exact huE
            · exact huE
          have hrv_eq : treeRootOf α τ approx G hK 0 hK v =
              treeRootOf α τ approx Gprev hKprev 0 hKprev v0 := by
            simp only [hvlt, ↓reduceDIte] at hvE
            split_ifs at hvE with ht
            · cases hfc : findHalfContainer hatCur
                  (treeRootOf α τ approx Gprev hKprev 0 hKprev v0).2 with
              | some D => rw [hfc] at hvE; exact (hrv (congrArg Prod.fst hvE)).elim
              | none => rw [hfc] at hvE; exact hvE
            · exact hvE
          exact (hprev_clust u0 v0).trans (Eq.congr hru_eq.symm hrv_eq.symm)
      · intro u
        have huE := htree_eval u
        have hlen_sub : (updateTimes α τ approx G).length - 1 = st.times.length := by omega
        dsimp only
        change (if (treeRootOf α τ approx G hK 0 hK u).1 = (updateTimes α τ approx G).length - 1
          then st'.repr _ = some _ else st'.repr _ = none)
        rw [hrepr']
        by_cases hu : u.val < st.lastT
        · simp only [hu, ↓reduceDIte] at huE
          have hu' : u.val < (denseState α τ approx (prefixGraph G m (Nat.le_succ m))).lastT := hu
          simp only [Fin.val_castLE, hu', ↓reduceDIte]
          let u0 : Fin tKprev := ⟨u.val, by rw [hprev_last]; exact hu⟩
          have hrepr_u := hprev_repr u0
          dsimp only at hrepr_u
          have hrepr_match :
              (denseState α τ approx (prefixGraph G m (Nat.le_succ m))).repr
                ⟨u.val, lt_of_lt_of_le hu' st.hlast⟩ =
              (denseState α τ approx Gprev).repr
                (Fin.castLE (by rw [hprev_last]; exact st.hlast) u0) := rfl
          rw [hrepr_match]
          by_cases htop : (treeRootOf α τ approx Gprev hKprev 0 hKprev u0).1 = st.times.length - 1
          · have htop' : (treeRootOf α τ approx Gprev hKprev 0 hKprev u0).1 =
                (updateTimes α τ approx Gprev).length - 1 := by omega
            simp only [htop', ↓reduceIte] at hrepr_u
            have htop_hu : (treeRootOf α τ approx Gprev hKprev 0 hKprev
                ⟨u.val, show u.val < tKprev by rw [hprev_last]; exact hu⟩).1 =
                st.times.length - 1 := htop
            simp only [htop_hu, ↓reduceIte] at huE
            rw [hrepr_u]
            dsimp only
            cases hfc : findHalfContainer hatCur
                (treeRootOf α τ approx Gprev hKprev 0 hKprev u0).2 with
            | some D =>
              rw [hfc] at huE
              dsimp only at huE
              rw [huE]
              split_ifs with hc
              · rfl
              · exfalso; exact hc hlen_sub.symm
            | none =>
              rw [hfc] at huE
              dsimp only at huE
              rw [huE]
              split_ifs with hc
              · exfalso; exact (ne_of_lt (show (treeRootOf α τ approx Gprev hKprev 0 hKprev u0).1 <
                  st.times.length by omega)) (hc.trans hlen_sub)
              · rfl
          · have htop' : (treeRootOf α τ approx Gprev hKprev 0 hKprev u0).1 ≠
                (updateTimes α τ approx Gprev).length - 1 := by omega
            simp only [htop', ↓reduceIte] at hrepr_u
            have htop_hu : (treeRootOf α τ approx Gprev hKprev 0 hKprev
                ⟨u.val, show u.val < tKprev by rw [hprev_last]; exact hu⟩).1 ≠
                st.times.length - 1 := htop
            simp only [htop_hu, ↓reduceIte] at huE
            rw [hrepr_u, huE]
            have hlt_len : (treeRootOf α τ approx Gprev hKprev 0 hKprev u0).1 <
                st.times.length := by
              rw [← hK_prev_len]; unfold treeRootOf
              exact (forestRoot_level_bounds α τ approx Gprev
                (levelOf_spec hKprev u0.isLt).1 _).2
            split_ifs with hc
            · exfalso; exact (ne_of_lt hlt_len) (hc.trans hlen_sub)
            · rfl
        · simp only [hu, ↓reduceDIte] at huE
          have hu' : ¬ u.val < (denseState α τ approx (prefixGraph G m (Nat.le_succ m))).lastT := hu
          simp only [Fin.val_castLE, hu', ↓reduceDIte]
          rw [huE]
          split_ifs with hc
          · rfl
          · exfalso; exact hc hlen_sub.symm
    · -- Branch 3: non-update step! st.times unchanged, clustering = extendSingleton st.clustering.
      have hts_eq : updateTimes α τ approx G = updateTimes α τ approx Gprev := by
        rw [updateTimes_eq_times, updateTimes_eq_times]; exact htimes'
      have hKprev : 0 < (updateTimes α τ approx Gprev).length := by simpa [hts_eq] using hK
      obtain ⟨hprev_hat, hprev_clust, hprev_repr⟩ := ih Gprev hKprev
      have hpre := updateTimes_isPrefix_succ α τ approx G
      have hnat_prev : ∀ (j : ℕ) (hj : j < (updateTimes α τ approx Gprev).length),
          natParts (hatOptAt α τ approx Gprev j hj) =
            natParts (hatOptAt α τ approx G j (by simpa [hts_eq] using hj)) :=
        fun j hj ↦ natParts_hatOptAt_prefix α τ approx G j hj (by simpa [hts_eq] using hj)
          (List.IsPrefix.getElem hpre hj)
      have hpar_eq : ∀ k A, forestParent α τ approx G k A = forestParent α τ approx Gprev k A := by
        intro k A
        cases hp : forestParent α τ approx Gprev k A with
        | none =>
          rw [forestParent_eq_none_iff] at hp ⊢
          intro h' B hB hhc
          have hk1 : k + 1 < (updateTimes α τ approx Gprev).length := by simpa [hts_eq] using h'
          exact hp hk1 B (hnat_prev (k + 1) hk1 ▸ hB) hhc
        | some q =>
          rcases q with ⟨k', B⟩
          obtain ⟨hk1, rfl, hB, hhc⟩ := (forestParent_eq_some_iff α τ approx Gprev k A k' B).1 hp
          rw [forestParent_eq_some_iff]
          exact ⟨by simpa [hts_eq] using hk1, rfl, hnat_prev (k + 1) hk1 ▸ hB, hhc⟩
      have hroot_eq : ∀ k A, forestRoot α τ approx G k A = forestRoot α τ approx Gprev k A := by
        intro k A
        unfold forestRoot
        have hlen : (updateTimes α τ approx G).length = (updateTimes α τ approx Gprev).length := by
          rw [hts_eq]
        rw [hlen]
        suffices h : ∀ f k A, forestRootAux α τ approx G f k A =
            forestRootAux α τ approx Gprev f k A from h _ k A
        intro f; induction f with
        | zero => intro _ _; rfl
        | succ f ihf =>
          intro k A; simp only [forestRootAux, hpar_eq]
          cases forestParent α τ approx Gprev k A with
          | none => rfl
          | some p => exact ihf p.1 p.2
      let tK := (updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by omega)
      let tKprev :=
        (updateTimes α τ approx Gprev)[(updateTimes α τ approx Gprev).length - 1]'(by omega)
      have htK_eq : tK = tKprev := by
        have h1 := List.IsPrefix.getElem hpre (show (updateTimes α τ approx Gprev).length - 1 <
          (updateTimes α τ approx Gprev).length by omega)
        have h2 : tK = (updateTimes α τ approx G)[
            (updateTimes α τ approx Gprev).length - 1]'(by simpa [hts_eq] using by omega) := by
          dsimp only [tK]; congr 1; rw [hts_eq]
        exact h2.trans h1.symm
      have htree_eq : ∀ u : Fin tK,
          treeRootOf α τ approx G hK 0 hK u =
            treeRootOf α τ approx Gprev hKprev 0 hKprev
              ⟨u.val, show u.val < tKprev by rw [← htK_eq]; exact u.isLt⟩ := by
        intro u
        let u' : Fin tKprev := ⟨u.val, by rw [← htK_eq]; exact u.isLt⟩
        obtain ⟨hk1, _, hlt1, _⟩ := levelOf_spec hKprev u'.isLt
        let k := levelOf (updateTimes α τ approx Gprev) 0 u.val
        have hk_cur : k < (updateTimes α τ approx G).length := by simpa [hts_eq] using hk1
        have hlt_cur : u.val < (updateTimes α τ approx G)[k]'hk_cur := by
          rw [← List.IsPrefix.getElem hpre hk1]; exact hlt1
        have hlev : levelOf (updateTimes α τ approx G) 0 u.val = k := by simp [k, hts_eq]
        rw [treeRootOf_eq_of_level α τ approx G hK hK u hk_cur hlt_cur hlev,
          treeRootOf_eq_of_level α τ approx Gprev hKprev hKprev u' hk1 hlt1 rfl, hroot_eq]
        congr 1
        exact toNatSet_part_eq_of_natParts_eq _ _ (hnat_prev k hk1).symm hlt_cur hlt1
      have hprev_last : tKprev = st.lastT := lastUpdateTime_eq_lastT α τ approx Gprev hKprev
      have htk_le_m : tK ≤ m := by rw [htK_eq, hprev_last]; exact st.hlast
      refine ⟨?_, ?_, ?_⟩
      · change st'.lastHatParts =
          natParts (hatOptAt α τ approx G ((updateTimes α τ approx G).length - 1) (by omega))
        rw [hhat', hprev_hat, hnat_prev ((updateTimes α τ approx Gprev).length - 1) (by omega)]
        exact natParts_hatOptAt_congr α τ approx G (by rw [hts_eq]) _ _
      · intro u v
        let u' : Fin tKprev := ⟨u.val, by rw [← htK_eq]; exact u.isLt⟩
        let v' : Fin tKprev := ⟨v.val, by rw [← htK_eq]; exact v.isLt⟩
        change st'.clustering.part _ = st'.clustering.part _ ↔ _
        rw [hclust']
        have hcastu : Fin.castLE (le_trans htk_le_m (Nat.le_succ m)) u =
            (Fin.castLE (by rw [hprev_last]; exact st.hlast) u').castSucc := Fin.ext rfl
        have hcastv : Fin.castLE (le_trans htk_le_m (Nat.le_succ m)) v =
            (Fin.castLE (by rw [hprev_last]; exact st.hlast) v').castSucc := Fin.ext rfl
        rw [hcastu, hcastv, part_extendSingleton_castSucc_eq_iff, htree_eq u, htree_eq v]
        exact hprev_clust u' v'
      · intro u
        have hult : u.val < m := lt_of_lt_of_le u.isLt htk_le_m
        let u' : Fin tKprev := ⟨u.val, by rw [← htK_eq]; exact u.isLt⟩
        dsimp only
        change (if (treeRootOf α τ approx G hK 0 hK u).1 = (updateTimes α τ approx G).length - 1
          then st'.repr _ = some _ else st'.repr _ = none)
        rw [htree_eq u, hrepr']
        simp only [Fin.val_castLE, hult, ↓reduceDIte]
        have hrepr_u := hprev_repr u'
        dsimp only at hrepr_u
        have hlen_eq : (updateTimes α τ approx G).length - 1 =
            (updateTimes α τ approx Gprev).length - 1 := by rw [hts_eq]
        have hfin : (⟨u.val, hult⟩ : Fin m) =
            Fin.castLE (by rw [hprev_last]; exact st.hlast) u' := Fin.ext rfl
        rw [hfin]
        by_cases hc : (treeRootOf α τ approx Gprev hKprev 0 hKprev u').1 =
            (updateTimes α τ approx Gprev).length - 1
        · have hc' : (treeRootOf α τ approx Gprev hKprev 0 hKprev
              ⟨u.val, show u.val < tKprev by rw [← htK_eq]; exact u.isLt⟩).1 =
              (updateTimes α τ approx G).length - 1 := hc.trans hlen_eq.symm
          simp only [hc, ↓reduceIte] at hrepr_u
          simp only [hc', ↓reduceIte]
          exact hrepr_u
        · have hc' : (treeRootOf α τ approx Gprev hKprev 0 hKprev
              ⟨u.val, show u.val < tKprev by rw [← htK_eq]; exact u.isLt⟩).1 ≠
              (updateTimes α τ approx G).length - 1 := fun h ↦ hc (h.trans hlen_eq)
          simp only [hc, ↓reduceIte] at hrepr_u
          simp only [hc', ↓reduceIte]
          exact hrepr_u

/-- **Lemma `lemma:dense=F`** (`main.tex:339-343`):
Algorithm `Dense` (`denseAlg`) is a valid online algorithm whose output clustering on `G` agrees
with the forest clustering `ℱ = ℱ_1` on `[0, t_K)` and puts every vertex `v ∈ [t_K, n)` into its
own singleton cluster. -/
public theorem lemma_dense_eq_F (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (hK : 0 < (updateTimes α τ approx G).length) :
    let tK := (updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by omega)
    let htK : tK ≤ n := (updateTimes_mem_large α τ approx G (List.getElem_mem (by omega))).2.choose
    (∀ u v : Fin tK,
      ((denseAlg α τ approx).run n G).part (Fin.castLE htK u) =
        ((denseAlg α τ approx).run n G).part (Fin.castLE htK v) ↔
      (forestClustering α τ approx G hK 0 hK).part u =
        (forestClustering α τ approx G hK 0 hK).part v) ∧
    (∀ v : Fin n, tK ≤ v.val → ((denseAlg α τ approx).run n G).part v = {v}) := by
  intro tK htK
  have h1 := (denseState_eq_forest_aux α τ approx G hK).2.1
  have h2 := (denseState_invariants α τ approx G).1
  have hlast : tK = (denseState α τ approx G).lastT := lastUpdateTime_eq_lastT α τ approx G hK
  refine ⟨fun u v ↦ ?_, fun v hv ↦ ?_⟩
  · rw [denseAlg_run, part_forestClustering_eq_iff]
    exact h1 u v
  · rw [denseAlg_run]
    exact (h2 v (hlast ▸ hv)).1

/-- Cost bound connecting `denseAlg` at time `n` to the cost of `ℱ = ℱ_1` at time `t_K`
(`main.tex:420-428`):
`cost G (denseAlg.run n G) ≤ cost (prefixGraph G t_K) ℱ + (n - t_K).choose 2 + t_K * (n - t_K)`. -/
public theorem cost_denseAlg_le_forest (α τ : ℝ) (approx : ApproxOpt α) {n : ℕ}
    (G : SimpleGraph (Fin n)) (hK : 0 < (updateTimes α τ approx G).length) :
    let tK := (updateTimes α τ approx G)[(updateTimes α τ approx G).length - 1]'(by omega)
    let htK : tK ≤ n := (updateTimes_mem_large α τ approx G (List.getElem_mem (by omega))).2.choose
    cost G ((denseAlg α τ approx).run n G) ≤
      cost (prefixGraph G tK htK) (forestClustering α τ approx G hK 0 hK) +
      (n - tK).choose 2 + tK * (n - tK) := by
  classical
  intro tK htK
  have heq := (lemma_dense_eq_F α τ approx G hK).1
  let C := (denseAlg α τ approx).run n G
  let F := forestClustering α τ approx G hK 0 hK
  let E := (orderedPairs n).filter (fun p ↦ disagrees G C p.1 p.2)
  let E₁ := E.filter (fun p ↦ p.2.val < tK)
  let E₂ := E.filter (fun p ↦ tK ≤ p.1.val)
  let E₃ := E.filter (fun p ↦ p.1.val < tK ∧ tK ≤ p.2.val)
  have hsub : E ⊆ (E₁ ∪ E₂) ∪ E₃ := by
    intro p hp
    simp only [E₁, E₂, E₃, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : p.2.val < tK
    · left; left; exact ⟨hp, h1⟩
    · by_cases h2 : tK ≤ p.1.val
      · left; right; exact ⟨hp, h2⟩
      · right; exact ⟨hp, by omega, by omega⟩
  have hE1 : E₁.card ≤ cost (prefixGraph G tK htK) F := by
    rw [cost_eq_card_filter]
    refine Finset.card_le_card_of_injOn
      (fun p ↦ if h : p.1.val < tK ∧ p.2.val < tK then (⟨p.1.val, h.1⟩, ⟨p.2.val, h.2⟩)
               else (⟨0, (updateTimes_mem_large α τ approx G (List.getElem_mem (by omega))).1⟩,
                     ⟨0, (updateTimes_mem_large α τ approx G (List.getElem_mem (by omega))).1⟩))
      ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, E₁, E, Finset.mem_filter, mem_orderedPairs] at hp
      have h1lt : p.1.val < tK := lt_trans hp.1.1 hp.2
      have h2lt : p.2.val < tK := hp.2
      simp only [h1lt, h2lt, and_self, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter,
        mem_orderedPairs]
      refine ⟨hp.1.1, ?_⟩
      rw [disagrees_iff]
      have hdis := (disagrees_iff G C p.1 p.2).1 hp.1.2
      have hpre := prefixGraph_adj G tK htK ⟨p.1.val, h1lt⟩ ⟨p.2.val, h2lt⟩
      have hpart := heq ⟨p.1.val, h1lt⟩ ⟨p.2.val, h2lt⟩
      have hc1 : Fin.castLE htK ⟨p.1.val, h1lt⟩ = p.1 := Fin.ext rfl
      have hc2 : Fin.castLE htK ⟨p.2.val, h2lt⟩ = p.2 := Fin.ext rfl
      rw [hc1, hc2] at hpre hpart
      change (C.part p.1 = C.part p.2 ↔ F.part ⟨p.1.val, h1lt⟩ = F.part ⟨p.2.val, h2lt⟩) at hpart
      rw [hpre]
      exact hdis.trans hpart.not
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [Finset.mem_coe, E₁, E, Finset.mem_filter, mem_orderedPairs] at hp₁ hp₂
      have h11 : p₁.1.val < tK := lt_trans hp₁.1.1 hp₁.2
      have h21 : p₂.1.val < tK := lt_trans hp₂.1.1 hp₂.2
      simp only [h11, hp₁.2, h21, hp₂.2, and_self, ↓reduceDIte, Prod.mk.injEq, Fin.ext_iff] at hEq
      exact Prod.ext (Fin.ext hEq.1) (Fin.ext hEq.2)
  have hE2 : E₂.card ≤ (n - tK).choose 2 := by
    rcases Nat.eq_or_lt_of_le htK with hEq | hlt_n
    · have hemp : E₂ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        simp only [E₂, Finset.mem_filter] at hp
        have := p.1.isLt; omega
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · rw [← card_orderedPairs (n - tK)]
      refine Finset.card_le_card_of_injOn
        (fun p ↦ if h : tK ≤ p.1.val ∧ tK ≤ p.2.val then
            (⟨p.1.val - tK, by have := p.1.isLt; omega⟩,
             ⟨p.2.val - tK, by have := p.2.isLt; omega⟩)
          else (⟨0, by omega⟩, ⟨0, by omega⟩)) ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, E₂, E, Finset.mem_filter, mem_orderedPairs] at hp
        have h1ge : tK ≤ p.1.val := hp.2
        have h2ge : tK ≤ p.2.val := le_of_lt (lt_of_le_of_lt h1ge hp.1.1)
        simp only [h1ge, h2ge, and_self, ↓reduceDIte, Finset.mem_coe, mem_orderedPairs]
        change p.1.val - tK < p.2.val - tK
        have : p.1.val < p.2.val := hp.1.1
        omega
      · intro p₁ hp₁ p₂ hp₂ hEq
        simp only [Finset.mem_coe, E₂, E, Finset.mem_filter, mem_orderedPairs] at hp₁ hp₂
        have h12 : tK ≤ p₁.2.val := le_of_lt (lt_of_le_of_lt hp₁.2 hp₁.1.1)
        have h22 : tK ≤ p₂.2.val := le_of_lt (lt_of_le_of_lt hp₂.2 hp₂.1.1)
        simp only [hp₁.2, h12, hp₂.2, h22, and_self, ↓reduceDIte, Prod.mk.injEq,
          Fin.ext_iff] at hEq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hE3 : E₃.card ≤ tK * (n - tK) := by
    rcases Nat.eq_or_lt_of_le htK with hEq | hlt_n
    · have hemp : E₃ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        simp only [E₃, Finset.mem_filter] at hp
        have := p.2.isLt; omega
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · have hcard : ((Finset.univ : Finset (Fin tK)) ×ˢ
          (Finset.univ : Finset (Fin (n - tK)))).card = tK * (n - tK) := by simp
      rw [← hcard]
      refine Finset.card_le_card_of_injOn
        (fun p ↦ if h : p.1.val < tK ∧ tK ≤ p.2.val then
            (⟨p.1.val, h.1⟩, ⟨p.2.val - tK, by have := p.2.isLt; omega⟩)
          else (⟨0, (updateTimes_mem_large α τ approx G (List.getElem_mem (by omega))).1⟩,
                ⟨0, by omega⟩)) ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, E₃, E, Finset.mem_filter] at hp
        simp only [hp.2.1, hp.2.2, and_self, ↓reduceDIte, Finset.mem_coe, Finset.mem_product,
          Finset.mem_univ, and_self]
      · intro p₁ hp₁ p₂ hp₂ hEq
        simp only [Finset.mem_coe, E₃, E, Finset.mem_filter] at hp₁ hp₂
        simp only [hp₁.2.1, hp₁.2.2, hp₂.2.1, hp₂.2.2, and_self, ↓reduceDIte, Prod.mk.injEq,
          Fin.ext_iff] at hEq
        exact Prod.ext (Fin.ext hEq.1) (Fin.ext (by omega))
  rw [cost_eq_card_filter]
  have hle := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  change E.card ≤ cost (prefixGraph G tK htK) F + (n - tK).choose 2 + tK * (n - tK)
  omega

end Papers.arxiv_1001_0920
