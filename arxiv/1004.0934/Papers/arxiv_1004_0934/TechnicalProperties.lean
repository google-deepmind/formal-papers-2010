module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ahmad M. A. Alghamdi and Francesco G. Russo, "A generalization of the probability that the
commutator of two group elements is equal to a given element", arXiv:1004.0934 (v5),
https://arxiv.org/abs/1004.0934. Original paper copyright (c) 2010 Ahmad M. A. Alghamdi and
Francesco G. Russo, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Finprod
public import Papers.arxiv_1004_0934.Defs

import Mathlib.Tactic.Group

/-!
# Technical Properties of Generalized Target-Element Commutativity Probability (`arXiv:1004.0934v5`)

Formalization of Section 2 (and Eqs. (2.11)–(2.12)) of Alghamdi and Russo, *A generalization of the
probability that the commutator of two group elements is equal to a given element*
(`arXiv:1004.0934v5`), together with repaired formulations and concrete finite-group counterexamples
inside `namespace Papers.«arxiv-1004.0934»`.

## Main declarations

- **Remark 2.1**: `bipartiteIteratedComm_diag`, `relCommProbAt_one_diag_eq_one_iff`,
  `exists_relCommProbAt_one_one_three_eq_one_and_bipartiteIteratedComm_ne_bot`.
- **Proposition 2.3**: `commutatorSolutionCount_prod`, `relCommProbAt_prod`,
  `commutatorSolutionCount_pi`, `relCommProbAt_pi`.
- **Proposition 2.4**: `commutatorSolutionCount_one_one_inv`, `relCommProbAt_one_one_inv`,
  `commutatorSolutionCount_one_one_comm_of_normal_left`,
  `relCommProbAt_one_one_comm_of_normal_left`, `relCommProbAt_one_one_inv_of_normal_left`,
  `relCommProbAt_one_one_comm_of_normal_right`, `relCommProbAt_one_one_inv_of_normal_right`,
  `exists_relCommProbAt_one_one_two_ne_of_normal`,
  `exists_relCommProbAt_one_two_two_ne_of_normal_left`.
- **Proposition 2.5, Corollaries 2.6–2.8, Remark 2.10, Eqs. (2.11)–(2.12)**:
  `commutatorFiberEquiv`, `natCard_commutatorFiber_eq_of_mem_kConjClass`,
  `natCard_commutatorFiber_eq_zero_of_notMem_kConjClass`, `natCard_commutatorFiber_eq_finsum`,
  `commutatorSolutionCount_succ_succ`, `relCommProbAt_succ_succ`,
  `commutatorSolutionCount_succ_one`, `relCommProbAt_succ_one`, `relCommProbAt_succ_one_top`,
  `relCommProbAt_one_one`, `relCommProbAt_one_one_top`, `relCommProbAt_one_succ_one_top`,
  `relCommProbAt_one_succ_one_top_eq_sum`, `multRelCommProb_succ_top`,
  `commutatorSolutionCount_one_one_two_top_top_three`,
  `relCommProbAt_one_one_two_top_top_three`, `sum_card_centralizer_sq_three`,
  `relCommProbAt_one_one_two_top_top_three_ne_centralizer_sq_sum`,
  `commutatorSolutionCount_one_one_one_top_top_three`,
  `relCommProbAt_one_one_one_top_top_three_ne_div_card`,
  `commutatorSolutionCount_one_two_two_top_top_three`,
  `relCommProbAt_one_two_two_top_top_three`,
  `relCommProbAt_one_two_two_top_top_three_ne_centralizer_sq_sum`.
- **Corollary 2.9**: `relCommProbAt_one_one_one_of_centralizer_eq_bot`,
  `relCommProbAt_one_succ_one_of_centralizer_eq_bot`,
  `exists_relCommProbAt_one_one_two_ne_of_centralizer_eq_bot`,
  `exists_relCommProbAt_one_two_one_ne_of_centralizer_eq_bot`.

## Source correspondence

- `main.tex` (`arXiv:1004.0934v5`):
  - Remark 2.1 → diagonal equivalence & `Equiv.Perm (Fin 8)` `(1, 3)` counterexample.
  - Proposition 2.3 → `commutatorSolutionCount_prod`, `relCommProbAt_prod`, `_pi`.
  - Proposition 2.4 → `(1, 1)` symmetry & `DihedralGroup 3` `(1, 2)`, `(2, 2)` examples.
  - Proposition 2.5, Corollaries 2.6–2.8, Remark 2.10, Eqs. (2.11)–(2.12) → fiber lemmas,
    repaired `(n+1, m+1)` and `m=1` formulas, specializations, and `DihedralGroup 3` `(1, 2)`,
    `(1, 1)`, `(2, 2)` counterexamples.
  - Corollary 2.9 → trivial-centralizer `(1, 1)` and `(n+1, 1)` formulas & `DihedralGroup 3`
    `(1, 2)`, `(2, 1)` counterexamples.

## Formalization notes

- Remark 2.1 holds for `H = K` (`1 ≤ n + m`), `m = 1` (`1 ≤ n`), and `(n, m) = (1, 2)`, but
  fails at `(1, 3)` on `Equiv.Perm (Fin 8)`.
- Proposition 2.3 prose swaps `B, C` (`A, C ≤ E` and `B, D ≤ F` vs `A, B ≤ E` and `C, D ≤ F`).
- Proposition 2.4 holds for `(1, 1)` but fails on `DihedralGroup 3` for `(1, 2)` (both subgroups
  normal) and `(2, 2)` (`H` normal).
- Proposition 2.5 and Eqs. (2.11)–(2.12) fail for `m ≥ 2` on `DihedralGroup 3` (`|C_K(u)|^m`
  miscounts `m`-step fibers, and Eq. (2.11) omits `1 / |H|^n`).
- Corollary 2.9 needs `[x₁, ..., xₙ] ≠ 1`, needs `N₁ = commutatorSolutionCount 1 n 0 H K` when
  `n ≥ 2, m = 1`, and fails for `m ≥ 2` on `DihedralGroup 3`.
-/

public section

namespace Papers.arxiv_1004_0934
open Group

open scoped BigOperators commutatorElement

/-! ### Diagonal equivalence and `(1, 3)` counterexample -/

section RemarkTwoOne

private lemma leftIteratedComm_const_snoc {G : Type*} [Group G] (r : ℕ) (H : Subgroup G) :
    Subgroup.leftIteratedComm (r + 1) (fun _ ↦ H) =
      ⁅Subgroup.leftIteratedComm r (fun _ ↦ H), H⁆ := by
  have hconst : Fin.snoc (fun (_ : Fin (r + 1)) ↦ H) H = (fun (_ : Fin (r + 2)) ↦ H) := by
    funext i
    exact Fin.lastCases (Fin.snoc_last _ _) (fun j ↦ Fin.snoc_castSucc _ _ j) i
  rw [← hconst, Subgroup.leftIteratedComm_snoc]

private lemma iteratedCommRight_leftIteratedComm_const {G : Type*} [Group G] (a : ℕ) :
    ∀ (m : ℕ) (H : Subgroup G),
      subgroupIteratedCommRight (Subgroup.leftIteratedComm a (fun _ ↦ H)) m H =
        Subgroup.leftIteratedComm (a + m) (fun _ ↦ H)
  | 0, _ => rfl
  | m + 1, H => by
      rw [subgroupIteratedCommRight_succ, iteratedCommRight_leftIteratedComm_const a m H,
        ← leftIteratedComm_const_snoc (a + m) H]
      rfl

/-- Diagonal simplification of `bipartiteIteratedComm`: whenever `1 ≤ n + m`,
`bipartiteIteratedComm n m H H = Subgroup.leftIteratedComm (n + m - 1) (fun _ ↦ H)`. -/
theorem bipartiteIteratedComm_diag {G : Type*} [Group G] {n m : ℕ} (hnm : 1 ≤ n + m)
    (H : Subgroup G) :
    bipartiteIteratedComm n m H H = Subgroup.leftIteratedComm (n + m - 1) (fun _ ↦ H) := by
  cases n with
  | zero =>
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
      subst hk
      rw [bipartiteIteratedComm_zero_succ, zero_add, Nat.add_sub_cancel]
  | succ a =>
      rw [bipartiteIteratedComm_succ, iteratedCommRight_leftIteratedComm_const,
        show a + 1 + m - 1 = a + m by omega]

private def finProdEquivAppend (a : ℕ) :
    ∀ (m : ℕ) (α : Type*), (Fin (a + 1) → α) × (Fin m → α) ≃ (Fin (a + m + 1) → α)
  | 0, _ =>
      { toFun := fun p ↦ p.1
        invFun := fun z ↦ (z, Fin.elim0)
        left_inv := fun p ↦ Prod.ext rfl (Subsingleton.elim _ _)
        right_inv := fun _ ↦ rfl }
  | m + 1, α =>
      { toFun := fun p ↦ Fin.snoc (finProdEquivAppend a m α (p.1, Fin.init p.2)) (p.2 (Fin.last m))
        invFun := fun z ↦
          let q := (finProdEquivAppend a m α).symm (Fin.init z)
          (q.1, Fin.snoc q.2 (z (Fin.last _)))
        left_inv := fun p ↦ by
          dsimp only
          simp only [Fin.init_snoc, Fin.snoc_last, Equiv.symm_apply_apply, Fin.snoc_init_self]
        right_inv := fun z ↦ by
          dsimp only
          simp only [Fin.init_snoc, Fin.snoc_last]
          rw [Prod.mk.eta, Equiv.apply_symm_apply, Fin.snoc_init_self] }

private lemma finProdEquivAppend_coe {G : Type*} [Group G] (a : ℕ) :
    ∀ (m : ℕ) {H : Subgroup G} (p : (Fin (a + 1) → H) × (Fin m → H)) (k : Fin (a + m + 1)),
      (finProdEquivAppend a m H p k : G) =
        finProdEquivAppend a m G (fun i ↦ (p.1 i : G), fun j ↦ (p.2 j : G)) k
  | 0, _, _, _ => rfl
  | m + 1, H, p, k => by
      refine Fin.lastCases ?_ ?_ k
      · simp [finProdEquivAppend]
      · intro i
        change (Fin.snoc (α := fun _ ↦ H)
            (finProdEquivAppend a m H (p.1, Fin.init p.2)) (p.2 (Fin.last m)) i.castSucc : G) =
          Fin.snoc (α := fun _ ↦ G)
            (finProdEquivAppend a m G (fun r ↦ (p.1 r : G), Fin.init (fun s ↦ (p.2 s : G))))
            (p.2 (Fin.last m) : G) i.castSucc
        simp only [Fin.snoc_castSucc]
        exact finProdEquivAppend_coe a m (p.1, Fin.init p.2) i

private lemma iteratedTupleComm_eq_leftIteratedComm_append {G : Type*} [Group G] (a : ℕ) :
    ∀ (m : ℕ) (x : Fin (a + 1) → G) (y : Fin m → G),
      iteratedTupleComm (a + 1) m x y = leftIteratedComm (a + m) (finProdEquivAppend a m G (x, y))
  | 0, _, _ => rfl
  | m + 1, x, y => by
      rw [iteratedTupleComm_succ_right,
        iteratedTupleComm_eq_leftIteratedComm_append a m x (Fin.init y)]
      change ⁅leftIteratedComm (a + m) (finProdEquivAppend a m G (x, Fin.init y)),
          y (Fin.last m)⁆ =
        leftIteratedComm (a + m + 1)
          (Fin.snoc (finProdEquivAppend a m G (x, Fin.init y)) (y (Fin.last m)))
      rw [leftIteratedComm_snoc]

private lemma coe_finSnoc {G : Type*} [Group G] {H : Subgroup G} {n : ℕ}
    (p : Fin n → H) (x : H) :
    (fun i : Fin (n + 1) ↦ (Fin.snoc (α := fun _ ↦ H) p x i : G)) =
      Fin.snoc (α := fun _ ↦ G) (fun i ↦ (p i : G)) (x : G) := by
  funext i
  refine Fin.lastCases (by simp) (fun j ↦ ?_) i
  simp only [Fin.snoc_castSucc]

private lemma forall_leftIteratedComm_eq_one_iff {G : Type*} [Group G] (r : ℕ) (H : Subgroup G) :
    (∀ z : Fin (r + 1) → H, leftIteratedComm r (fun i ↦ (z i : G)) = 1) ↔
      Subgroup.leftIteratedComm r (fun _ ↦ H) = ⊥ := by
  cases r with
  | zero =>
      rw [Subgroup.leftIteratedComm_zero, Subgroup.eq_bot_iff_forall]
      refine ⟨fun h x hx ↦ ?_, fun h z ↦ h (z 0 : G) (z 0).2⟩
      simpa only [leftIteratedComm_zero] using h fun _ ↦ ⟨x, hx⟩
  | succ k =>
      have hsub : Subgroup.leftIteratedComm (k + 1) (fun _ ↦ H) =
          Subgroup.iteratedCommutator (k + 1) (fun _ ↦ H) H := by
        rw [leftIteratedComm_const_snoc, Subgroup.iteratedCommutator_succ]
      rw [hsub, Subgroup.iteratedCommutator_const_eq_bot_iff]
      refine ⟨fun hall f z ↦ ?_, fun hall z ↦ ?_⟩
      · have hsnoc := hall (Fin.snoc (α := fun _ ↦ H) f z)
        rw [coe_finSnoc, leftIteratedComm_snoc, ← iteratedElemCommutator_succ] at hsnoc
        exact hsnoc
      · have hinit := hall (Fin.init z) (z (Fin.last (k + 1)))
        rw [iteratedElemCommutator_succ, ← leftIteratedComm_snoc] at hinit
        have hfun : Fin.snoc (α := fun _ ↦ G) (fun i ↦ (Fin.init z i : G))
            (z (Fin.last (k + 1)) : G) = (fun i ↦ (z i : G)) := by
          funext i
          refine Fin.lastCases (by simp) (fun j ↦ by simp [Fin.init_def]) i
        rwa [hfun] at hinit

/-- Diagonal unit-probability criterion: in a finite group `G`, for `1 ≤ n + m` and any
subgroup `H : Subgroup G`, `relCommProbAt 1 n m H H = 1` if and only if
`bipartiteIteratedComm n m H H = ⊥`. -/
theorem relCommProbAt_one_diag_eq_one_iff {G : Type*} [Group G] [Finite G] {n m : ℕ}
    (hnm : 1 ≤ n + m) (H : Subgroup G) :
    relCommProbAt 1 n m H H = 1 ↔ bipartiteIteratedComm n m H H = ⊥ := by
  rw [relCommProbAt_one_eq_one_iff_forall, bipartiteIteratedComm_diag hnm H]
  cases n with
  | zero =>
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
      subst hk
      rw [zero_add, Nat.add_sub_cancel, ← forall_leftIteratedComm_eq_one_iff k H]
      exact ⟨fun h y ↦ by simpa [iteratedTupleComm_zero_succ] using h Fin.elim0 y,
        fun h _ y ↦ by simpa [iteratedTupleComm_zero_succ] using h y⟩
  | succ a =>
      rw [show a + 1 + m - 1 = a + m by omega, ← forall_leftIteratedComm_eq_one_iff (a + m) H]
      refine ⟨fun hall z ↦ ?_, fun hall x y ↦ ?_⟩
      · obtain ⟨p, hp⟩ := (finProdEquivAppend a m H).surjective z
        have hcomm := hall p.1 p.2
        rw [iteratedTupleComm_eq_leftIteratedComm_append] at hcomm
        have hfun : (fun i ↦ (z i : G)) =
            finProdEquivAppend a m G (fun i ↦ (p.1 i : G), fun j ↦ (p.2 j : G)) := by
          funext k
          rw [← hp]
          exact finProdEquivAppend_coe a m p k
        rwa [hfun]
      · rw [iteratedTupleComm_eq_leftIteratedComm_append]
        have hfun : finProdEquivAppend a m G (fun i ↦ (x i : G), fun j ↦ (y j : G)) =
            (fun k ↦ (finProdEquivAppend a m H (x, y) k : G)) := by
          funext k
          exact (finProdEquivAppend_coe a m (x, y) k).symm
        rw [hfun]
        exact hall _

private def permOfInvolution (f : Fin 8 → Fin 8) (hf : ∀ i, f (f i) = i) : Equiv.Perm (Fin 8) :=
  ⟨f, f, hf, hf⟩

private def permH₁ : Equiv.Perm (Fin 8) :=
  permOfInvolution
    (fun | 0 => 4 | 1 => 3 | 2 => 7 | 3 => 1 | 4 => 0 | 5 => 6 | 6 => 5 | 7 => 2) (by decide)

private def permH₂ : Equiv.Perm (Fin 8) :=
  permOfInvolution
    (fun | 0 => 2 | 1 => 6 | 2 => 0 | 3 => 5 | 4 => 7 | 5 => 3 | 6 => 1 | 7 => 4) (by decide)

private def permT : Equiv.Perm (Fin 8) :=
  permOfInvolution
    (fun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 6 | 5 => 7 | 6 => 4 | 7 => 5) (by decide)

private def kleinSubgroup : Subgroup (Equiv.Perm (Fin 8)) where
  carrier := {x | x = 1 ∨ x = permH₁ ∨ x = permH₂ ∨ x = permH₁ * permH₂}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    all_goals first
      | exact Or.inl (Equiv.Perm.ext (by decide))
      | exact Or.inr (Or.inl (Equiv.Perm.ext (by decide)))
      | exact Or.inr (Or.inr (Or.inl (Equiv.Perm.ext (by decide))))
      | exact Or.inr (Or.inr (Or.inr (Equiv.Perm.ext (by decide))))
  inv_mem' := by
    intro a ha
    have hsq : a * a = 1 := by
      rcases ha with rfl | rfl | rfl | rfl <;> exact Equiv.Perm.ext (by decide)
    rwa [inv_eq_iff_mul_eq_one.mpr hsq]

private lemma mem_zpowers_involution {G : Type*} [Group G] {t : G} (ht : t * t = 1) (y : G) :
    y ∈ Subgroup.zpowers t ↔ y = 1 ∨ y = t := by
  constructor
  · rintro ⟨k, rfl⟩
    have h2 : t ^ (2 : ℤ) = 1 := by simpa [sq] using ht
    obtain ⟨q, rfl | rfl⟩ : ∃ q : ℤ, k = 2 * q ∨ k = 2 * q + 1 := ⟨k / 2, by omega⟩
    · exact Or.inl (by simp [zpow_mul, h2])
    · exact Or.inr (by simp [zpow_add, zpow_mul, h2])
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

/-- On `Equiv.Perm (Fin 8)`, there exist nontrivial subgroups `H, K` such that
`relCommProbAt (1 : Equiv.Perm (Fin 8)) 1 3 H K = 1` yet
`bipartiteIteratedComm 1 3 H K ≠ ⊥`. -/
theorem exists_relCommProbAt_one_one_three_eq_one_and_bipartiteIteratedComm_ne_bot :
    ∃ H K : Subgroup (Equiv.Perm (Fin 8)),
      Nontrivial H ∧ Nontrivial K ∧
      relCommProbAt (1 : Equiv.Perm (Fin 8)) 1 3 H K = 1 ∧
      bipartiteIteratedComm 1 3 H K ≠ ⊥ := by
  let H : Subgroup (Equiv.Perm (Fin 8)) := Subgroup.closure {permH₁, permH₂}
  let K : Subgroup (Equiv.Perm (Fin 8)) := Subgroup.zpowers permT
  have ht2 : permT * permT = 1 := Equiv.Perm.ext (by decide)
  have hH_le : H ≤ kleinSubgroup := (Subgroup.closure_le kleinSubgroup).mpr fun x hx ↦ by
    rcases hx with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have hH_nt : Nontrivial H := ⟨⟨1, H.one_mem⟩, ⟨permH₁, Subgroup.subset_closure (by simp)⟩,
    fun heq ↦ absurd (congrArg (fun p : H ↦ (p : Equiv.Perm (Fin 8)) 0) heq) (by decide)⟩
  have hK_nt : Nontrivial K := ⟨⟨1, K.one_mem⟩, ⟨permT, Subgroup.mem_zpowers permT⟩,
    fun heq ↦ absurd (congrArg (fun p : K ↦ (p : Equiv.Perm (Fin 8)) 1) heq) (by decide)⟩
  have hprob : relCommProbAt (1 : Equiv.Perm (Fin 8)) 1 3 H K = 1 := by
    rw [relCommProbAt_one_eq_one_iff_forall]
    intro x y
    rw [iteratedTupleComm_succ_right, iteratedTupleComm_succ_right, iteratedTupleComm_one_one]
    have hx := hH_le (x 0).2
    have hy0 := (mem_zpowers_involution ht2 _).mp (Fin.init (Fin.init y) 0).2
    have hy1 := (mem_zpowers_involution ht2 _).mp (Fin.init y 1).2
    have hy2 := (mem_zpowers_involution ht2 _).mp (y 2).2
    change ⁅⁅⁅(x 0 : Equiv.Perm (Fin 8)), (Fin.init (Fin.init y) 0 : Equiv.Perm (Fin 8))⁆,
      (Fin.init y 1 : Equiv.Perm (Fin 8))⁆, (y 2 : Equiv.Perm (Fin 8))⁆ = 1
    rcases hy0 with h0 | h0; · simp [h0]
    · rcases hy1 with h1 | h1; · simp [h1]
      · rcases hy2 with h2 | h2; · simp [h2]
        · rcases hx with ha | ha | ha | ha
          · simp [ha]
          · rw [ha, h0, h1, h2]; exact Equiv.Perm.ext (by decide)
          · rw [ha, h0, h1, h2]; exact Equiv.Perm.ext (by decide)
          · rw [ha, h0, h1, h2]; exact Equiv.Perm.ext (by decide)
  have hne : bipartiteIteratedComm 1 3 H K ≠ ⊥ := by
    have hmem : ⁅⁅⁅permH₁, permT⁆ * ⁅permH₂, permT⁆, permT⁆, permT⁆ ∈
        bipartiteIteratedComm 1 3 H K := by
      rw [bipartiteIteratedComm_succ_succ_right,
        bipartiteIteratedComm_succ_succ_right, bipartiteIteratedComm_one_one]
      have hh1 : permH₁ ∈ H := Subgroup.subset_closure (by simp)
      have hh2 : permH₂ ∈ H := Subgroup.subset_closure (by simp)
      have ht : permT ∈ K := Subgroup.mem_zpowers permT
      exact Subgroup.commutator_mem_commutator (Subgroup.commutator_mem_commutator
        (Subgroup.mul_mem _ (Subgroup.commutator_mem_commutator hh1 ht)
          (Subgroup.commutator_mem_commutator hh2 ht)) ht) ht
    intro hbot
    rw [hbot, Subgroup.mem_bot] at hmem
    exact absurd (congrArg (fun p : Equiv.Perm (Fin 8) ↦ p 0) hmem) (by decide)
  exact ⟨H, K, hH_nt, hK_nt, hprob, hne⟩

end RemarkTwoOne

/-! ### Direct-product multiplicativity -/

section ProductMultiplicativity

private lemma natCard_subgroup_prod {E F : Type*} [Group E] [Group F]
    (A : Subgroup E) (C : Subgroup F) : Nat.card ↥(A.prod C) = Nat.card A * Nat.card C := by
  rw [← Nat.card_prod]
  exact Nat.card_congr
    ⟨fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩), fun p ↦ ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Solution-count multiplicativity for binary direct products of subgroups. -/
theorem commutatorSolutionCount_prod {E F : Type*} [Group E] [Group F]
    (e : E) (f : F) (n m : ℕ) (A B : Subgroup E) (C D : Subgroup F) :
    commutatorSolutionCount (e, f) n m (A.prod C) (B.prod D) =
      commutatorSolutionCount e n m A B * commutatorSolutionCount f n m C D := by
  rw [commutatorSolutionCount_def, commutatorSolutionCount_def, commutatorSolutionCount_def,
    ← Nat.card_prod]
  refine Nat.card_congr
    ⟨fun p ↦
      (⟨(fun i ↦ ⟨(p.1.1 i : E × F).1, (p.1.1 i).2.1⟩,
          fun j ↦ ⟨(p.1.2 j : E × F).1, (p.1.2 j).2.1⟩),
        by have h := congrArg (MonoidHom.fst E F) p.2; rwa [map_iteratedTupleComm] at h⟩,
       ⟨(fun i ↦ ⟨(p.1.1 i : E × F).2, (p.1.1 i).2.2⟩,
          fun j ↦ ⟨(p.1.2 j : E × F).2, (p.1.2 j).2.2⟩),
        by have h := congrArg (MonoidHom.snd E F) p.2; rwa [map_iteratedTupleComm] at h⟩),
     fun q ↦
      ⟨(fun i ↦ ⟨((q.1.1.1 i : E), (q.2.1.1 i : F)), (q.1.1.1 i).2, (q.2.1.1 i).2⟩,
        fun j ↦ ⟨((q.1.1.2 j : E), (q.2.1.2 j : F)), (q.1.1.2 j).2, (q.2.1.2 j).2⟩),
       Prod.ext ((map_iteratedTupleComm (MonoidHom.fst E F) n m _ _).trans q.1.2)
         ((map_iteratedTupleComm (MonoidHom.snd E F) n m _ _).trans q.2.2)⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Multiplicativity of `relCommProbAt` over binary direct products of subgroups. -/
theorem relCommProbAt_prod {E F : Type*} [Group E] [Group F]
    (e : E) (f : F) (n m : ℕ) (A B : Subgroup E) (C D : Subgroup F) :
    relCommProbAt (e, f) n m (A.prod C) (B.prod D) =
      relCommProbAt e n m A B * relCommProbAt f n m C D := by
  rw [relCommProbAt_def, relCommProbAt_def, relCommProbAt_def, commutatorSolutionCount_prod,
    natCard_subgroup_prod, natCard_subgroup_prod, div_mul_div_comm, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_mul, mul_pow, mul_pow]
  ring

private lemma natCard_subgroup_pi_univ {ι : Type*} [Fintype ι]
    {G : ι → Type*} [∀ i, Group (G i)] (A : ∀ i, Subgroup (G i)) :
    Nat.card ↥(Subgroup.pi Set.univ A) = ∏ i, Nat.card (A i) := by
  rw [← Nat.card_pi]
  exact Nat.card_congr
    ⟨fun x i ↦ ⟨x.1 i, x.2 i trivial⟩, fun f ↦ ⟨fun i ↦ (f i : G i), fun i _ ↦ (f i).2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Solution-count multiplicativity for finite indexed direct products of subgroups. -/
theorem commutatorSolutionCount_pi {ι : Type*} [Fintype ι]
    {G : ι → Type*} [∀ i, Group (G i)]
    (g : ∀ i, G i) (n m : ℕ) (A B : ∀ i, Subgroup (G i)) :
    commutatorSolutionCount g n m (Subgroup.pi Set.univ A) (Subgroup.pi Set.univ B) =
      ∏ i, commutatorSolutionCount (g i) n m (A i) (B i) := by
  simp_rw [commutatorSolutionCount_def]
  rw [← Nat.card_pi]
  refine Nat.card_congr
    ⟨fun p i ↦
      ⟨(fun k ↦ ⟨(p.1.1 k : ∀ j, G j) i, (p.1.1 k).2 i trivial⟩,
        fun l ↦ ⟨(p.1.2 l : ∀ j, G j) i, (p.1.2 l).2 i trivial⟩),
       by
         have h := congrArg (Pi.evalMonoidHom G i) p.2
         rwa [map_iteratedTupleComm] at h⟩,
     fun q ↦
      ⟨(fun k ↦ ⟨fun i ↦ (q i).1.1 k, fun i _ ↦ ((q i).1.1 k).2⟩,
        fun l ↦ ⟨fun i ↦ (q i).1.2 l, fun i _ ↦ ((q i).1.2 l).2⟩),
       funext fun i ↦
         (map_iteratedTupleComm (Pi.evalMonoidHom G i) n m _ _).trans (q i).2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Multiplicativity of `relCommProbAt` over finite indexed direct products of subgroups. -/
theorem relCommProbAt_pi {ι : Type*} [Fintype ι]
    {G : ι → Type*} [∀ i, Group (G i)]
    (g : ∀ i, G i) (n m : ℕ) (A B : ∀ i, Subgroup (G i)) :
    relCommProbAt g n m (Subgroup.pi Set.univ A) (Subgroup.pi Set.univ B) =
      ∏ i, relCommProbAt (g i) n m (A i) (B i) := by
  simp_rw [relCommProbAt_def, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow,
    ← Nat.cast_prod, ← natCard_subgroup_pi_univ, ← commutatorSolutionCount_pi]

end ProductMultiplicativity

/-! ### `(1, 1)` symmetry -/

section SymmetryAtOneOne

/-- Solution-count symmetry at weight `(1, 1)` with target inversion. -/
theorem commutatorSolutionCount_one_one_inv {G : Type*} [Group G]
    (g : G) (H K : Subgroup G) :
    commutatorSolutionCount g 1 1 H K = commutatorSolutionCount g⁻¹ 1 1 K H := by
  rw [commutatorSolutionCount_def, commutatorSolutionCount_def]
  refine Nat.card_congr
    ⟨fun p ↦ ⟨(p.1.2, p.1.1), by
        have hp : iteratedTupleComm 1 1 (fun i ↦ (p.1.1 i : G)) (fun j ↦ (p.1.2 j : G)) = g := p.2
        rw [iteratedTupleComm_one_one] at hp ⊢; rw [← commutatorElement_inv, hp]⟩,
      fun q ↦ ⟨(q.1.2, q.1.1), by
        have hq : iteratedTupleComm 1 1 (fun i ↦ (q.1.1 i : G)) (fun j ↦ (q.1.2 j : G)) = g⁻¹ :=
          q.2
        rw [iteratedTupleComm_one_one] at hq ⊢; rw [← commutatorElement_inv, hq, inv_inv]⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Target-element symmetry at weight `(1, 1)`:
`relCommProbAt g 1 1 H K = relCommProbAt g⁻¹ 1 1 K H`. -/
theorem relCommProbAt_one_one_inv {G : Type*} [Group G] (g : G) (H K : Subgroup G) :
    relCommProbAt g 1 1 H K = relCommProbAt g⁻¹ 1 1 K H := by
  rw [relCommProbAt_def, relCommProbAt_def, commutatorSolutionCount_one_one_inv, pow_one, pow_one,
    mul_comm (Nat.card H : ℚ)]

/-- When `H` is normal in `G`,
`commutatorSolutionCount g 1 1 H K = commutatorSolutionCount g 1 1 K H`. -/
theorem commutatorSolutionCount_one_one_comm_of_normal_left {G : Type*} [Group G]
    (g : G) (H K : Subgroup G) [H.Normal] :
    commutatorSolutionCount g 1 1 H K = commutatorSolutionCount g 1 1 K H := by
  rw [commutatorSolutionCount_def, commutatorSolutionCount_def]
  refine Nat.card_congr
    ⟨fun p ↦
      ⟨(fun _ ↦ (p.1.2 0)⁻¹,
        fun _ ↦ ⟨(p.1.2 0 : G) * (p.1.1 0 : G) * (p.1.2 0 : G)⁻¹,
          ‹H.Normal›.conj_mem _ (p.1.1 0).2 _⟩), by
        have hp : iteratedTupleComm 1 1 (fun i ↦ (p.1.1 i : G)) (fun j ↦ (p.1.2 j : G)) = g := p.2
        rw [iteratedTupleComm_one_one] at hp ⊢
        calc ⁅((p.1.2 0 : G))⁻¹, (p.1.2 0 : G) * (p.1.1 0 : G) * (p.1.2 0 : G)⁻¹⁆
            = ⁅(p.1.1 0 : G), (p.1.2 0 : G)⁆ := by simp only [commutatorElement_def]; group
          _ = g := hp⟩,
     fun q ↦
      ⟨(fun _ ↦ ⟨(q.1.1 0 : G) * (q.1.2 0 : G) * (q.1.1 0 : G)⁻¹,
          ‹H.Normal›.conj_mem _ (q.1.2 0).2 _⟩,
        fun _ ↦ (q.1.1 0)⁻¹), by
        have hq : iteratedTupleComm 1 1 (fun i ↦ (q.1.1 i : G)) (fun j ↦ (q.1.2 j : G)) = g := q.2
        rw [iteratedTupleComm_one_one] at hq ⊢
        calc ⁅(q.1.1 0 : G) * (q.1.2 0 : G) * (q.1.1 0 : G)⁻¹, ((q.1.1 0 : G))⁻¹⁆
            = ⁅(q.1.1 0 : G), (q.1.2 0 : G)⁆ := by simp only [commutatorElement_def]; group
          _ = g := hq⟩,
     fun p ↦ Subtype.ext (Prod.ext
       (funext fun i ↦ by
         have hi : i = 0 := Fin.eq_zero i; subst hi
         exact Subtype.ext (by simp only [InvMemClass.coe_inv]; group))
       (funext fun j ↦ by
         have hj : j = 0 := Fin.eq_zero j; subst hj; exact Subtype.ext (inv_inv _))),
     fun q ↦ Subtype.ext (Prod.ext
       (funext fun i ↦ by
         have hi : i = 0 := Fin.eq_zero i; subst hi; exact Subtype.ext (inv_inv _))
       (funext fun j ↦ by
         have hj : j = 0 := Fin.eq_zero j; subst hj
         exact Subtype.ext (by simp only [InvMemClass.coe_inv]; group)))⟩

/-- Subgroup-exchange symmetry at `(1, 1)` when `H` is normal in `G`. -/
theorem relCommProbAt_one_one_comm_of_normal_left {G : Type*} [Group G]
    (g : G) (H K : Subgroup G) [H.Normal] :
    relCommProbAt g 1 1 H K = relCommProbAt g 1 1 K H := by
  rw [relCommProbAt_def, relCommProbAt_def, commutatorSolutionCount_one_one_comm_of_normal_left,
    pow_one, pow_one, mul_comm (Nat.card H : ℚ)]

/-- Target-inversion invariance at `(1, 1)` when `H` is normal in `G`. -/
theorem relCommProbAt_one_one_inv_of_normal_left {G : Type*} [Group G]
    (g : G) (H K : Subgroup G) [H.Normal] :
    relCommProbAt g 1 1 H K = relCommProbAt g⁻¹ 1 1 H K := by
  rw [relCommProbAt_one_one_comm_of_normal_left, relCommProbAt_one_one_inv]

/-- Subgroup-exchange symmetry at `(1, 1)` when `K` is normal in `G`. -/
theorem relCommProbAt_one_one_comm_of_normal_right {G : Type*} [Group G]
    (g : G) (H K : Subgroup G) [K.Normal] :
    relCommProbAt g 1 1 H K = relCommProbAt g 1 1 K H := by
  rw [relCommProbAt_one_one_inv, relCommProbAt_one_one_inv_of_normal_left, inv_inv]

/-- Target-inversion invariance at `(1, 1)` when `K` is normal in `G`. -/
theorem relCommProbAt_one_one_inv_of_normal_right {G : Type*} [Group G]
    (g : G) (H K : Subgroup G) [K.Normal] :
    relCommProbAt g 1 1 H K = relCommProbAt g⁻¹ 1 1 H K := by
  rw [relCommProbAt_one_one_comm_of_normal_right, relCommProbAt_one_one_inv]

end SymmetryAtOneOne

/-! ### Centralizer-sum fiber formulas and specializations -/

section CentralizerSumFormulas

/-- Bijection between the nonempty fiber `{k : K // ⁅u, (k : G)⁆ = g}` and the `K`-centralizer
`↥(K ⊓ Subgroup.centralizer {u})`, sending `k` to `k₀⁻¹ * k`. -/
@[expose]
def commutatorFiberEquiv {G : Type*} [Group G] {u g : G} {K : Subgroup G}
    (k₀ : {k : K // ⁅u, (k : G)⁆ = g}) :
    {k : K // ⁅u, (k : G)⁆ = g} ≃ ↥(K ⊓ Subgroup.centralizer {u}) where
  toFun k := ⟨k₀.1⁻¹ * k.1,
    Subgroup.mul_mem _ (Subgroup.inv_mem _ k₀.1.2) k.1.2,
    Subgroup.mem_centralizer_singleton_iff.mpr <| by
      have hk0 : ⁅u, (k₀.1 : G)⁆ = g := k₀.2
      have hk : ⁅u, (k.1 : G)⁆ = g := k.2
      have hconj : (k₀.1 : G) * u * (k₀.1 : G)⁻¹ = (k.1 : G) * u * (k.1 : G)⁻¹ := by
        calc (k₀.1 : G) * u * (k₀.1 : G)⁻¹
            = (u⁻¹ * ⁅u, (k₀.1 : G)⁆)⁻¹ := by simp only [commutatorElement_def]; group
          _ = (u⁻¹ * ⁅u, (k.1 : G)⁆)⁻¹ := by rw [hk0, hk]
          _ = (k.1 : G) * u * (k.1 : G)⁻¹ := by simp only [commutatorElement_def]; group
      simp only [InvMemClass.coe_inv]
      calc ((k₀.1 : G)⁻¹ * (k.1 : G)) * u
          = (k₀.1 : G)⁻¹ * ((k.1 : G) * u * (k.1 : G)⁻¹) * (k.1 : G) := by group
        _ = (k₀.1 : G)⁻¹ * ((k₀.1 : G) * u * (k₀.1 : G)⁻¹) * (k.1 : G) := by rw [← hconj]
        _ = u * ((k₀.1 : G)⁻¹ * (k.1 : G)) := by group⟩
  invFun c := ⟨k₀.1 * ⟨(c : G), c.2.1⟩, by
    have hcu : (c : G) * u = u * (c : G) := Subgroup.mem_centralizer_singleton_iff.mp c.2.2
    have hcuinv : (c : G) * u⁻¹ * (c : G)⁻¹ = u⁻¹ := by
      calc (c : G) * u⁻¹ * (c : G)⁻¹ = ((c : G) * u * (c : G)⁻¹)⁻¹ := by group
        _ = (u * (c : G) * (c : G)⁻¹)⁻¹ := by rw [hcu]
        _ = u⁻¹ := by group
    calc ⁅u, ((k₀.1 * ⟨(c : G), c.2.1⟩ : K) : G)⁆
        = u * (k₀.1 : G) * ((c : G) * u⁻¹ * (c : G)⁻¹) * (k₀.1 : G)⁻¹ := by
            simp only [commutatorElement_def, Subgroup.coe_mul]; group
      _ = u * (k₀.1 : G) * u⁻¹ * (k₀.1 : G)⁻¹ := by rw [hcuinv]
      _ = ⁅u, (k₀.1 : G)⁆ := by simp only [commutatorElement_def]
      _ = g := k₀.2⟩
  left_inv k := by apply Subtype.ext; apply Subtype.ext; simp
  right_inv c := Subtype.ext (by simp)

private lemma commutator_eq_iff_conj_eq {G : Type*} [Group G] (u g k : G) :
    ⁅u, k⁆ = g ↔ k * u * k⁻¹ = g⁻¹ * u := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc k * u * k⁻¹ = (u⁻¹ * ⁅u, k⁆)⁻¹ := by simp only [commutatorElement_def]; group
      _ = g⁻¹ * u := by rw [h]; group
  · calc ⁅u, k⁆ = u * (k * u * k⁻¹)⁻¹ := by simp only [commutatorElement_def]; group
      _ = g := by rw [h]; group

/-- When `g⁻¹ * u ∈ kConjClass K u`, the fiber `{k : K // ⁅u, (k : G)⁆ = g}` has the same
cardinality as `K ⊓ Subgroup.centralizer {u}`. -/
theorem natCard_commutatorFiber_eq_of_mem_kConjClass {G : Type*} [Group G]
    {u g : G} {K : Subgroup G} (h : g⁻¹ * u ∈ kConjClass K u) :
    Nat.card {k : K // ⁅u, (k : G)⁆ = g} = Nat.card ↥(K ⊓ Subgroup.centralizer {u}) := by
  obtain ⟨k₀, hk₀⟩ := (mem_kConjClass_iff).mp h
  exact Nat.card_congr (commutatorFiberEquiv ⟨k₀, (commutator_eq_iff_conj_eq u g k₀).mpr hk₀⟩)

/-- When `g⁻¹ * u ∉ kConjClass K u`, the fiber `{k : K // ⁅u, (k : G)⁆ = g}` is empty. -/
theorem natCard_commutatorFiber_eq_zero_of_notMem_kConjClass {G : Type*} [Group G]
    {u g : G} {K : Subgroup G} (h : g⁻¹ * u ∉ kConjClass K u) :
    Nat.card {k : K // ⁅u, (k : G)⁆ = g} = 0 := by
  rw [Nat.card_eq_zero]
  exact Or.inl <| (isEmpty_subtype _).2 fun k hk ↦
    h ((mem_kConjClass_iff).mpr ⟨k, (commutator_eq_iff_conj_eq u g k).mp hk⟩)

/-- Unconditional `finsum` formula for the single-step commutator fiber cardinality. -/
theorem natCard_commutatorFiber_eq_finsum {G : Type*} [Group G] (u g : G) (K : Subgroup G) :
    Nat.card {k : K // ⁅u, (k : G)⁆ = g} =
      ∑ᶠ (_ : g⁻¹ * u ∈ kConjClass K u), Nat.card ↥(K ⊓ Subgroup.centralizer {u}) := by
  classical
  rw [finsum_eq_if]
  split_ifs with h
  · exact natCard_commutatorFiber_eq_of_mem_kConjClass h
  · exact natCard_commutatorFiber_eq_zero_of_notMem_kConjClass h

/-- Repaired general solution-count formula for `(n + 1, m + 1)` in a finite group `G`. -/
theorem commutatorSolutionCount_succ_succ {G : Type*} [Group G] [Finite G]
    (g : G) (n m : ℕ) (H K : Subgroup G) :
    commutatorSolutionCount g (n + 1) (m + 1) H K =
      ∑ᶠ (p : (Fin (n + 1) → H) × (Fin m → K))
        (_ : g⁻¹ * iteratedTupleComm (n + 1) m (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)) ∈
          kConjClass K
            (iteratedTupleComm (n + 1) m (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)))),
        Nat.card ↥(K ⊓ Subgroup.centralizer
          {iteratedTupleComm (n + 1) m (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G))}) := by
  classical
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite K
  have heqv : {q : (Fin (n + 1) → H) × (Fin (m + 1) → K) //
        iteratedTupleComm (n + 1) (m + 1) (fun i ↦ (q.1 i : G)) (fun j ↦ (q.2 j : G)) = g} ≃
      Σ p : (Fin (n + 1) → H) × (Fin m → K),
        {z : K // ⁅iteratedTupleComm (n + 1) m (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)),
          (z : G)⁆ = g} :=
    ⟨fun q ↦ ⟨(q.1.1, Fin.init q.1.2), ⟨q.1.2 (Fin.last m), by
        have hq := q.2; rw [iteratedTupleComm_succ_right] at hq; exact hq⟩⟩,
     fun s ↦ ⟨(s.1.1, Fin.snoc (α := fun _ ↦ K) s.1.2 s.2.1), by
        rw [coe_finSnoc, iteratedTupleComm_snoc_right]; exact s.2.2⟩,
     fun q ↦ Subtype.ext (Prod.ext rfl (Fin.snoc_init_self q.1.2)),
     fun ⟨⟨x, y⟩, z, hz⟩ ↦ Sigma.ext (Prod.ext rfl (by simp)) (by
       refine (Subtype.heq_iff_coe_eq (fun _ ↦ by simp)).mpr (Subtype.ext (by simp)))⟩
  rw [commutatorSolutionCount_def, Nat.card_congr heqv, Nat.card_sigma,
    ← finsum_eq_sum_of_fintype]
  refine finsum_congr fun p ↦ natCard_commutatorFiber_eq_finsum _ g K

private lemma commutatorSolutionCount_one_succ_succ {G : Type*} [Group G] [Finite G]
    (n m : ℕ) (H K : Subgroup G) :
    commutatorSolutionCount (1 : G) (n + 1) (m + 1) H K =
      ∑ᶠ p : (Fin (n + 1) → H) × (Fin m → K),
        Nat.card ↥(K ⊓ Subgroup.centralizer
          {iteratedTupleComm (n + 1) m (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G))}) := by
  rw [commutatorSolutionCount_succ_succ]
  refine finsum_congr fun p ↦ ?_
  have hmem : (1 : G)⁻¹ * iteratedTupleComm (n + 1) m (fun i ↦ (p.1 i : G))
      (fun j ↦ (p.2 j : G)) ∈ kConjClass K
        (iteratedTupleComm (n + 1) m (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G))) := by
    rw [inv_one, one_mul]; exact mem_kConjClass_self
  simp_rw [eq_true hmem, finsum_true]

private lemma cast_finsum_cond {α : Type*} [Finite α] (p : α → Prop) (f : α → ℕ) :
    ((∑ᶠ (x : α) (_ : p x), f x : ℕ) : ℚ) = ∑ᶠ (x : α) (_ : p x), (f x : ℚ) := by
  rw [Nat.cast_finsum]
  exact finsum_congr fun _ ↦ (Nat.castAddMonoidHom ℚ).map_finsum_Prop _

/-- Repaired general probability formula for `(n + 1, m + 1)` in a finite group `G`. -/
theorem relCommProbAt_succ_succ {G : Type*} [Group G] [Finite G]
    (g : G) (n m : ℕ) (H K : Subgroup G) :
    relCommProbAt g (n + 1) (m + 1) H K =
      (∑ᶠ (p : (Fin (n + 1) → H) × (Fin m → K))
        (_ : g⁻¹ * iteratedTupleComm (n + 1) m (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)) ∈
          kConjClass K
            (iteratedTupleComm (n + 1) m (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)))),
        (Nat.card ↥(K ⊓ Subgroup.centralizer
          {iteratedTupleComm (n + 1) m (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G))}) : ℚ)) /
        ((Nat.card H : ℚ) ^ (n + 1) * (Nat.card K : ℚ) ^ (m + 1)) := by
  rw [relCommProbAt_def, commutatorSolutionCount_succ_succ, cast_finsum_cond]

/-- Solution-count formula at right weight `m = 1` in a finite group `G`. -/
theorem commutatorSolutionCount_succ_one {G : Type*} [Group G] [Finite G]
    (g : G) (n : ℕ) (H K : Subgroup G) :
    commutatorSolutionCount g (n + 1) 1 H K =
      ∑ᶠ (x : Fin (n + 1) → H)
        (_ : g⁻¹ * leftIteratedComm n (fun i ↦ (x i : G)) ∈
          kConjClass K (leftIteratedComm n (fun i ↦ (x i : G)))),
        Nat.card ↥(K ⊓ Subgroup.centralizer {leftIteratedComm n (fun i ↦ (x i : G))}) := by
  rw [commutatorSolutionCount_succ_succ g n 0 H K]
  let e : (Fin (n + 1) → H) ≃ (Fin (n + 1) → H) × (Fin 0 → K) :=
    ⟨fun x ↦ (x, Fin.elim0), fun p ↦ p.1, fun _ ↦ rfl, fun p ↦ Prod.ext rfl (Subsingleton.elim _ _)⟩
  rw [← finsum_comp_equiv e]
  exact finsum_congr fun x ↦ by simp only [e, Equiv.coe_fn_mk, iteratedTupleComm_succ_zero]

/-- Probability formula at right weight `m = 1` in a finite group `G`. -/
theorem relCommProbAt_succ_one {G : Type*} [Group G] [Finite G]
    (g : G) (n : ℕ) (H K : Subgroup G) :
    relCommProbAt g (n + 1) 1 H K =
      (∑ᶠ (x : Fin (n + 1) → H)
        (_ : g⁻¹ * leftIteratedComm n (fun i ↦ (x i : G)) ∈
          kConjClass K (leftIteratedComm n (fun i ↦ (x i : G)))),
        (Nat.card ↥(K ⊓ Subgroup.centralizer {leftIteratedComm n (fun i ↦ (x i : G))}) : ℚ)) /
        ((Nat.card H : ℚ) ^ (n + 1) * (Nat.card K : ℚ)) := by
  rw [relCommProbAt_def, commutatorSolutionCount_succ_one, cast_finsum_cond, pow_one]

/-- Centralizer-sum formula for `relCommProbAt g (n + 1) 1 H ⊤` in a finite group `G`. -/
theorem relCommProbAt_succ_one_top {G : Type*} [Group G] [Finite G]
    (g : G) (n : ℕ) (H : Subgroup G) :
    relCommProbAt g (n + 1) 1 H ⊤ =
      (∑ᶠ (x : Fin (n + 1) → H)
        (_ : g⁻¹ * leftIteratedComm n (fun i ↦ (x i : G)) ∈
          (ConjClasses.mk (leftIteratedComm n (fun i ↦ (x i : G)))).carrier),
        (Nat.card ↥(Subgroup.centralizer {leftIteratedComm n (fun i ↦ (x i : G))}) : ℚ)) /
        ((Nat.card H : ℚ) ^ (n + 1) * (Nat.card G : ℚ)) := by
  rw [relCommProbAt_succ_one, Nat.card_congr Subgroup.topEquiv.toEquiv]
  simp_rw [kConjClass_top, top_inf_eq]

/-- Centralizer-sum formula at weight `(1, 1)` for `relCommProbAt g 1 1 H K` in a finite group
`G`. -/
theorem relCommProbAt_one_one {G : Type*} [Group G] [Finite G]
    (g : G) (H K : Subgroup G) :
    relCommProbAt g 1 1 H K =
      (∑ᶠ (x : H) (_ : g⁻¹ * (x : G) ∈ kConjClass K (x : G)),
        (Nat.card ↥(K ⊓ Subgroup.centralizer {(x : G)}) : ℚ)) /
        ((Nat.card H : ℚ) * (Nat.card K : ℚ)) := by
  rw [relCommProbAt_succ_one g 0 H K, pow_one]
  let e : H ≃ (Fin 1 → H) := ⟨fun x _ ↦ x, fun f ↦ f 0, fun _ ↦ rfl,
    fun f ↦ funext fun i ↦ by rw [Fin.eq_zero i]⟩
  congr 1; rw [← finsum_comp_equiv e]
  exact finsum_congr fun x ↦ by simp only [e, Equiv.coe_fn_mk, leftIteratedComm_zero]

/-- Centralizer-sum formula at weight `(1, 1)` for `relCommProbAt g 1 1 H ⊤` in a finite group
`G`. -/
theorem relCommProbAt_one_one_top {G : Type*} [Group G] [Finite G]
    (g : G) (H : Subgroup G) :
    relCommProbAt g 1 1 H ⊤ =
      (∑ᶠ (x : H) (_ : g⁻¹ * (x : G) ∈ (ConjClasses.mk (x : G)).carrier),
        (Nat.card ↥(Subgroup.centralizer {(x : G)}) : ℚ)) /
        ((Nat.card H : ℚ) * (Nat.card G : ℚ)) := by
  rw [relCommProbAt_one_one, Nat.card_congr Subgroup.topEquiv.toEquiv]
  simp_rw [kConjClass_top, top_inf_eq]

/-- Unconditional centralizer-sum formula for `relCommProbAt 1 (n + 1) 1 H ⊤` in a finite group
`G`. -/
theorem relCommProbAt_one_succ_one_top {G : Type*} [Group G] [Finite G]
    (n : ℕ) (H : Subgroup G) :
    relCommProbAt 1 (n + 1) 1 H ⊤ =
      (∑ᶠ x : Fin (n + 1) → H,
        (Nat.card ↥(Subgroup.centralizer {leftIteratedComm n (fun i ↦ (x i : G))}) : ℚ)) /
        ((Nat.card H : ℚ) ^ (n + 1) * (Nat.card G : ℚ)) := by
  rw [relCommProbAt_succ_one_top]
  congr 1
  refine finsum_congr fun x ↦ ?_
  have hmem : (1 : G)⁻¹ * leftIteratedComm n (fun i ↦ (x i : G)) ∈
      (ConjClasses.mk (leftIteratedComm n (fun i ↦ (x i : G)))).carrier := by
    rw [inv_one, one_mul]; exact ConjClasses.mem_carrier_mk
  simp_rw [eq_true hmem, finsum_true]

/-- Finite-sum centralizer formula for `relCommProbAt 1 (n + 1) 1 H ⊤` in a finite group `G`. -/
theorem relCommProbAt_one_succ_one_top_eq_sum {G : Type*} [Group G] [Finite G]
    (n : ℕ) (H : Subgroup G) :
    let _ := Fintype.ofFinite H
    relCommProbAt 1 (n + 1) 1 H ⊤ =
      (∑ x : Fin (n + 1) → H,
        (Nat.card ↥(Subgroup.centralizer {leftIteratedComm n (fun i ↦ (x i : G))}) : ℚ)) /
        ((Nat.card H : ℚ) ^ (n + 1) * (Nat.card G : ℚ)) := by
  let _ := Fintype.ofFinite H
  rw [relCommProbAt_one_succ_one_top, finsum_eq_sum_of_fintype]

/-- Centralizer-sum formula for `Group.multRelCommProb (n + 1) H ⊤` in a finite group `G`. -/
theorem multRelCommProb_succ_top {G : Type*} [Group G] [Finite G]
    (n : ℕ) (H : Subgroup G) :
    multRelCommProb (n + 1) H ⊤ =
      (∑ᶠ x : Fin (n + 1) → H,
        (Nat.card ↥(Subgroup.centralizer {leftIteratedComm n (fun i ↦ (x i : G))}) : ℚ)) /
        ((Nat.card H : ℚ) ^ (n + 1) * (Nat.card G : ℚ)) := by
  rw [← relCommProbAt_one_one_right, relCommProbAt_one_succ_one_top]

end CentralizerSumFormulas

/-! ### `DihedralGroup 3` helpers and asymmetric / higher-weight counterexamples -/

section DihedralCounterexamples

open DihedralGroup

private lemma d3_natCard_top : Nat.card ↥(⊤ : Subgroup (DihedralGroup 3)) = 6 := by
  rw [Nat.card_congr Subgroup.topEquiv.toEquiv, DihedralGroup.nat_card]

private lemma d3_top_nontrivial : Nontrivial (⊤ : Subgroup (DihedralGroup 3)) :=
  Finite.one_lt_card_iff_nontrivial.mp (by rw [d3_natCard_top]; decide)

private lemma d3_centralizer_one : Subgroup.centralizer ({1} : Set (DihedralGroup 3)) = ⊤ :=
  Subgroup.centralizer_eq_top_iff_subset.mpr fun _ hx ↦ by
    simp only [Set.mem_singleton_iff] at hx; subst hx
    exact Subgroup.mem_center_iff.mpr fun _ ↦ by simp

private lemma d3_natCard_centralizer_one :
    Nat.card ↥(Subgroup.centralizer ({1} : Set (DihedralGroup 3))) = 6 := by
  rw [d3_centralizer_one, d3_natCard_top]

private lemma d3_mem_zpowers_r_one_iff (g : DihedralGroup 3) :
    g ∈ Subgroup.zpowers (r (1 : ZMod 3)) ↔ ∃ i : ZMod 3, g = r i := by
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨(1 : ZMod 3) * k, by rw [← hk]; dsimp only; rw [r_zpow]⟩,
    fun ⟨i, hi⟩ ↦ ⟨(i.val : ℤ), ?_⟩⟩
  dsimp only; rw [zpow_natCast, r_pow, one_mul, ZMod.natCast_zmod_val, hi]

private lemma d3_zpowers_r_one_normal : (Subgroup.zpowers (r (1 : ZMod 3))).Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  obtain ⟨i, rfl⟩ := (d3_mem_zpowers_r_one_iff n).mp hn
  rcases g with j | j
  · exact (d3_mem_zpowers_r_one_iff _).mpr ⟨i, by simp [r_mul_r, inv_r]⟩
  · exact (d3_mem_zpowers_r_one_iff _).mpr ⟨-i, by simp [sr_mul_r, sr_mul_sr, inv_sr]⟩

private lemma d3_natCard_zpowers_r_one : Nat.card ↥(Subgroup.zpowers (r (1 : ZMod 3))) = 3 := by
  rw [Nat.card_zpowers, orderOf_r_one]

private lemma d3_zpowers_r_one_nontrivial : Nontrivial (Subgroup.zpowers (r (1 : ZMod 3))) :=
  Finite.one_lt_card_iff_nontrivial.mp (by rw [d3_natCard_zpowers_r_one]; decide)

private lemma d3_mem_zpowers_sr_zero_iff (g : DihedralGroup 3) :
    g ∈ Subgroup.zpowers (sr (0 : ZMod 3)) ↔ g = 1 ∨ g = sr 0 :=
  mem_zpowers_involution (sr_mul_self 0) g

private lemma d3_natCard_zpowers_sr_zero :
    Nat.card ↥(Subgroup.zpowers (sr (0 : ZMod 3))) = 2 := by
  rw [Nat.card_zpowers, orderOf_sr]

private lemma d3_zpowers_sr_zero_nontrivial : Nontrivial (Subgroup.zpowers (sr (0 : ZMod 3))) :=
  Finite.one_lt_card_iff_nontrivial.mp (by rw [d3_natCard_zpowers_sr_zero]; decide)

private lemma d3_commutator_mem_zpowers_r_one (x y : DihedralGroup 3) :
    ⁅x, y⁆ ∈ Subgroup.zpowers (r (1 : ZMod 3)) := by
  rw [d3_mem_zpowers_r_one_iff]
  rcases x with i | i <;> rcases y with j | j
  · exact ⟨0, by simp [commutatorElement_def]⟩
  · exact ⟨i + i, by simp [commutatorElement_def]; ring_nf⟩
  · exact ⟨-j - j, by simp [commutatorElement_def]; ring_nf⟩
  · exact ⟨j - i + (j - i), by simp [commutatorElement_def]; ring_nf⟩

private lemma d3_centralizer_r_ne_zero {i : ZMod 3} (hi : i ≠ 0) :
    Subgroup.centralizer ({r i} : Set (DihedralGroup 3)) = Subgroup.zpowers (r (1 : ZMod 3)) := by
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, d3_mem_zpowers_r_one_iff]
  rcases g with j | j
  · exact ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ by simp [r_mul_r, add_comm]⟩
  · refine ⟨fun h ↦ ?_, fun ⟨j', hj'⟩ ↦ by cases hj'⟩
    simp only [r_mul_sr, sr_mul_r, sr.injEq] at h
    have hdec : ∀ a b : ZMod 3, a ≠ 0 → b + a = b - a → False := by decide
    exact (hdec i j hi h).elim

private lemma d3_centralizer_sr (i : ZMod 3) :
    Subgroup.centralizer ({sr i} : Set (DihedralGroup 3)) = Subgroup.zpowers (sr i) := by
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, Subgroup.mem_zpowers_iff]
  constructor
  · intro h
    rcases g with j | j
    · simp only [sr_mul_r, r_mul_sr, sr.injEq] at h
      have hdec : ∀ a b : ZMod 3, a - b = a + b → b = 0 := by decide
      obtain rfl := hdec i j h
      exact ⟨0, by simp [r_zero]⟩
    · simp only [sr_mul_sr, r.injEq] at h
      have hdec : ∀ a b : ZMod 3, a - b = b - a → b = a := by decide
      obtain rfl := hdec i j h
      exact ⟨1, by simp⟩
  · rintro ⟨k, rfl⟩
    exact (Commute.zpow_left rfl k).eq

private lemma d3_natCard_centralizer_r_ne_zero {i : ZMod 3} (hi : i ≠ 0) :
    Nat.card ↥(Subgroup.centralizer ({r i} : Set (DihedralGroup 3))) = 3 := by
  rw [d3_centralizer_r_ne_zero hi, d3_natCard_zpowers_r_one]

private lemma d3_natCard_centralizer_sr (i : ZMod 3) :
    Nat.card ↥(Subgroup.centralizer ({sr i} : Set (DihedralGroup 3))) = 2 := by
  rw [d3_centralizer_sr, Nat.card_zpowers, orderOf_sr]

private lemma d3_inf_sr_zero_centralizer_r_ne_zero {i : ZMod 3} (hi : i ≠ 0) :
    Subgroup.zpowers (sr (0 : ZMod 3)) ⊓ Subgroup.centralizer ({r i} : Set (DihedralGroup 3)) =
      ⊥ := by
  rw [d3_centralizer_r_ne_zero hi, Subgroup.eq_bot_iff_forall]
  intro x ⟨hx1, hx2⟩
  rcases (d3_mem_zpowers_sr_zero_iff x).mp hx1 with rfl | rfl
  · rfl
  · obtain ⟨j, hj⟩ := (d3_mem_zpowers_r_one_iff _).mp hx2; cases hj

private lemma d3_card_commute_eq :
    Nat.card {p : DihedralGroup 3 × DihedralGroup 3 // ⁅p.1, p.2⁆ = 1} = 18 := by
  have heqv : {p : DihedralGroup 3 × DihedralGroup 3 // ⁅p.1, p.2⁆ = 1} ≃
      {p : DihedralGroup 3 × DihedralGroup 3 // Commute p.1 p.2} :=
    ⟨fun p ↦ ⟨p.1, commutatorElement_eq_one_iff_commute.mp p.2⟩,
     fun p ↦ ⟨p.1, commutatorElement_eq_one_iff_commute.mpr p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr heqv, card_commute_odd (by decide)]

private lemma d3_card_noncommute_eq :
    Nat.card {p : DihedralGroup 3 × DihedralGroup 3 // ⁅p.1, p.2⁆ ≠ 1} = 18 := by
  classical
  have h1 : Fintype.card {p : DihedralGroup 3 × DihedralGroup 3 // ⁅p.1, p.2⁆ = 1} = 18 := by
    rw [← Nat.card_eq_fintype_card, d3_card_commute_eq]
  have h2 : Fintype.card (DihedralGroup 3 × DihedralGroup 3) = 36 := by
    rw [Fintype.card_prod, DihedralGroup.card]
  rw [Nat.card_eq_fintype_card]
  change Fintype.card {p : DihedralGroup 3 × DihedralGroup 3 // ¬ (⁅p.1, p.2⁆ = 1)} = 18
  rw [Fintype.card_subtype_compl, h1, h2]

private lemma d3_sum_pairs_split (f : DihedralGroup 3 → ℕ)
    (hr : ∀ i : ZMod 3, i ≠ 0 → f (r i) = f (r 1)) :
    ∑ p : DihedralGroup 3 × DihedralGroup 3, f ⁅p.1, p.2⁆ = 18 * f 1 + 18 * f (r 1) := by
  classical
  let P : DihedralGroup 3 × DihedralGroup 3 → Prop := fun p ↦ ⁅p.1, p.2⁆ = 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P fun p ↦ f ⁅p.1, p.2⁆]
  have hs1 : ∑ p ∈ Finset.univ.filter P, f ⁅p.1, p.2⁆ = 18 * f 1 := by
    rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
      Finset.sum_const, smul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      d3_card_commute_eq]
  have hs2 : ∑ p ∈ Finset.univ.filter (fun p ↦ ¬ P p), f ⁅p.1, p.2⁆ = 18 * f (r 1) := by
    have hcongr : ∑ p ∈ Finset.univ.filter (fun p ↦ ¬ P p), f ⁅p.1, p.2⁆ =
        ∑ _p ∈ Finset.univ.filter (fun p ↦ ¬ P p), f (r 1) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨i, hi⟩ := (d3_mem_zpowers_r_one_iff _).mp (d3_commutator_mem_zpowers_r_one p.1 p.2)
      have hi0 : i ≠ 0 := by
        rintro rfl; exact (Finset.mem_filter.mp hp).2 (by simpa [r_zero] using hi)
      rw [hi, hr i hi0]
    rw [hcongr, Finset.sum_const, smul_eq_mul, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card, d3_card_noncommute_eq]
  rw [hs1, hs2]

private lemma d3_sum_univ_eq (f : DihedralGroup 3 → ℕ) :
    ∑ x : DihedralGroup 3, f x = (∑ j : ZMod 3, f (r j)) + (∑ j : ZMod 3, f (sr j)) := by
  rw [Fintype.sum_equiv equivSum f (Sum.elim (fun j ↦ f (r j)) (fun j ↦ f (sr j)))
    (fun x ↦ by rcases x with j | j <;> rfl), Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]

private def d3_fin1_top_equiv :
    (Fin 1 → (⊤ : Subgroup (DihedralGroup 3))) ≃ DihedralGroup 3 where
  toFun f := (f 0 : DihedralGroup 3)
  invFun g _ := ⟨g, trivial⟩
  left_inv f := funext fun i ↦ by rw [Fin.eq_zero i]
  right_inv _ := rfl

private def d3_fin2_top_equiv :
    (Fin 2 → (⊤ : Subgroup (DihedralGroup 3))) ≃ DihedralGroup 3 × DihedralGroup 3 where
  toFun f := ((f 0 : DihedralGroup 3), (f 1 : DihedralGroup 3))
  invFun q i := ⟨if i = 0 then q.1 else q.2, trivial⟩
  left_inv f := funext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl

private def d3_zpowers_r_one_equiv :
    (Fin 1 → Subgroup.zpowers (r (1 : ZMod 3))) ≃ ZMod 3 where
  toFun p := match (p 0 : DihedralGroup 3) with | r i => i | sr _ => 0
  invFun i _ := ⟨r i, (d3_mem_zpowers_r_one_iff _).mpr ⟨i, rfl⟩⟩
  left_inv p := funext fun i ↦ by
    have hi : i = 0 := Fin.eq_zero i; subst hi
    obtain ⟨a, ha⟩ := (d3_mem_zpowers_r_one_iff _).mp (p 0).2
    exact Subtype.ext (by simp [ha])
  right_inv _ := rfl

private lemma d3_relCommProbAt_one_one_two_zpowers_r_one (H : Subgroup (DihedralGroup 3)) :
    relCommProbAt (1 : DihedralGroup 3) 1 2 H (Subgroup.zpowers (r (1 : ZMod 3))) = 1 := by
  rw [relCommProbAt_one_eq_one_iff_forall]
  intro x y
  rw [iteratedTupleComm_succ_right, iteratedTupleComm_one_one]
  obtain ⟨i, hi⟩ := (d3_mem_zpowers_r_one_iff _).mp
    (d3_commutator_mem_zpowers_r_one (x 0 : DihedralGroup 3) (Fin.init y 0 : DihedralGroup 3))
  obtain ⟨j, hj⟩ := (d3_mem_zpowers_r_one_iff _).mp (y 1).2
  change ⁅⁅(x 0 : DihedralGroup 3), (Fin.init y 0 : DihedralGroup 3)⁆, (y 1 : DihedralGroup 3)⁆ = 1
  rw [hi, hj]
  simp [commutatorElement_def, r_mul_r, inv_r]

private lemma d3_commutatorSolutionCount_top_top_one_two :
    commutatorSolutionCount (1 : DihedralGroup 3) 1 2 ⊤ ⊤ = 162 := by
  classical
  rw [commutatorSolutionCount_one_succ_succ]
  let e := Equiv.prodCongr d3_fin1_top_equiv d3_fin1_top_equiv
  rw [← finsum_comp_equiv e.symm, finsum_eq_sum_of_fintype]
  have hcongr : ∀ q : DihedralGroup 3 × DihedralGroup 3,
      Nat.card ↥((⊤ : Subgroup (DihedralGroup 3)) ⊓ Subgroup.centralizer
        {iteratedTupleComm 1 1 (fun i ↦ ((e.symm q).1 i : DihedralGroup 3))
          (fun j ↦ ((e.symm q).2 j : DihedralGroup 3))}) =
        Nat.card ↥(Subgroup.centralizer ({⁅q.1, q.2⁆} : Set (DihedralGroup 3))) := fun _ ↦ by
    rw [top_inf_eq, iteratedTupleComm_one_one]; rfl
  rw [Finset.sum_congr rfl fun q _ ↦ hcongr q]
  have hsum := d3_sum_pairs_split
    (fun u ↦ Nat.card ↥(Subgroup.centralizer ({u} : Set (DihedralGroup 3))))
    (fun i hi ↦ by
      rw [d3_natCard_centralizer_r_ne_zero hi, d3_natCard_centralizer_r_ne_zero (by decide)])
  rw [d3_natCard_centralizer_one, d3_natCard_centralizer_r_ne_zero (by decide)] at hsum
  exact hsum

private lemma d3_commutatorSolutionCount_r_top_one_two :
    commutatorSolutionCount (1 : DihedralGroup 3) 1 2
      (Subgroup.zpowers (r (1 : ZMod 3))) ⊤ = 90 := by
  classical
  rw [commutatorSolutionCount_one_succ_succ]
  let e := Equiv.prodCongr d3_zpowers_r_one_equiv d3_fin1_top_equiv
  rw [← finsum_comp_equiv e.symm, finsum_eq_sum_of_fintype]
  have hcongr : ∀ q : ZMod 3 × DihedralGroup 3,
      Nat.card ↥((⊤ : Subgroup (DihedralGroup 3)) ⊓ Subgroup.centralizer
        (Singleton.singleton (iteratedTupleComm 1 1
          (fun i ↦ ((e.symm q).1 i : DihedralGroup 3))
          (fun j ↦ ((e.symm q).2 j : DihedralGroup 3))))) =
        Nat.card ↥(Subgroup.centralizer ({⁅r q.1, q.2⁆} : Set (DihedralGroup 3))) := fun _ ↦ by
    rw [top_inf_eq, iteratedTupleComm_one_one]; rfl
  rw [Finset.sum_congr rfl fun q _ ↦ hcongr q]
  have hterm : ∀ q : ZMod 3 × DihedralGroup 3,
      Nat.card ↥(Subgroup.centralizer {⁅r q.1, q.2⁆}) =
        Sum.elim (fun _ ↦ 6) (fun _ ↦ if q.1 = 0 then 6 else 3) (equivSum q.2) := by
    rintro ⟨i, j | j⟩
    · have h1 : ⁅r i, r j⁆ = (1 : DihedralGroup 3) := by simp [commutatorElement_def]
      rw [h1, d3_natCard_centralizer_one]; rfl
    · have h2 : ⁅r i, sr j⁆ = r (i + i) := by simp [commutatorElement_def]; ring_nf
      rw [h2]
      by_cases hi : i = 0
      · subst hi; rw [add_zero, r_zero, d3_natCard_centralizer_one]; rfl
      · have hii : i + i ≠ 0 := by fin_cases i <;> first | exact absurd rfl hi | decide
        rw [d3_natCard_centralizer_r_ne_zero hii]; simp [hi]
  simp_rw [hterm, Fintype.sum_prod_type, d3_sum_univ_eq]; decide

/-- On `DihedralGroup 3`, there exist normal nontrivial subgroups `H, K` with
`relCommProbAt 1 1 2 H K = 1` and `relCommProbAt 1 1 2 K H = 5 / 6` (failing symmetry at
weight `(1, 2)`). -/
theorem exists_relCommProbAt_one_one_two_ne_of_normal :
    ∃ H K : Subgroup (DihedralGroup 3),
      H.Normal ∧ K.Normal ∧ Nontrivial H ∧ Nontrivial K ∧
      relCommProbAt (1 : DihedralGroup 3) 1 2 H K = 1 ∧
      relCommProbAt (1 : DihedralGroup 3) 1 2 K H = 5 / 6 ∧
      relCommProbAt (1 : DihedralGroup 3) 1 2 H K ≠
        relCommProbAt (1 : DihedralGroup 3)⁻¹ 1 2 K H ∧
      relCommProbAt (1 : DihedralGroup 3) 1 2 H K ≠
        relCommProbAt (1 : DihedralGroup 3) 1 2 K H := by
  let H : Subgroup (DihedralGroup 3) := ⊤
  let K : Subgroup (DihedralGroup 3) := Subgroup.zpowers (r (1 : ZMod 3))
  have hHK : relCommProbAt (1 : DihedralGroup 3) 1 2 H K = 1 :=
    d3_relCommProbAt_one_one_two_zpowers_r_one H
  have hKH : relCommProbAt (1 : DihedralGroup 3) 1 2 K H = 5 / 6 := by
    rw [relCommProbAt_def, d3_commutatorSolutionCount_r_top_one_two,
      d3_natCard_zpowers_r_one, d3_natCard_top]
    norm_num
  refine ⟨H, K, inferInstance, d3_zpowers_r_one_normal, d3_top_nontrivial,
    d3_zpowers_r_one_nontrivial, hHK, hKH, ?_, ?_⟩ <;> [rw [inv_one, hHK, hKH]; rw [hHK, hKH]] <;>
    norm_num

private lemma d3_commutatorSolutionCount_top_sr_two_two :
    commutatorSolutionCount (1 : DihedralGroup 3) 2 2
      ⊤ (Subgroup.zpowers (sr (0 : ZMod 3))) = 126 := by
  classical
  let K := Subgroup.zpowers (sr (0 : ZMod 3))
  rw [commutatorSolutionCount_one_succ_succ]
  let eK : (Fin 1 → K) ≃ Bool :=
    ⟨fun f ↦ decide ((f 0 : DihedralGroup 3) = 1),
     fun b _ ↦ if b then ⟨1, Subgroup.one_mem _⟩ else ⟨sr 0, Subgroup.mem_zpowers _⟩,
     fun f ↦ funext fun j ↦ by
        rw [Fin.eq_zero j]
        rcases (d3_mem_zpowers_sr_zero_iff (f 0 : DihedralGroup 3)).mp (f 0).2 with h | h
        · simp only [h, ↓reduceIte, decide_true]; exact Subtype.ext h.symm
        · have hne : sr (0 : ZMod 3) ≠ 1 := by simp [← r_zero]
          simp only [h, hne, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact Subtype.ext h.symm,
     fun b ↦ by cases b <;> simp [← r_zero]⟩
  let e := Equiv.prodCongr d3_fin2_top_equiv eK
  rw [← finsum_comp_equiv e.symm, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  have hcongr : ∀ q : DihedralGroup 3 × DihedralGroup 3,
      (∑ b : Bool, Nat.card ↥(K ⊓ Subgroup.centralizer
        (Singleton.singleton (iteratedTupleComm 2 1
          (fun i ↦ ((e.symm (q, b)).1 i : DihedralGroup 3))
          (fun j ↦ ((e.symm (q, b)).2 j : DihedralGroup 3)))))) =
        Nat.card ↥(K ⊓ Subgroup.centralizer {⁅⁅q.1, q.2⁆, (1 : DihedralGroup 3)⁆}) +
          Nat.card ↥(K ⊓ Subgroup.centralizer {⁅⁅q.1, q.2⁆, sr (0 : ZMod 3)⁆}) := fun q ↦ by
    rw [Fintype.sum_bool, iteratedTupleComm_one_right, Group.iteratedElemCommutator_succ,
      Group.leftIteratedComm_one]
    rfl
  rw [Finset.sum_congr rfl fun q _ ↦ hcongr q]
  have hsum := d3_sum_pairs_split
    (fun u ↦ Nat.card ↥(K ⊓ Subgroup.centralizer {⁅u, (1 : DihedralGroup 3)⁆}) +
      Nat.card ↥(K ⊓ Subgroup.centralizer {⁅u, sr (0 : ZMod 3)⁆}))
    (fun i hi ↦ by
      have h2 : ⁅r i, sr (0 : ZMod 3)⁆ = r (i + i) := by simp [commutatorElement_def]
      have h2' : ⁅r (1 : ZMod 3), sr (0 : ZMod 3)⁆ = r (2 : ZMod 3) := by
        simp [commutatorElement_def]; ring_nf
      have hii : i + i ≠ 0 := by fin_cases i <;> first | exact absurd rfl hi | decide
      rw [commutatorElement_one_right, commutatorElement_one_right, h2, h2',
        d3_inf_sr_zero_centralizer_r_ne_zero hii, d3_inf_sr_zero_centralizer_r_ne_zero (by decide)])
  have htop1 : Nat.card ↥(K ⊓ Subgroup.centralizer {(1 : DihedralGroup 3)}) = 2 := by
    rw [d3_centralizer_one, inf_top_eq, d3_natCard_zpowers_sr_zero]
  have h2' : ⁅r (1 : ZMod 3), sr (0 : ZMod 3)⁆ = r (2 : ZMod 3) := by
    simp [commutatorElement_def]; ring_nf
  rw [hsum, commutatorElement_one_left, commutatorElement_one_left, commutatorElement_one_right,
    h2', htop1, d3_inf_sr_zero_centralizer_r_ne_zero (by decide), Nat.card_unique]

/-- On `DihedralGroup 3`, there exist nontrivial subgroups `H, K` with `H.Normal` such that
`relCommProbAt 1 2 2 H K = 7 / 8` and `relCommProbAt 1 2 2 K H = 1` (failing symmetry at
weight `(2, 2)`). -/
theorem exists_relCommProbAt_one_two_two_ne_of_normal_left :
    ∃ H K : Subgroup (DihedralGroup 3),
      H.Normal ∧ Nontrivial H ∧ Nontrivial K ∧
      relCommProbAt (1 : DihedralGroup 3) 2 2 H K = 7 / 8 ∧
      relCommProbAt (1 : DihedralGroup 3) 2 2 K H = 1 ∧
      relCommProbAt (1 : DihedralGroup 3) 2 2 H K ≠
        relCommProbAt (1 : DihedralGroup 3)⁻¹ 2 2 K H ∧
      relCommProbAt (1 : DihedralGroup 3) 2 2 H K ≠
        relCommProbAt (1 : DihedralGroup 3) 2 2 K H := by
  let H : Subgroup (DihedralGroup 3) := ⊤
  let K : Subgroup (DihedralGroup 3) := Subgroup.zpowers (sr (0 : ZMod 3))
  have hKH : relCommProbAt (1 : DihedralGroup 3) 2 2 K H = 1 := by
    rw [relCommProbAt_one_eq_one_iff_forall]
    intro x y
    rw [iteratedTupleComm_succ_right, iteratedTupleComm_succ_right,
      iteratedTupleComm_succ_zero, Group.leftIteratedComm_one]
    have hx0 := (d3_mem_zpowers_sr_zero_iff (x 0 : DihedralGroup 3)).mp (x 0).2
    have hx1 := (d3_mem_zpowers_sr_zero_iff (x 1 : DihedralGroup 3)).mp (x 1).2
    have hcomm : ⁅(x 0 : DihedralGroup 3), (x 1 : DihedralGroup 3)⁆ = 1 := by
      rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1 <;> simp [h0, h1]
    change ⁅⁅⁅(x 0 : DihedralGroup 3), (x 1 : DihedralGroup 3)⁆,
        (Fin.init y 0 : DihedralGroup 3)⁆, (y 1 : DihedralGroup 3)⁆ = 1
    rw [hcomm, commutatorElement_one_left, commutatorElement_one_left]
  have hHK : relCommProbAt (1 : DihedralGroup 3) 2 2 H K = 7 / 8 := by
    rw [relCommProbAt_def, d3_commutatorSolutionCount_top_sr_two_two,
      d3_natCard_top, d3_natCard_zpowers_sr_zero]; norm_num
  refine ⟨H, K, inferInstance, d3_top_nontrivial, d3_zpowers_sr_zero_nontrivial,
    hHK, hKH, ?_, ?_⟩ <;> [rw [inv_one, hHK, hKH]; rw [hHK, hKH]] <;> norm_num

/-- Solution count at `(1, 2)` on `DihedralGroup 3` with `(⊤, ⊤)` equals `162`. -/
theorem commutatorSolutionCount_one_one_two_top_top_three :
    commutatorSolutionCount (1 : DihedralGroup 3) 1 2 ⊤ ⊤ = 162 :=
  d3_commutatorSolutionCount_top_top_one_two

/-- Probability `relCommProbAt 1 1 2 ⊤ ⊤` on `DihedralGroup 3` equals `3 / 4`. -/
theorem relCommProbAt_one_one_two_top_top_three :
    relCommProbAt (1 : DihedralGroup 3) 1 2 ⊤ ⊤ = 3 / 4 := by
  rw [relCommProbAt_def, d3_commutatorSolutionCount_top_top_one_two, d3_natCard_top]; norm_num

/-- Sum of squared centralizer orders in `DihedralGroup 3` equals `66`. -/
theorem sum_card_centralizer_sq_three :
    ∑ x : DihedralGroup 3, Nat.card ↥(Subgroup.centralizer ({x} : Set (DihedralGroup 3))) ^ 2 =
      66 := by
  have hterm : ∀ x : DihedralGroup 3,
      Nat.card ↥(Subgroup.centralizer ({x} : Set (DihedralGroup 3))) ^ 2 =
        Sum.elim (fun i ↦ if i = 0 then 36 else 9) (fun _ ↦ 4) (equivSum x) := by
    rintro (i | i)
    · by_cases hi : i = 0
      · subst hi
        change Nat.card ↥(Subgroup.centralizer ({1} : Set (DihedralGroup 3))) ^ 2 = _
        rw [d3_natCard_centralizer_one]; rfl
      · simp [hi, d3_natCard_centralizer_r_ne_zero hi]
    · simp [d3_natCard_centralizer_sr]
  simp_rw [hterm, d3_sum_univ_eq]; decide

/-- On `DihedralGroup 3`, `commutatorSolutionCount 1 1 2 ⊤ ⊤ = 162` differs from the sum of
squared centralizer orders `66`, and `relCommProbAt 1 1 2 ⊤ ⊤ = 3 / 4` differs from
`66 / (6 * 6^2) = 11 / 36`. -/
theorem relCommProbAt_one_one_two_top_top_three_ne_centralizer_sq_sum :
    commutatorSolutionCount (1 : DihedralGroup 3) 1 2 ⊤ ⊤ ≠
        ∑ x : DihedralGroup 3, Nat.card ↥(Subgroup.centralizer ({x} : Set (DihedralGroup 3))) ^ 2 ∧
      relCommProbAt (1 : DihedralGroup 3) 1 2 ⊤ ⊤ ≠
        ((∑ x : DihedralGroup 3,
          Nat.card ↥(Subgroup.centralizer ({x} : Set (DihedralGroup 3))) ^ 2 : ℕ) : ℚ) /
          ((Nat.card (DihedralGroup 3) : ℚ) ^ 1 * (Nat.card (DihedralGroup 3) : ℚ) ^ 2) := by
  rw [commutatorSolutionCount_one_one_two_top_top_three, relCommProbAt_one_one_two_top_top_three,
    sum_card_centralizer_sq_three, DihedralGroup.nat_card]
  norm_num

/-- Solution count at `(1, 1)` on `DihedralGroup 3` with `(⊤, ⊤)` equals `18`. -/
theorem commutatorSolutionCount_one_one_one_top_top_three :
    commutatorSolutionCount (1 : DihedralGroup 3) 1 1 ⊤ ⊤ = 18 := by
  rw [commutatorSolutionCount_def]
  have heqv : {p : (Fin 1 → (⊤ : Subgroup (DihedralGroup 3))) ×
        (Fin 1 → (⊤ : Subgroup (DihedralGroup 3))) //
      iteratedTupleComm 1 1 (fun i ↦ (p.1 i : DihedralGroup 3))
        (fun j ↦ (p.2 j : DihedralGroup 3)) = 1} ≃
      {p : DihedralGroup 3 × DihedralGroup 3 // ⁅p.1, p.2⁆ = 1} :=
    ⟨fun p ↦ ⟨(d3_fin1_top_equiv p.1.1, d3_fin1_top_equiv p.1.2), p.2⟩,
     fun q ↦ ⟨(d3_fin1_top_equiv.symm q.1.1, d3_fin1_top_equiv.symm q.1.2), q.2⟩,
     fun p ↦ Subtype.ext (Prod.ext (d3_fin1_top_equiv.symm_apply_apply _)
       (d3_fin1_top_equiv.symm_apply_apply _)),
     fun _ ↦ rfl⟩
  rw [Nat.card_congr heqv, d3_card_commute_eq]

/-- On `DihedralGroup 3`, `relCommProbAt 1 1 1 ⊤ ⊤ = 1 / 2` differs from dividing the solution
count `18` by `|G| = 6` alone (`3`). -/
theorem relCommProbAt_one_one_one_top_top_three_ne_div_card :
    relCommProbAt (1 : DihedralGroup 3) 1 1 ⊤ ⊤ = 1 / 2 ∧
      (commutatorSolutionCount (1 : DihedralGroup 3) 1 1 ⊤ ⊤ : ℚ) /
        (Nat.card (DihedralGroup 3) : ℚ) = 3 ∧
      relCommProbAt (1 : DihedralGroup 3) 1 1 ⊤ ⊤ ≠
        (commutatorSolutionCount (1 : DihedralGroup 3) 1 1 ⊤ ⊤ : ℚ) /
          (Nat.card (DihedralGroup 3) : ℚ) := by
  have h1 : relCommProbAt (1 : DihedralGroup 3) 1 1 ⊤ ⊤ = 1 / 2 := by
    rw [relCommProbAt_one_top_top, DihedralGroup.commProb_odd (by decide)]; norm_num
  have h2 : (commutatorSolutionCount (1 : DihedralGroup 3) 1 1 ⊤ ⊤ : ℚ) /
      (Nat.card (DihedralGroup 3) : ℚ) = 3 := by
    rw [commutatorSolutionCount_one_one_one_top_top_three, DihedralGroup.nat_card]; norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]; norm_num

private lemma d3_card_iteratedCommRight_two_eq (u : DihedralGroup 3)
    (hu : u ∈ Subgroup.zpowers (r (1 : ZMod 3))) :
    Nat.card {y : Fin 2 → DihedralGroup 3 // ⁅⁅u, y 0⁆, y 1⁆ = 1} =
      if u = 1 then 36 else 27 := by
  classical
  obtain ⟨i, rfl⟩ := (d3_mem_zpowers_r_one_iff u).mp hu
  by_cases hi : i = 0
  · subst hi
    simp only [r_zero, ↓reduceIte]
    have heqv : {y : Fin 2 → DihedralGroup 3 // ⁅⁅(1 : DihedralGroup 3), y 0⁆, y 1⁆ = 1} ≃
        (Fin 2 → DihedralGroup 3) :=
      ⟨fun y ↦ y.1, fun y ↦ ⟨y, by simp⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr heqv, Nat.card_fun, Nat.card_fin, DihedralGroup.nat_card]; norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (r.inj (h.trans r_zero.symm)) hi)]
    have heqv : {y : Fin 2 → DihedralGroup 3 // ⁅⁅r i, y 0⁆, y 1⁆ = 1} ≃
        Σ y0 : DihedralGroup 3, {y1 : DihedralGroup 3 // ⁅⁅r i, y0⁆, y1⁆ = 1} :=
      ⟨fun y ↦ ⟨y.1 0, ⟨y.1 1, y.2⟩⟩, fun s ↦ ⟨fun j ↦ if j = 0 then s.1 else s.2.1, s.2.2⟩,
        fun y ↦ Subtype.ext (funext fun j ↦ by fin_cases j <;> rfl), fun _ ↦ rfl⟩
    rw [Nat.card_congr heqv, Nat.card_sigma]
    have hterm : ∀ y0 : DihedralGroup 3,
        Nat.card {y1 : DihedralGroup 3 // ⁅⁅r i, y0⁆, y1⁆ = 1} =
          Sum.elim (fun _ ↦ 6) (fun _ ↦ 3) (equivSum y0) := by
      rintro (j | j)
      · have h1 : ⁅r i, r j⁆ = (1 : DihedralGroup 3) := by simp [commutatorElement_def]
        rw [h1]
        have heqv1 : {y1 : DihedralGroup 3 // ⁅(1 : DihedralGroup 3), y1⁆ = 1} ≃ DihedralGroup 3 :=
          ⟨fun y ↦ y.1, fun y ↦ ⟨y, by simp⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [Nat.card_congr heqv1, DihedralGroup.nat_card]; rfl
      · have h2 : ⁅r i, sr j⁆ = r (i + i) := by simp [commutatorElement_def]; ring_nf
        have hii : i + i ≠ 0 := by fin_cases i <;> first | exact absurd rfl hi | decide
        rw [h2]
        have heqv2 : {y1 : DihedralGroup 3 // ⁅r (i + i), y1⁆ = 1} ≃
            ↥(Subgroup.centralizer ({r (i + i)} : Set (DihedralGroup 3))) :=
          ⟨fun y ↦ ⟨y.1, Subgroup.mem_centralizer_singleton_iff.mpr
              (commutatorElement_eq_one_iff_commute.mp y.2).symm⟩,
            fun y ↦ ⟨y.1, commutatorElement_eq_one_iff_commute.mpr
              (Subgroup.mem_centralizer_singleton_iff.mp y.2).symm⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [Nat.card_congr heqv2, d3_natCard_centralizer_r_ne_zero hii]; rfl
    simp_rw [hterm, d3_sum_univ_eq]; decide

/-- Solution count at `(2, 2)` on `DihedralGroup 3` with `(⊤, ⊤)` equals `1134`. -/
theorem commutatorSolutionCount_one_two_two_top_top_three :
    commutatorSolutionCount (1 : DihedralGroup 3) 2 2 ⊤ ⊤ = 1134 := by
  classical
  rw [commutatorSolutionCount_def]
  have heqv : {p : (Fin 2 → (⊤ : Subgroup (DihedralGroup 3))) ×
        (Fin 2 → (⊤ : Subgroup (DihedralGroup 3))) //
      iteratedTupleComm 2 2 (fun i ↦ (p.1 i : DihedralGroup 3))
        (fun j ↦ (p.2 j : DihedralGroup 3)) = 1} ≃
      Σ x : DihedralGroup 3 × DihedralGroup 3,
        {y : Fin 2 → DihedralGroup 3 // ⁅⁅⁅x.1, x.2⁆, y 0⁆, y 1⁆ = 1} :=
    ⟨fun p ↦ ⟨d3_fin2_top_equiv p.1.1, ⟨fun j ↦ (p.1.2 j : DihedralGroup 3), by
        have hp := p.2
        rw [iteratedTupleComm_succ_right, iteratedTupleComm_succ_right,
          iteratedTupleComm_succ_zero, Group.leftIteratedComm_one] at hp
        exact hp⟩⟩,
     fun s ↦ ⟨(d3_fin2_top_equiv.symm s.1, fun j ↦ ⟨s.2.1 j, trivial⟩), by
        rw [iteratedTupleComm_succ_right, iteratedTupleComm_succ_right,
          iteratedTupleComm_succ_zero, Group.leftIteratedComm_one]
        exact s.2.2⟩,
     fun p ↦ Subtype.ext (Prod.ext (d3_fin2_top_equiv.symm_apply_apply _) rfl),
     fun _ ↦ rfl⟩
  rw [Nat.card_congr heqv, Nat.card_sigma]
  have hcongr : ∀ x : DihedralGroup 3 × DihedralGroup 3,
      Nat.card {y : Fin 2 → DihedralGroup 3 // ⁅⁅⁅x.1, x.2⁆, y 0⁆, y 1⁆ = 1} =
        if ⁅x.1, x.2⁆ = 1 then 36 else 27 := fun x ↦
    d3_card_iteratedCommRight_two_eq ⁅x.1, x.2⁆ (d3_commutator_mem_zpowers_r_one x.1 x.2)
  simp_rw [hcongr]
  have hsum := d3_sum_pairs_split (fun u ↦ if u = 1 then 36 else 27)
    (fun i hi ↦ by
      have hr : r i ≠ (1 : DihedralGroup 3) := fun h ↦ hi (r.inj (h.trans r_zero.symm))
      have hr1 : r (1 : ZMod 3) ≠ (1 : DihedralGroup 3) := fun h ↦ absurd (r.inj h) (by decide)
      simp [hr, hr1])
  rw [hsum]; decide

/-- Probability `relCommProbAt 1 2 2 ⊤ ⊤` on `DihedralGroup 3` equals `7 / 8`. -/
theorem relCommProbAt_one_two_two_top_top_three :
    relCommProbAt (1 : DihedralGroup 3) 2 2 ⊤ ⊤ = 7 / 8 := by
  rw [relCommProbAt_def, commutatorSolutionCount_one_two_two_top_top_three, d3_natCard_top]
  norm_num

/-- On `DihedralGroup 3`, `commutatorSolutionCount 1 2 2 ⊤ ⊤ = 1134` differs from the sum of
squared centralizer orders over commutator pairs (`810`), and `relCommProbAt 1 2 2 ⊤ ⊤ = 7 / 8`
differs from `1134 / 6^2 = 63 / 2` and `810 / 6^4 = 5 / 8`. -/
theorem relCommProbAt_one_two_two_top_top_three_ne_centralizer_sq_sum :
    let sumSq := ∑ p : DihedralGroup 3 × DihedralGroup 3,
      Nat.card ↥(Subgroup.centralizer ({⁅p.1, p.2⁆} : Set (DihedralGroup 3))) ^ 2
    sumSq = 810 ∧
      commutatorSolutionCount (1 : DihedralGroup 3) 2 2 ⊤ ⊤ ≠ sumSq ∧
      relCommProbAt (1 : DihedralGroup 3) 2 2 ⊤ ⊤ ≠
        (commutatorSolutionCount (1 : DihedralGroup 3) 2 2 ⊤ ⊤ : ℚ) /
          (Nat.card (DihedralGroup 3) : ℚ) ^ 2 ∧
      relCommProbAt (1 : DihedralGroup 3) 2 2 ⊤ ⊤ ≠
        (sumSq : ℚ) / ((Nat.card (DihedralGroup 3) : ℚ) ^ 2 *
          (Nat.card (DihedralGroup 3) : ℚ) ^ 2) := by
  have hsum : ∑ p : DihedralGroup 3 × DihedralGroup 3,
      Nat.card ↥(Subgroup.centralizer ({⁅p.1, p.2⁆} : Set (DihedralGroup 3))) ^ 2 = 810 := by
    have hs := d3_sum_pairs_split
      (fun u ↦ Nat.card ↥(Subgroup.centralizer ({u} : Set (DihedralGroup 3))) ^ 2)
      (fun i hi ↦ by
        rw [d3_natCard_centralizer_r_ne_zero hi, d3_natCard_centralizer_r_ne_zero (by decide)])
    rw [d3_natCard_centralizer_one, d3_natCard_centralizer_r_ne_zero (by decide)] at hs
    exact hs
  refine ⟨hsum, ?_, ?_, ?_⟩
  · rw [commutatorSolutionCount_one_two_two_top_top_three, hsum]; decide
  · rw [relCommProbAt_one_two_two_top_top_three, commutatorSolutionCount_one_two_two_top_top_three,
      DihedralGroup.nat_card]; norm_num
  · rw [relCommProbAt_one_two_two_top_top_three, hsum, DihedralGroup.nat_card]; norm_num

end DihedralCounterexamples

/-! ### Trivial non-identity centralizer formula and counterexamples -/

section TrivialCentralizerFormula

/-- General `(n + 1, 1)` formula under trivial non-identity centralizers: in a finite group `G`,
if every tuple `x : Fin (n + 1) → H` with `leftIteratedComm n (fun i ↦ (x i : G)) ≠ 1` satisfies
`K ⊓ Subgroup.centralizer {leftIteratedComm n (fun i ↦ (x i : G))} = ⊥`, then letting
`N₁ = commutatorSolutionCount (1 : G) (n + 1) 0 H K`,
`relCommProbAt 1 (n + 1) 1 H K = N₁ / |H|^(n + 1) + 1 / |K| - N₁ / (|H|^(n + 1) * |K|)`. -/
theorem relCommProbAt_one_succ_one_of_centralizer_eq_bot {G : Type*} [Group G] [Finite G]
    (n : ℕ) (H K : Subgroup G)
    (hcent : ∀ x : Fin (n + 1) → H,
      leftIteratedComm n (fun i ↦ (x i : G)) ≠ 1 →
        K ⊓ Subgroup.centralizer {leftIteratedComm n (fun i ↦ (x i : G))} = ⊥) :
    relCommProbAt 1 (n + 1) 1 H K =
      (commutatorSolutionCount (1 : G) (n + 1) 0 H K : ℚ) / (Nat.card H : ℚ) ^ (n + 1) +
        1 / (Nat.card K : ℚ) -
        (commutatorSolutionCount (1 : G) (n + 1) 0 H K : ℚ) /
          ((Nat.card H : ℚ) ^ (n + 1) * (Nat.card K : ℚ)) := by
  classical
  let _ := Fintype.ofFinite H
  have hcnt_m1 : commutatorSolutionCount (1 : G) (n + 1) 1 H K =
      ∑ x : Fin (n + 1) → H,
        Nat.card ↥(K ⊓ Subgroup.centralizer {leftIteratedComm n (fun i ↦ (x i : G))}) := by
    rw [commutatorSolutionCount_succ_one, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hmem : (1 : G)⁻¹ * leftIteratedComm n (fun i ↦ (x i : G)) ∈
        kConjClass K (leftIteratedComm n (fun i ↦ (x i : G))) := by
      rw [inv_one, one_mul]; exact mem_kConjClass_self
    simp_rw [eq_true hmem, finsum_true]
  have hN1 : commutatorSolutionCount (1 : G) (n + 1) 0 H K =
      Nat.card {x : Fin (n + 1) → H // leftIteratedComm n (fun i ↦ (x i : G)) = 1} := by
    rw [commutatorSolutionCount_def]
    exact Nat.card_congr
      ⟨fun p ↦ ⟨p.1.1, by simpa only [iteratedTupleComm_succ_zero] using p.2⟩,
       fun x ↦ ⟨(x.1, Fin.elim0), by simpa only [iteratedTupleComm_succ_zero] using x.2⟩,
       fun p ↦ Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _)), fun _ ↦ rfl⟩
  set N₁ : ℕ := commutatorSolutionCount (1 : G) (n + 1) 0 H K
  let P : (Fin (n + 1) → H) → Prop := fun x ↦ leftIteratedComm n (fun i ↦ (x i : G)) = 1
  have hterm : ∀ x : Fin (n + 1) → H,
      Nat.card ↥(K ⊓ Subgroup.centralizer {leftIteratedComm n (fun i ↦ (x i : G))}) =
        if P x then Nat.card K else 1 := by
    intro x
    split_ifs with hx
    · have hcent1 : Subgroup.centralizer ({1} : Set G) = ⊤ :=
        Subgroup.centralizer_eq_top_iff_subset.mpr fun _ hy ↦ by
          simp only [Set.mem_singleton_iff] at hy; subst hy
          exact Subgroup.mem_center_iff.mpr fun _ ↦ by simp
      rw [show leftIteratedComm n (fun i ↦ (x i : G)) = 1 from hx, hcent1, inf_top_eq]
    · rw [hcent x hx, Nat.card_unique]
  have hsum_ite : ∑ x : Fin (n + 1) → H, (if P x then Nat.card K else 1) =
      N₁ * Nat.card K + (Nat.card H ^ (n + 1) - N₁) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
    have hc1 : (Finset.univ.filter P).card = N₁ := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hN1]
    have hc2 : (Finset.univ.filter P).card + (Finset.univ.filter (fun x ↦ ¬ P x)).card =
        Nat.card H ^ (n + 1) := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Nat.card_eq_fintype_card]
    rw [hc1]; congr 1; omega
  have hle : N₁ ≤ Nat.card H ^ (n + 1) := by
    calc N₁ = Fintype.card {x : Fin (n + 1) → H // P x} := by rw [hN1, Nat.card_eq_fintype_card]
      _ ≤ Fintype.card (Fin (n + 1) → H) := Fintype.card_subtype_le _
      _ = Nat.card H ^ (n + 1) := by
          rw [Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card]
  have hcnt_rat : (commutatorSolutionCount (1 : G) (n + 1) 1 H K : ℚ) =
      (N₁ : ℚ) * (Nat.card K : ℚ) + (Nat.card H : ℚ) ^ (n + 1) - (N₁ : ℚ) := by
    rw [hcnt_m1, Finset.sum_congr rfl fun x _ ↦ hterm x, hsum_ite,
      Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_pow]; ring
  have hH_ne : (Nat.card H : ℚ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  have hK_ne : (Nat.card K : ℚ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  rw [relCommProbAt_def, hcnt_rat, pow_one]; field_simp

/-- At `(1, 1)` in a finite group `G`, if every non-identity `x : H` satisfies
`K ⊓ Subgroup.centralizer {(x : G)} = ⊥`, then
`relCommProbAt 1 1 1 H K = 1 / |H| + 1 / |K| - 1 / (|H| * |K|)`. -/
theorem relCommProbAt_one_one_one_of_centralizer_eq_bot {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G)
    (hcent : ∀ x : H, (x : G) ≠ 1 → K ⊓ Subgroup.centralizer {(x : G)} = ⊥) :
    relCommProbAt 1 1 1 H K =
      1 / (Nat.card H : ℚ) + 1 / (Nat.card K : ℚ) -
        1 / ((Nat.card H : ℚ) * (Nat.card K : ℚ)) := by
  have hN1 : commutatorSolutionCount (1 : G) 1 0 H K = 1 := by
    rw [commutatorSolutionCount_def]
    refine Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun p q ↦ Subtype.ext (Prod.ext (funext fun i ↦ by
          have hi : i = 0 := Fin.eq_zero i; subst hi; exact Subtype.ext (p.2.trans q.2.symm))
        (Subsingleton.elim _ _))⟩, ⟨⟨(1, Fin.elim0), rfl⟩⟩⟩
  have h := relCommProbAt_one_succ_one_of_centralizer_eq_bot 0 H K (fun x hx ↦ hcent (x 0) hx)
  simpa only [hN1, Nat.cast_one, pow_one, zero_add] using h

open DihedralGroup

/-- On `DihedralGroup 3`, for `H = ⟨sr 0⟩` and `K = ⟨r 1⟩`, every non-identity `x ∈ H` satisfies
`K ⊓ C_G(x) = ⊥`, yet `relCommProbAt 1 1 2 H K = 1 ≠ 5 / 9`. -/
theorem exists_relCommProbAt_one_one_two_ne_of_centralizer_eq_bot :
    ∃ H K : Subgroup (DihedralGroup 3),
      Nontrivial H ∧ Nontrivial K ∧
      (∀ x : H, (x : DihedralGroup 3) ≠ 1 →
        K ⊓ Subgroup.centralizer {(x : DihedralGroup 3)} = ⊥) ∧
      relCommProbAt (1 : DihedralGroup 3) 1 2 H K = 1 ∧
      1 / (Nat.card H : ℚ) ^ 1 + 1 / (Nat.card K : ℚ) ^ 2 -
        1 / ((Nat.card H : ℚ) ^ 1 * (Nat.card K : ℚ) ^ 2) = 5 / 9 ∧
      relCommProbAt (1 : DihedralGroup 3) 1 2 H K ≠
        1 / (Nat.card H : ℚ) ^ 1 + 1 / (Nat.card K : ℚ) ^ 2 -
          1 / ((Nat.card H : ℚ) ^ 1 * (Nat.card K : ℚ) ^ 2) := by
  let H : Subgroup (DihedralGroup 3) := Subgroup.zpowers (sr (0 : ZMod 3))
  let K : Subgroup (DihedralGroup 3) := Subgroup.zpowers (r (1 : ZMod 3))
  have hcent : ∀ x : H, (x : DihedralGroup 3) ≠ 1 →
      K ⊓ Subgroup.centralizer {(x : DihedralGroup 3)} = ⊥ := by
    intro x hx
    have hx' : (x : DihedralGroup 3) = sr 0 :=
      ((d3_mem_zpowers_sr_zero_iff _).mp x.2).resolve_left hx
    rw [hx', d3_centralizer_sr, Subgroup.eq_bot_iff_forall]
    intro y hy
    have hyK : y ∈ K := hy.1
    have hyS : y ∈ Subgroup.zpowers (sr (0 : ZMod 3)) := hy.2
    rw [d3_mem_zpowers_r_one_iff] at hyK
    rw [d3_mem_zpowers_sr_zero_iff] at hyS
    rcases hyS with rfl | rfl; · rfl
    · obtain ⟨i, hi⟩ := hyK; cases hi
  have hprob : relCommProbAt (1 : DihedralGroup 3) 1 2 H K = 1 :=
    d3_relCommProbAt_one_one_two_zpowers_r_one H
  have hrhs : 1 / (Nat.card H : ℚ) ^ 1 + 1 / (Nat.card K : ℚ) ^ 2 -
      1 / ((Nat.card H : ℚ) ^ 1 * (Nat.card K : ℚ) ^ 2) = 5 / 9 := by
    rw [d3_natCard_zpowers_sr_zero, d3_natCard_zpowers_r_one]; norm_num
  refine ⟨H, K, d3_zpowers_sr_zero_nontrivial, d3_zpowers_r_one_nontrivial, hcent, hprob, hrhs, ?_⟩
  rw [hprob, hrhs]; norm_num

/-- On `DihedralGroup 3`, for `H = ⊤` and `K = ⟨sr 0⟩`, `⁅H, H⁆ ≠ ⊥`, every non-identity
commutator `[x₀, x₁]` satisfies `K ⊓ C_G([x₀, x₁]) = ⊥`, yet
`relCommProbAt 1 2 1 H K = 3 / 4 ≠ 37 / 72`. -/
theorem exists_relCommProbAt_one_two_one_ne_of_centralizer_eq_bot :
    ∃ H K : Subgroup (DihedralGroup 3),
      Nontrivial H ∧ Nontrivial K ∧ ⁅H, H⁆ ≠ ⊥ ∧
      (∀ x : Fin 2 → H, Group.leftIteratedComm 1 (fun i ↦ (x i : DihedralGroup 3)) ≠ 1 →
        K ⊓ Subgroup.centralizer {Group.leftIteratedComm 1 (fun i ↦ (x i : DihedralGroup 3))} =
          ⊥) ∧
      relCommProbAt (1 : DihedralGroup 3) 2 1 H K = 3 / 4 ∧
      1 / (Nat.card H : ℚ) ^ 2 + 1 / (Nat.card K : ℚ) ^ 1 -
        1 / ((Nat.card H : ℚ) ^ 2 * (Nat.card K : ℚ) ^ 1) = 37 / 72 ∧
      relCommProbAt (1 : DihedralGroup 3) 2 1 H K ≠
        1 / (Nat.card H : ℚ) ^ 2 + 1 / (Nat.card K : ℚ) ^ 1 -
          1 / ((Nat.card H : ℚ) ^ 2 * (Nat.card K : ℚ) ^ 1) := by
  let H : Subgroup (DihedralGroup 3) := ⊤
  let K : Subgroup (DihedralGroup 3) := Subgroup.zpowers (sr (0 : ZMod 3))
  have hcomm_ne : ⁅H, H⁆ ≠ ⊥ := by
    intro hbot
    have hmem : ⁅r (1 : ZMod 3), sr (0 : ZMod 3)⁆ ∈ ⁅H, H⁆ :=
      Subgroup.commutator_mem_commutator trivial trivial
    rw [hbot, Subgroup.mem_bot] at hmem
    have hval : ⁅r (1 : ZMod 3), sr (0 : ZMod 3)⁆ = r (2 : ZMod 3) := by
      simp [commutatorElement_def]; ring_nf
    rw [hval] at hmem; exact absurd (r.inj hmem) (by decide)
  have hcent : ∀ x : Fin 2 → H,
      Group.leftIteratedComm 1 (fun i ↦ (x i : DihedralGroup 3)) ≠ 1 →
        K ⊓ Subgroup.centralizer {Group.leftIteratedComm 1 (fun i ↦ (x i : DihedralGroup 3))} =
          ⊥ := by
    intro x hx
    rw [Group.leftIteratedComm_one] at hx ⊢
    obtain ⟨i, hi⟩ := (d3_mem_zpowers_r_one_iff _).mp
      (d3_commutator_mem_zpowers_r_one (x 0 : DihedralGroup 3) (x 1 : DihedralGroup 3))
    have hi0 : i ≠ 0 := by rintro rfl; exact hx (by simpa [r_zero] using hi)
    rw [hi]; exact d3_inf_sr_zero_centralizer_r_ne_zero hi0
  have hN1 : commutatorSolutionCount (1 : DihedralGroup 3) 2 0 H K = 18 := by
    rw [commutatorSolutionCount_def]
    have heqv : {p : (Fin 2 → H) × (Fin 0 → K) //
          iteratedTupleComm 2 0 (fun i ↦ (p.1 i : DihedralGroup 3))
            (fun j ↦ (p.2 j : DihedralGroup 3)) = 1} ≃
        {p : DihedralGroup 3 × DihedralGroup 3 // ⁅p.1, p.2⁆ = 1} :=
      ⟨fun p ↦ ⟨d3_fin2_top_equiv p.1.1, by
          dsimp only [d3_fin2_top_equiv]
          simpa [iteratedTupleComm_succ_zero, Group.leftIteratedComm_one] using p.2⟩,
        fun q ↦ ⟨(d3_fin2_top_equiv.symm q.1, Fin.elim0), by
          dsimp only [d3_fin2_top_equiv]
          simpa [iteratedTupleComm_succ_zero, Group.leftIteratedComm_one] using q.2⟩,
        fun p ↦ Subtype.ext (Prod.ext (d3_fin2_top_equiv.symm_apply_apply _)
          (Subsingleton.elim _ _)), fun _ ↦ rfl⟩
    rw [Nat.card_congr heqv, d3_card_commute_eq]
  have hprob : relCommProbAt (1 : DihedralGroup 3) 2 1 H K = 3 / 4 := by
    rw [relCommProbAt_one_succ_one_of_centralizer_eq_bot 1 H K hcent, hN1,
      d3_natCard_top, d3_natCard_zpowers_sr_zero]; norm_num
  have hrhs : 1 / (Nat.card H : ℚ) ^ 2 + 1 / (Nat.card K : ℚ) ^ 1 -
      1 / ((Nat.card H : ℚ) ^ 2 * (Nat.card K : ℚ) ^ 1) = 37 / 72 := by
    rw [d3_natCard_top, d3_natCard_zpowers_sr_zero]; norm_num
  refine ⟨H, K, d3_top_nontrivial, d3_zpowers_sr_zero_nontrivial, hcomm_ne, hcent, hprob, hrhs, ?_⟩
  rw [hprob, hrhs]; norm_num

end TrivialCentralizerFormula

end Papers.arxiv_1004_0934
