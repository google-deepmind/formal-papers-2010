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

public import Papers.toc_v006a006.NoiseModels
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Parallel Noisy Decision Trees and Comparison Trees (Section 2)

This module formalizes deterministic and randomized parallel Boolean decision trees (PNDTs) and
parallel noisy comparison trees (PNCTs) from Section 2 of Goyal and Saks (*Rounds vs. Queries
Tradeoff in Noisy Computation*, Theory of Computing 6(6), 2010, doi:10.4086/toc.2010.v006a006):

* `ParallelDecisionTree`: deterministic parallel decision trees with exact round count `rounds`,
  worst-case query count `queries`, finite query-site type `Site`, deterministic noisy evaluation
  `evalWithNoise`, site-level evaluation `evalDist`, and recursive random evaluation `evalRandom`.
* Tree combinators `mapQueries`, `mapOutput`, sequential composition `bindTree` (with the
  clairvoyant-adversary two-stage error bound `clairvoyant_bindTree_le`), and lockstep parallel
  product `prodTree`.
* `RandomizedPDT`: randomized PNDTs as `PMF`s over deterministic trees.
* Target problems: `orFn`, `whpInput` / `whpTarget`, and comparison tree predicates
  `DetPNCTComputesMax*` / `RandPNCTComputesMax*`.

## Main definitions

* `Papers.toc_v006a006.ParallelDecisionTree`: deterministic parallel decision tree.
* `Papers.toc_v006a006.RandomizedPDT`: randomized parallel decision tree.
* `Papers.toc_v006a006.orFn`, `whpInput`, `whpTarget`: Boolean target problems.
* `Papers.toc_v006a006.CompQuery`, `compOracle`, `maxIdx`: comparison tree interface.

## Main results

* `Papers.toc_v006a006.ParallelDecisionTree.evalDist_randomNoise`: equivalence of site-level
  and recursive random noise evaluation.
* `Papers.toc_v006a006.ParallelDecisionTree.clairvoyant_bindTree_le`: two-stage composition
  bound under any clairvoyant adversary.
* `Papers.toc_v006a006.ParallelDecisionTree.evalRandom_prodTree`: independent product law for
  lockstep parallel execution.
-/

public section

namespace Papers.toc_v006a006

open Cslib.Probability.PMF

/-! ### Parallel Decision Trees -/

/-- A deterministic parallel decision tree querying coordinates in `ι` and outputting in `β`.
At each internal node `node m qs ch`, `m` queries `qs 0, ..., qs (m - 1)` (possibly with
repetition) are issued in parallel, and the tree branches on all `2 ^ m` Boolean answer vectors. -/
inductive ParallelDecisionTree (ι β : Type*) : Type _
  | leaf (out : β) : ParallelDecisionTree ι β
  | node (m : ℕ) (qs : Fin m → ι)
      (ch : (Fin m → Bool) → ParallelDecisionTree ι β) : ParallelDecisionTree ι β

namespace ParallelDecisionTree

variable {ι κ α β γ : Type*}

/-- Number of rounds (depth) of a parallel decision tree. -/
def rounds : ParallelDecisionTree ι β → ℕ
  | .leaf _ => 0
  | .node _ _ ch => 1 + Finset.univ.sup (fun ans => (ch ans).rounds)

/-- Worst-case total number of queries along any root-to-leaf path. -/
def queries : ParallelDecisionTree ι β → ℕ
  | .leaf _ => 0
  | .node m _ ch => m + Finset.univ.sup (fun ans => (ch ans).queries)

@[simp] theorem rounds_leaf (b : β) : (leaf b : ParallelDecisionTree ι β).rounds = 0 := by rfl

@[simp] theorem queries_leaf (b : β) : (leaf b : ParallelDecisionTree ι β).queries = 0 := by rfl

theorem rounds_node (m : ℕ) (qs : Fin m → ι)
    (ch : (Fin m → Bool) → ParallelDecisionTree ι β) :
    (node m qs ch).rounds = 1 + Finset.univ.sup (fun ans => (ch ans).rounds) := by rfl

theorem queries_node (m : ℕ) (qs : Fin m → ι)
    (ch : (Fin m → Bool) → ParallelDecisionTree ι β) :
    (node m qs ch).queries = m + Finset.univ.sup (fun ans => (ch ans).queries) := by rfl

theorem rounds_node_le {m : ℕ} {qs : Fin m → ι}
    {ch : (Fin m → Bool) → ParallelDecisionTree ι β} {r : ℕ}
    (h : ∀ ans, (ch ans).rounds ≤ r) : (node m qs ch).rounds ≤ r + 1 := by
  simp only [rounds]
  have hsup : Finset.univ.sup (fun ans => (ch ans).rounds) ≤ r :=
    Finset.sup_le fun ans _ => h ans
  omega

theorem queries_node_le {m : ℕ} {qs : Fin m → ι}
    {ch : (Fin m → Bool) → ParallelDecisionTree ι β} {q : ℕ}
    (h : ∀ ans, (ch ans).queries ≤ q) : (node m qs ch).queries ≤ m + q := by
  simp only [queries]
  have hsup : Finset.univ.sup (fun ans => (ch ans).queries) ≤ q :=
    Finset.sup_le fun ans _ => h ans
  omega

theorem le_rounds_of_child {m : ℕ} {qs : Fin m → ι}
    {ch : (Fin m → Bool) → ParallelDecisionTree ι β} (ans : Fin m → Bool) :
    (ch ans).rounds + 1 ≤ (node m qs ch).rounds := by
  simp only [rounds]
  have hle : (ch ans).rounds ≤ Finset.univ.sup (fun a => (ch a).rounds) :=
    Finset.le_sup (f := fun a => (ch a).rounds) (Finset.mem_univ ans)
  omega

theorem le_queries_of_child {m : ℕ} {qs : Fin m → ι}
    {ch : (Fin m → Bool) → ParallelDecisionTree ι β} (ans : Fin m → Bool) :
    m + (ch ans).queries ≤ (node m qs ch).queries := by
  simp only [queries]
  have hle : (ch ans).queries ≤ Finset.univ.sup (fun a => (ch a).queries) :=
    Finset.le_sup (f := fun a => (ch a).queries) (Finset.mem_univ ans)
  omega

/-- Finite type of all query sites in a parallel decision tree. -/
@[expose] def Site : ParallelDecisionTree ι β → Type
  | .leaf _ => Empty
  | .node m _ ch => Fin m ⊕ (Σ ans : Fin m → Bool, Site (ch ans))

/-- `Fintype` instance on query sites of any parallel decision tree. -/
@[instance_reducible] noncomputable def siteFintype :
    (t : ParallelDecisionTree ι β) → Fintype (Site t)
  | .leaf _ => inferInstanceAs (Fintype Empty)
  | .node m _ ch =>
    let _ : ∀ ans, Fintype (Site (ch ans)) := fun ans => siteFintype (ch ans)
    inferInstanceAs (Fintype (Fin m ⊕ (Σ ans : Fin m → Bool, Site (ch ans))))

/-- `Fintype` instance on `Site t`. -/
noncomputable instance instFintypeSite (t : ParallelDecisionTree ι β) : Fintype (Site t) :=
  siteFintype t

/-- Deterministic evaluation of a tree `t` on input `x` under noise realization `η`. -/
def evalWithNoise : (t : ParallelDecisionTree ι β) → (ι → Bool) → (Site t → Bool) → β
  | .leaf b, _, _ => b
  | .node _ qs ch, x, η =>
    let ans := fun i => xor (x (qs i)) (η (.inl i))
    evalWithNoise (ch ans) x (fun s => η (.inr ⟨ans, s⟩))

@[simp] theorem evalWithNoise_leaf (b : β) (x : ι → Bool)
    (η : Site (.leaf b : ParallelDecisionTree ι β) → Bool) :
    evalWithNoise (.leaf b) x η = b := by rfl

theorem evalWithNoise_node (m : ℕ) (qs : Fin m → ι)
    (ch : (Fin m → Bool) → ParallelDecisionTree ι β) (x : ι → Bool)
    (η : Site (.node m qs ch) → Bool) :
    evalWithNoise (.node m qs ch) x η =
      evalWithNoise (ch (fun i => xor (x (qs i)) (η (.inl i)))) x
        (fun s => η (.inr ⟨fun i => xor (x (qs i)) (η (.inl i)), s⟩)) := by rfl

/-- Output distribution of `t` on input `x` under a noise distribution `μ` on `Site t → Bool`. -/
noncomputable def evalDist (t : ParallelDecisionTree ι β) (x : ι → Bool)
    (μ : PMF (Site t → Bool)) : PMF β :=
  μ.map (evalWithNoise t x)

theorem evalDist_eq_map (t : ParallelDecisionTree ι β) (x : ι → Bool)
    (μ : PMF (Site t → Bool)) :
    t.evalDist x μ = μ.map (t.evalWithNoise x) := by rfl

@[simp] theorem evalDist_leaf (b : β) (x : ι → Bool)
    (μ : PMF (Site (.leaf b : ParallelDecisionTree ι β) → Bool)) :
    (leaf b : ParallelDecisionTree ι β).evalDist x μ = PMF.pure b := by
  rw [evalDist_eq_map]
  exact PMF.map_const μ b

/-- Recursive output distribution of `t` on input `x` under the random noise model `ε`. -/
@[expose] noncomputable def evalRandom (ε : ℝ) : ParallelDecisionTree ι β → (ι → Bool) → PMF β
  | .leaf b, _ => PMF.pure b
  | .node m qs ch, x =>
    (randomDist (Fin m) ε).bind fun η =>
      evalRandom ε (ch (fun i => xor (x (qs i)) (η i))) x

@[simp] theorem evalRandom_leaf (ε : ℝ) (b : β) (x : ι → Bool) :
    evalRandom ε (.leaf b) x = PMF.pure b := by rfl

theorem evalRandom_node (ε : ℝ) (m : ℕ) (qs : Fin m → ι)
    (ch : (Fin m → Bool) → ParallelDecisionTree ι β) (x : ι → Bool) :
    evalRandom ε (.node m qs ch) x =
      (randomDist (Fin m) ε).bind fun η =>
        evalRandom ε (ch (fun i => xor (x (qs i)) (η i))) x := by rfl

/-- The site-level random noise distribution produces the same output distribution as recursive
`evalRandom`. -/
theorem evalDist_randomNoise (ε : ℝ) (t : ParallelDecisionTree ι β) (x : ι → Bool) :
    evalDist t x (randomDist (Site t) ε) = evalRandom ε t x := by
  induction t with
  | leaf b =>
    simp only [evalDist, evalRandom, evalWithNoise]
    exact PMF.map_const (randomDist (leaf b).Site ε) b
  | node m qs ch ih =>
    classical
    simp only [evalDist, evalRandom, evalWithNoise]
    let eSum : (Site (.node m qs ch) → Bool) ≃
        (Fin m → Bool) × ((ans : Fin m → Bool) → Site (ch ans) → Bool) :=
      { toFun := fun η => (fun i => η (.inl i), fun ans s => η (.inr ⟨ans, s⟩))
        invFun := fun p => fun
          | .inl i => p.1 i
          | .inr ⟨ans, s⟩ => p.2 ans s
        left_inv := fun η => by funext s; cases s <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hsplit :
        randomDist (Site (.node m qs ch)) ε =
          ((randomDist (Fin m) ε).bind fun η₀ =>
            (Cslib.Probability.PMF.pi (fun ans : Fin m → Bool =>
              randomDist (Site (ch ans)) ε)).map fun η₁ => eSum.symm (η₀, η₁)) := by
      ext η
      rw [PMF.bind_apply, tsum_fintype]
      rw [Finset.sum_eq_single (fun i => η (.inl i))]
      · rw [PMF.map_apply, tsum_fintype]
        rw [Finset.sum_eq_single (fun ans s => η (.inr ⟨ans, s⟩))]
        · have heq : η = eSum.symm (fun i => η (.inl i), fun ans s => η (.inr ⟨ans, s⟩)) :=
            (eSum.left_inv η).symm
          rw [ite_eq_left heq, randomDist_apply, randomDist_apply, pi_apply]
          simp_rw [randomDist_apply]
          change (∏ s : Fin m ⊕ (Σ ans : Fin m → Bool, Site (ch ans)), bernoulliPMF ε (η s)) =
            (∏ i : Fin m, bernoulliPMF ε (η (.inl i))) *
            (∏ ans : Fin m → Bool, ∏ s : Site (ch ans), bernoulliPMF ε (η (.inr ⟨ans, s⟩)))
          rw [Fintype.prod_sum_type, Fintype.prod_sigma]
        · intro η₁ _ hne
          have hne' : η ≠ eSum.symm (fun i => η (.inl i), η₁) := by
            intro heq
            apply hne
            have := congrArg eSum heq
            simp only [Equiv.apply_symm_apply] at this
            exact (Prod.mk.inj this.symm).2
          exact ite_eq_right hne'
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro η₀ _ hne
        rw [PMF.map_apply, tsum_fintype]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun η₁ _ => ?_)
        have hne' : η ≠ eSum.symm (η₀, η₁) := by
          intro heq
          apply hne
          have := congrArg eSum heq
          simp only [Equiv.apply_symm_apply] at this
          exact (Prod.mk.inj this.symm).1
        exact ite_eq_right hne'
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsplit, PMF.map_bind]
    refine congrArg ((randomDist (Fin m) ε).bind) ?_
    funext η₀
    rw [PMF.map_comp]
    set ans : Fin m → Bool := fun i => xor (x (qs i)) (η₀ i)
    have hcomp :
        ((fun η : Site (.node m qs ch) → Bool =>
            evalWithNoise (ch (fun i => xor (x (qs i)) (η (.inl i)))) x
              (fun s => η (.inr ⟨fun i => xor (x (qs i)) (η (.inl i)), s⟩))) ∘
          fun η₁ => eSum.symm (η₀, η₁)) =
        (evalWithNoise (ch ans) x ∘ fun η₁ => η₁ ans) := by
      funext η₁
      rfl
    rw [hcomp, ← PMF.map_comp, pi_map_eval]
    exact ih ans

/-- Remap query indices of a parallel decision tree. -/
def mapQueries (f : ι → κ) : ParallelDecisionTree ι β → ParallelDecisionTree κ β
  | .leaf b => .leaf b
  | .node m qs ch => .node m (f ∘ qs) (fun ans => (ch ans).mapQueries f)

@[simp] theorem rounds_mapQueries (f : ι → κ) (t : ParallelDecisionTree ι β) :
    (t.mapQueries f).rounds = t.rounds := by
  induction t with
  | leaf _ => rfl
  | node m qs ch ih =>
    simp [mapQueries, rounds, ih]

@[simp] theorem queries_mapQueries (f : ι → κ) (t : ParallelDecisionTree ι β) :
    (t.mapQueries f).queries = t.queries := by
  induction t with
  | leaf _ => rfl
  | node m qs ch ih =>
    simp [mapQueries, queries, ih]

theorem evalRandom_mapQueries (ε : ℝ) (f : ι → κ) (t : ParallelDecisionTree ι β) (x : κ → Bool) :
    evalRandom ε (t.mapQueries f) x = evalRandom ε t (x ∘ f) := by
  induction t with
  | leaf _ => rfl
  | node m qs ch ih =>
    simp only [mapQueries, evalRandom, Function.comp_apply]
    congr 1
    funext η
    exact ih _

/-- Post-process the leaf outputs of a parallel decision tree. -/
@[expose] def mapOutput (f : α → β) : ParallelDecisionTree ι α → ParallelDecisionTree ι β
  | .leaf a => .leaf (f a)
  | .node m qs ch => .node m qs (fun ans => (ch ans).mapOutput f)

@[simp] theorem rounds_mapOutput (f : α → β) (t : ParallelDecisionTree ι α) :
    (t.mapOutput f).rounds = t.rounds := by
  induction t with
  | leaf _ => rfl
  | node m qs ch ih =>
    simp [mapOutput, rounds, ih]

@[simp] theorem queries_mapOutput (f : α → β) (t : ParallelDecisionTree ι α) :
    (t.mapOutput f).queries = t.queries := by
  induction t with
  | leaf _ => rfl
  | node m qs ch ih =>
    simp [mapOutput, queries, ih]

/-- Bijection between sites of `t` and sites of `t.mapOutput f`. -/
def siteMapOutputEquiv (f : α → β) :
    (t : ParallelDecisionTree ι α) → Site t ≃ Site (t.mapOutput f)
  | .leaf _ => Equiv.refl Empty
  | .node _ _ ch =>
    Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrRight fun ans => siteMapOutputEquiv f (ch ans))

theorem evalWithNoise_mapOutput (f : α → β) (t : ParallelDecisionTree ι α) (x : ι → Bool)
    (η : Site (t.mapOutput f) → Bool) :
    evalWithNoise (t.mapOutput f) x η = f (evalWithNoise t x (η ∘ siteMapOutputEquiv f t)) := by
  induction t with
  | leaf a => rfl
  | node m qs ch ih =>
    simp only [mapOutput, evalWithNoise]
    exact ih _ _

theorem evalDist_mapOutput (f : α → β) (t : ParallelDecisionTree ι α) (x : ι → Bool)
    (μ : PMF (Site (t.mapOutput f) → Bool)) :
    (t.mapOutput f).evalDist x μ =
      (t.evalDist x (μ.map (fun η s => η (siteMapOutputEquiv f t s)))).map f := by
  rw [evalDist_eq_map, evalDist_eq_map, PMF.map_comp, PMF.map_comp]
  congr 1
  funext η
  exact evalWithNoise_mapOutput f t x η

theorem evalRandom_mapOutput (ε : ℝ) (f : α → β) (t : ParallelDecisionTree ι α) (x : ι → Bool) :
    evalRandom ε (t.mapOutput f) x = (evalRandom ε t x).map f := by
  induction t with
  | leaf a => simp [mapOutput, evalRandom]
  | node m qs ch ih =>
    simp only [mapOutput, evalRandom, PMF.map_bind]
    congr 1
    funext η
    exact ih _

/-- Sequential composition of parallel decision trees: run `t`, then run `f a` on its output `a`. -/
@[expose] def bindTree :
    ParallelDecisionTree ι α → (α → ParallelDecisionTree ι β) → ParallelDecisionTree ι β
  | .leaf a, f => f a
  | .node m qs ch, f => .node m qs (fun ans => bindTree (ch ans) f)

theorem rounds_bindTree_le (t : ParallelDecisionTree ι α) (f : α → ParallelDecisionTree ι β)
    {r : ℕ} (hf : ∀ a, (f a).rounds ≤ r) :
    (bindTree t f).rounds ≤ t.rounds + r := by
  induction t with
  | leaf a => simpa [bindTree] using hf a
  | node m qs ch ih =>
    simp only [bindTree, rounds]
    have hsup : Finset.univ.sup (fun ans => (bindTree (ch ans) f).rounds) ≤
        Finset.univ.sup (fun ans => (ch ans).rounds) + r := by
      refine Finset.sup_le fun ans _ => ?_
      exact le_trans (ih ans)
        (Nat.add_le_add_right (Finset.le_sup (f := fun a => (ch a).rounds) (Finset.mem_univ ans)) r)
    omega

theorem queries_bindTree_le (t : ParallelDecisionTree ι α) (f : α → ParallelDecisionTree ι β)
    {q : ℕ} (hf : ∀ a, (f a).queries ≤ q) :
    (bindTree t f).queries ≤ t.queries + q := by
  induction t with
  | leaf a => simpa [bindTree] using hf a
  | node m qs ch ih =>
    simp only [bindTree, queries]
    have hsup : Finset.univ.sup (fun ans => (bindTree (ch ans) f).queries) ≤
        Finset.univ.sup (fun ans => (ch ans).queries) + q := by
      refine Finset.sup_le fun ans _ => ?_
      exact le_trans (ih ans)
        (Nat.add_le_add_right
          (Finset.le_sup (f := fun a => (ch a).queries) (Finset.mem_univ ans)) q)
    omega

theorem evalRandom_bindTree (ε : ℝ) (t : ParallelDecisionTree ι α)
    (f : α → ParallelDecisionTree ι β) (x : ι → Bool) :
    evalRandom ε (bindTree t f) x = (evalRandom ε t x).bind (fun a => evalRandom ε (f a) x) := by
  induction t with
  | leaf a => simp [bindTree, evalRandom]
  | node m qs ch ih =>
    simp only [bindTree, evalRandom, PMF.bind_bind]
    congr 1
    funext η
    exact ih _

/-- Underlying map of `embedSiteLeft`. -/
def embedSiteLeftFun : (t : ParallelDecisionTree ι α) → (f : α → ParallelDecisionTree ι β) →
    Site t → Site (bindTree t f)
  | .leaf _, _, s => s.elim
  | .node _ _ _, _, .inl i => .inl i
  | .node _ _ ch, f, .inr ⟨ans, s⟩ => .inr ⟨ans, embedSiteLeftFun (ch ans) f s⟩

theorem embedSiteLeftFun_injective (t : ParallelDecisionTree ι α)
    (f : α → ParallelDecisionTree ι β) : Function.Injective (embedSiteLeftFun t f) := by
  induction t with
  | leaf _ => intro s₁; exact s₁.elim
  | node m qs ch ih =>
    intro s₁ s₂ h
    cases s₁ with
    | inl i₁ =>
      cases s₂ with
      | inl i₂ => exact congrArg Sum.inl (Sum.inl.inj h)
      | inr _ => exact absurd h Sum.inl_ne_inr
    | inr p₁ =>
      cases s₂ with
      | inl _ => exact absurd h Sum.inr_ne_inl
      | inr p₂ =>
        rcases p₁ with ⟨a₁, r₁⟩
        rcases p₂ with ⟨a₂, r₂⟩
        have hsig := Sum.inr.inj h
        have ha : a₁ = a₂ := congrArg Sigma.fst hsig
        subst ha
        have hr : embedSiteLeftFun (ch a₁) f r₁ = embedSiteLeftFun (ch a₁) f r₂ :=
          eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
        rw [ih a₁ hr]

/-- Canonical injection of sites of `t` into sites of `bindTree t f`. -/
def embedSiteLeft (t : ParallelDecisionTree ι α) (f : α → ParallelDecisionTree ι β) :
    Site t ↪ Site (bindTree t f) :=
  ⟨embedSiteLeftFun t f, embedSiteLeftFun_injective t f⟩

/-- Underlying map of `embedSiteRight`. -/
def embedSiteRightFun : (t : ParallelDecisionTree ι α) → (f : α → ParallelDecisionTree ι β) →
    (x : ι → Bool) → (η₁ : Site t → Bool) →
    Site (f (evalWithNoise t x η₁)) → Site (bindTree t f)
  | .leaf _, _, _, _, s => s
  | .node _ qs ch, f, x, η₁, s =>
    let ans := fun i => xor (x (qs i)) (η₁ (.inl i))
    .inr ⟨ans, embedSiteRightFun (ch ans) f x (fun r => η₁ (.inr ⟨ans, r⟩)) s⟩

theorem embedSiteRightFun_injective (t : ParallelDecisionTree ι α)
    (f : α → ParallelDecisionTree ι β) (x : ι → Bool) (η₁ : Site t → Bool) :
    Function.Injective (embedSiteRightFun t f x η₁) := by
  induction t with
  | leaf _ => intro _ _ h; exact h
  | node m qs ch ih =>
    intro s₁ s₂ h
    have hsig := Sum.inr.inj h
    have hr := eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
    exact ih _ _ hr

/-- Canonical injection of sites of `f (evalWithNoise t x η₁)` into sites of `bindTree t f`,
disjoint from `embedSiteLeft t f`. -/
def embedSiteRight (t : ParallelDecisionTree ι α) (f : α → ParallelDecisionTree ι β)
    (x : ι → Bool) (η₁ : Site t → Bool) :
    Site (f (evalWithNoise t x η₁)) ↪ Site (bindTree t f) :=
  ⟨embedSiteRightFun t f x η₁, embedSiteRightFun_injective t f x η₁⟩

theorem embedSite_disjoint (t : ParallelDecisionTree ι α) (f : α → ParallelDecisionTree ι β)
    (x : ι → Bool) (η₁ : Site t → Bool)
    (s₁ : Site t) (s₂ : Site (f (evalWithNoise t x η₁))) :
    embedSiteLeft t f s₁ ≠ embedSiteRight t f x η₁ s₂ := by
  change embedSiteLeftFun t f s₁ ≠ embedSiteRightFun t f x η₁ s₂
  induction t with
  | leaf _ => exact s₁.elim
  | node m qs ch ih =>
    cases s₁ with
    | inl i => exact Sum.inl_ne_inr
    | inr p =>
      rcases p with ⟨a₁, r₁⟩
      intro h
      have hsig := Sum.inr.inj h
      have ha : a₁ = fun i => xor (x (qs i)) (η₁ (.inl i)) := congrArg Sigma.fst hsig
      subst ha
      have hr : embedSiteLeftFun (ch _) f r₁ =
          embedSiteRightFun (ch _) f x (fun s => η₁ (.inr ⟨_, s⟩)) s₂ :=
        eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
      exact ih _ (fun s => η₁ (.inr ⟨_, s⟩)) r₁ s₂ hr

theorem evalWithNoise_bindTree (t : ParallelDecisionTree ι α) (f : α → ParallelDecisionTree ι β)
    (x : ι → Bool) (η : Site (bindTree t f) → Bool) :
    evalWithNoise (bindTree t f) x η =
      evalWithNoise (f (evalWithNoise t x (η ∘ embedSiteLeft t f))) x
        (η ∘ embedSiteRight t f x (η ∘ embedSiteLeft t f)) := by
  change evalWithNoise (bindTree t f) x η =
    evalWithNoise (f (evalWithNoise t x (η ∘ embedSiteLeftFun t f))) x
      (η ∘ embedSiteRightFun t f x (η ∘ embedSiteLeftFun t f))
  induction t with
  | leaf a => rfl
  | node m qs ch ih =>
    exact ih (fun i => xor (x (qs i)) (η (.inl i))) (fun s => η (.inr ⟨_, s⟩))

/-- Compositional error bound for `bindTree` under ANY clairvoyant adversary:
if the second stage `f a` fails with probability at most `δ₂` whenever `G a` holds (against any
clairvoyant adversary), then the failure probability of `bindTree t f` under a clairvoyant
adversary `μ` is at most the failure probability of `G` under the marginal `μ₁` on `t` plus `δ₂`. -/
theorem clairvoyant_bindTree_le {ε δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (t : ParallelDecisionTree ι α) (f : α → ParallelDecisionTree ι β) (x : ι → Bool)
    (G : α → Prop) (Bad : β → Prop)
    {μ : PMF (Site (bindTree t f) → Bool)} (hμ : IsClairvoyantDist ε μ)
    (hstep : ∀ a, G a → ∀ μ₂ : PMF (Site (f a) → Bool), IsClairvoyantDist ε μ₂ →
      ((evalDist (f a) x μ₂).toOuterMeasure {b | Bad b}).toReal ≤ δ₂) :
    ∃ μ₁ : PMF (Site t → Bool), IsClairvoyantDist ε μ₁ ∧
      ((evalDist (bindTree t f) x μ).toOuterMeasure {b | Bad b}).toReal ≤
        ((evalDist t x μ₁).toOuterMeasure {a | ¬ G a}).toReal + δ₂ := by
  classical
  let eL := embedSiteLeft t f
  let μ₁ : PMF (Site t → Bool) := μ.map (fun η s => η (eL s))
  have hμ₁ : IsClairvoyantDist ε μ₁ := hμ.map_restrict eL
  refine ⟨μ₁, hμ₁, ?_⟩
  rw [evalDist, evalDist, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply,
    toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
  have hfiber :
      ∑ η : Site (bindTree t f) → Bool,
          (if η ∈ evalWithNoise (bindTree t f) x ⁻¹' {b | Bad b} then (μ η).toReal else 0) =
        ∑ η₁ : Site t → Bool,
          ∑ η ∈ Finset.univ.filter (fun η : Site (bindTree t f) → Bool =>
              (fun s => η (eL s)) = η₁),
            if Bad (evalWithNoise (bindTree t f) x η) then (μ η).toReal else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun η s => η (eL s))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun η₁ _ => Finset.sum_congr rfl fun η _ => ?_
    by_cases h : Bad (evalWithNoise (bindTree t f) x η)
    · have h' : η ∈ evalWithNoise (bindTree t f) x ⁻¹' {b | Bad b} := h
      rw [ite_eq_left h', ite_eq_left h]
    · have h' : η ∉ evalWithNoise (bindTree t f) x ⁻¹' {b | Bad b} := h
      rw [ite_eq_right h', ite_eq_right h]
  rw [hfiber]
  have hbound_η₁ : ∀ η₁ : Site t → Bool,
      (∑ η ∈ Finset.univ.filter (fun η : Site (bindTree t f) → Bool =>
          (fun s => η (eL s)) = η₁),
        if Bad (evalWithNoise (bindTree t f) x η) then (μ η).toReal else 0) ≤
      (if ¬ G (evalWithNoise t x η₁) then (μ₁ η₁).toReal else 0) +
        (μ₁ η₁).toReal * δ₂ := by
    intro η₁
    have hμ₁_eq : (μ₁ η₁).toReal =
        ∑ η ∈ Finset.univ.filter (fun η : Site (bindTree t f) → Bool =>
            (fun s => η (eL s)) = η₁), (μ η).toReal := by
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun η _ => by split_ifs <;> simp [PMF.apply_ne_top])]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun η _ => ?_
      by_cases h : (fun s => η (eL s)) = η₁
      · rw [ite_eq_left h.symm, ite_eq_left h]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, ENNReal.toReal_zero]
    by_cases hG : G (evalWithNoise t x η₁)
    · rw [ite_eq_right (not_not.mpr hG), zero_add]
      by_cases hsupp : (μ₁ η₁).toReal = 0
      · rw [hsupp, zero_mul]
        have hall0 : ∀ η ∈ Finset.univ.filter (fun η : Site (bindTree t f) → Bool =>
            (fun s => η (eL s)) = η₁), (μ η).toReal = 0 := by
          intro η hη
          have hle := Finset.single_le_sum (f := fun η => (μ η).toReal)
            (fun _ _ => ENNReal.toReal_nonneg) hη
          linarith [ENNReal.toReal_nonneg (a := μ η)]
        refine (Finset.sum_eq_zero fun η hη => ?_).le
        split_ifs <;> simp [hall0 η hη]
      · have hpos_real : 0 < (μ₁ η₁).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hsupp)
        set E : Set (Site (bindTree t f) → Bool) := {η | (fun s => η (eL s)) = η₁}
        have hP_eq : (μ.toOuterMeasure E).toReal = (μ₁ η₁).toReal := by
          rw [toOuterMeasure_apply_toReal, hμ₁_eq, Finset.sum_filter]
          refine Finset.sum_congr rfl fun η _ => ?_
          by_cases h : (fun s => η (eL s)) = η₁
          · have h' : η ∈ E := h
            rw [ite_eq_left h', ite_eq_left h]
          · have h' : η ∉ E := h
            rw [ite_eq_right h', ite_eq_right h]
        have hpos_mem : ∃ η ∈ E, η ∈ μ.support := by
          rw [← toOuterMeasure_toReal_pos_iff, hP_eq]
          exact hpos_real
        let eR := embedSiteRight t f x η₁
        let μ₂ : PMF (Site (f (evalWithNoise t x η₁)) → Bool) :=
          (μ.filter E hpos_mem).map (fun η s => η (eR s))
        have hμ₂ : IsClairvoyantDist ε μ₂ :=
          hμ.filter_disjoint eR eL (fun s₂ s₁ => (embedSite_disjoint t f x η₁ s₁ s₂).symm)
            η₁ hpos_mem
        have hstep' := hstep (evalWithNoise t x η₁) hG μ₂ hμ₂
        rw [evalDist, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply,
          toOuterMeasure_apply_toReal] at hstep'
        have hsum_eq :
            (∑ η : Site (bindTree t f) → Bool,
                if η ∈ (fun η s => η (eR s)) ⁻¹'
                    (evalWithNoise (f (evalWithNoise t x η₁)) x ⁻¹' {b | Bad b})
                then (μ.filter E hpos_mem η).toReal else 0) =
            (∑ η ∈ Finset.univ.filter (fun η : Site (bindTree t f) → Bool =>
                (fun s => η (eL s)) = η₁),
              if Bad (evalWithNoise (bindTree t f) x η) then (μ η).toReal else 0) /
                (μ₁ η₁).toReal := by
          rw [Finset.sum_div, Finset.sum_filter]
          refine Finset.sum_congr rfl fun η _ => ?_
          by_cases hE : (fun s => η (eL s)) = η₁
          · have hE' : η ∈ E := hE
            have heval : evalWithNoise (bindTree t f) x η =
                evalWithNoise (f (evalWithNoise t x η₁)) x (fun s => η (eR s)) := by
              have hcomp : η ∘ eL = η₁ := hE
              have hbw := evalWithNoise_bindTree t f x η
              change evalWithNoise (bindTree t f) x η =
                evalWithNoise (f (evalWithNoise t x (η ∘ eL))) x
                  (η ∘ embedSiteRight t f x (η ∘ eL)) at hbw
              rw [hcomp] at hbw
              exact hbw
            rw [ite_eq_left hE, filter_apply_toReal μ E hpos_mem η, ite_eq_left hE', hP_eq]
            by_cases hB : Bad (evalWithNoise (bindTree t f) x η)
            · have hB' : η ∈ (fun η s => η (eR s)) ⁻¹'
                  (evalWithNoise (f (evalWithNoise t x η₁)) x ⁻¹' {b | Bad b}) := by
                change Bad (evalWithNoise (f (evalWithNoise t x η₁)) x (fun s => η (eR s)))
                rwa [← heval]
              rw [ite_eq_left hB', ite_eq_left hB]
            · have hB' : η ∉ (fun η s => η (eR s)) ⁻¹'
                  (evalWithNoise (f (evalWithNoise t x η₁)) x ⁻¹' {b | Bad b}) := by
                change ¬ Bad (evalWithNoise (f (evalWithNoise t x η₁)) x (fun s => η (eR s)))
                rwa [← heval]
              rw [ite_eq_right hB', ite_eq_right hB, zero_div]
          · have hE' : η ∉ E := hE
            rw [ite_eq_right hE, filter_apply_toReal μ E hpos_mem η, ite_eq_right hE']
            split_ifs <;> rfl
        rw [hsum_eq, div_le_iff₀ hpos_real, mul_comm] at hstep'
        exact hstep'
    · rw [ite_eq_left hG]
      calc (∑ η ∈ Finset.univ.filter (fun η : Site (bindTree t f) → Bool =>
              (fun s => η (eL s)) = η₁),
            if Bad (evalWithNoise (bindTree t f) x η) then (μ η).toReal else 0)
          ≤ ∑ η ∈ Finset.univ.filter (fun η : Site (bindTree t f) → Bool =>
              (fun s => η (eL s)) = η₁), (μ η).toReal := by
            refine Finset.sum_le_sum fun η _ => ?_
            split_ifs
            · exact le_rfl
            · exact ENNReal.toReal_nonneg
        _ = (μ₁ η₁).toReal := hμ₁_eq.symm
        _ ≤ (μ₁ η₁).toReal + (μ₁ η₁).toReal * δ₂ := by
            have : 0 ≤ (μ₁ η₁).toReal * δ₂ := mul_nonneg ENNReal.toReal_nonneg hδ₂
            linarith
  have hsum_left :
      ∑ η₁ : Site t → Bool, (if ¬ G (evalWithNoise t x η₁) then (μ₁ η₁).toReal else 0) =
      ∑ η₁ : Site t → Bool,
        if η₁ ∈ evalWithNoise t x ⁻¹' {a | ¬ G a} then (μ₁ η₁).toReal else 0 := by
    refine Finset.sum_congr rfl fun η₁ _ => ?_
    by_cases h : ¬ G (evalWithNoise t x η₁)
    · have h' : η₁ ∈ evalWithNoise t x ⁻¹' {a | ¬ G a} := h
      rw [ite_eq_left h, ite_eq_left h']
    · have h' : η₁ ∉ evalWithNoise t x ⁻¹' {a | ¬ G a} := h
      rw [ite_eq_right h, ite_eq_right h']
  have hmain_le :
      (∑ η₁ : Site t → Bool,
        ∑ η ∈ Finset.univ.filter (fun η : Site (bindTree t f) → Bool =>
            (fun s => η (eL s)) = η₁),
          if Bad (evalWithNoise (bindTree t f) x η) then (μ η).toReal else 0) ≤
      ∑ η₁ : Site t → Bool,
        ((if ¬ G (evalWithNoise t x η₁) then (μ₁ η₁).toReal else 0) + (μ₁ η₁).toReal * δ₂) :=
    Finset.sum_le_sum fun η₁ _ => hbound_η₁ η₁
  calc (∑ η₁ : Site t → Bool,
          ∑ η ∈ Finset.univ.filter (fun η : Site (bindTree t f) → Bool =>
              (fun s => η (eL s)) = η₁),
            if Bad (evalWithNoise (bindTree t f) x η) then (μ η).toReal else 0)
      ≤ ∑ η₁ : Site t → Bool,
          ((if ¬ G (evalWithNoise t x η₁) then (μ₁ η₁).toReal else 0) +
            (μ₁ η₁).toReal * δ₂) := hmain_le
    _ = (∑ η₁ : Site t → Bool,
          if η₁ ∈ evalWithNoise t x ⁻¹' {a | ¬ G a} then (μ₁ η₁).toReal else 0) +
        (∑ η₁ : Site t → Bool, (μ₁ η₁).toReal) * δ₂ := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, hsum_left]
    _ = (∑ η₁ : Site t → Bool,
          if η₁ ∈ evalWithNoise t x ⁻¹' {a | ¬ G a} then (μ₁ η₁).toReal else 0) + δ₂ := by
          rw [sum_toReal, one_mul]

/-- Parallel product of two decision trees: runs both trees in lockstep, taking the maximum number
of rounds and at most the sum of their query counts. -/
def prodTree : ParallelDecisionTree ι α → ParallelDecisionTree ι β →
    ParallelDecisionTree ι (α × β)
  | .leaf a, t₂ => t₂.mapOutput (fun b => (a, b))
  | .node m₁ qs₁ ch₁, .leaf b =>
    .node m₁ qs₁ (fun ans₁ => prodTree (ch₁ ans₁) (.leaf b))
  | .node m₁ qs₁ ch₁, .node m₂ qs₂ ch₂ =>
    .node (m₁ + m₂) (Fin.append qs₁ qs₂) fun ans =>
      prodTree (ch₁ (fun i => ans (Fin.castAdd m₂ i)))
        (ch₂ (fun j => ans (Fin.natAdd m₁ j)))

theorem prodTree_leaf (a : α) (t₂ : ParallelDecisionTree ι β) :
    prodTree (.leaf a) t₂ = t₂.mapOutput (fun b => (a, b)) := by rfl

theorem prodTree_node_leaf (m₁ : ℕ) (qs₁ : Fin m₁ → ι)
    (ch₁ : (Fin m₁ → Bool) → ParallelDecisionTree ι α) (b : β) :
    prodTree (.node m₁ qs₁ ch₁) (.leaf b : ParallelDecisionTree ι β) =
      .node m₁ qs₁ (fun ans₁ => prodTree (ch₁ ans₁) (.leaf b)) := by rfl

theorem prodTree_node_node (m₁ : ℕ) (qs₁ : Fin m₁ → ι)
    (ch₁ : (Fin m₁ → Bool) → ParallelDecisionTree ι α)
    (m₂ : ℕ) (qs₂ : Fin m₂ → ι)
    (ch₂ : (Fin m₂ → Bool) → ParallelDecisionTree ι β) :
    prodTree (.node m₁ qs₁ ch₁) (.node m₂ qs₂ ch₂) =
      .node (m₁ + m₂) (Fin.append qs₁ qs₂) (fun ans =>
        prodTree (ch₁ (fun i => ans (Fin.castAdd m₂ i)))
          (ch₂ (fun j => ans (Fin.natAdd m₁ j)))) := by rfl

theorem rounds_prodTree_le (t₁ : ParallelDecisionTree ι α) (t₂ : ParallelDecisionTree ι β) :
    (prodTree t₁ t₂).rounds ≤ max t₁.rounds t₂.rounds := by
  induction t₁ generalizing t₂ with
  | leaf a =>
    rw [prodTree_leaf, rounds_mapOutput, rounds_leaf, zero_max]
  | node m₁ qs₁ ch₁ ih₁ =>
    cases t₂ with
    | leaf b =>
      rw [prodTree_node_leaf]
      simp only [rounds, max_zero]
      have hsup : Finset.univ.sup (fun ans => (prodTree (ch₁ ans) (.leaf b)).rounds) ≤
          Finset.univ.sup (fun ans => (ch₁ ans).rounds) := by
        refine Finset.sup_le fun ans _ => ?_
        have h1 := ih₁ ans (.leaf b)
        simp only [rounds_leaf, max_zero] at h1
        exact le_trans h1 (Finset.le_sup (f := fun a => (ch₁ a).rounds) (Finset.mem_univ ans))
      omega
    | node m₂ qs₂ ch₂ =>
      rw [prodTree_node_node]
      simp only [rounds]
      have hsup :
          Finset.univ.sup (fun ans : Fin (m₁ + m₂) → Bool =>
            (prodTree (ch₁ (fun i => ans (Fin.castAdd m₂ i)))
              (ch₂ (fun j => ans (Fin.natAdd m₁ j)))).rounds) ≤
          max (Finset.univ.sup (fun ans => (ch₁ ans).rounds))
              (Finset.univ.sup (fun ans => (ch₂ ans).rounds)) := by
        refine Finset.sup_le fun ans _ => ?_
        refine le_trans (ih₁ _ _) (max_le_max ?_ ?_)
        · exact Finset.le_sup (f := fun a => (ch₁ a).rounds) (Finset.mem_univ _)
        · exact Finset.le_sup (f := fun a => (ch₂ a).rounds) (Finset.mem_univ _)
      omega

theorem queries_prodTree_le (t₁ : ParallelDecisionTree ι α) (t₂ : ParallelDecisionTree ι β) :
    (prodTree t₁ t₂).queries ≤ t₁.queries + t₂.queries := by
  induction t₁ generalizing t₂ with
  | leaf a =>
    rw [prodTree_leaf, queries_mapOutput, queries_leaf, zero_add]
  | node m₁ qs₁ ch₁ ih₁ =>
    cases t₂ with
    | leaf b =>
      rw [prodTree_node_leaf]
      simp only [queries, add_zero]
      have hsup : Finset.univ.sup (fun ans => (prodTree (ch₁ ans) (.leaf b)).queries) ≤
          Finset.univ.sup (fun ans => (ch₁ ans).queries) := by
        refine Finset.sup_le fun ans _ => ?_
        have h1 := ih₁ ans (.leaf b)
        simp only [queries_leaf, add_zero] at h1
        exact le_trans h1 (Finset.le_sup (f := fun a => (ch₁ a).queries) (Finset.mem_univ ans))
      omega
    | node m₂ qs₂ ch₂ =>
      rw [prodTree_node_node]
      simp only [queries]
      have hsup :
          Finset.univ.sup (fun ans : Fin (m₁ + m₂) → Bool =>
            (prodTree (ch₁ (fun i => ans (Fin.castAdd m₂ i)))
              (ch₂ (fun j => ans (Fin.natAdd m₁ j)))).queries) ≤
          Finset.univ.sup (fun ans => (ch₁ ans).queries) +
          Finset.univ.sup (fun ans => (ch₂ ans).queries) := by
        refine Finset.sup_le fun ans _ => ?_
        refine le_trans (ih₁ _ _) (Nat.add_le_add ?_ ?_)
        · exact Finset.le_sup (f := fun a => (ch₁ a).queries) (Finset.mem_univ _)
        · exact Finset.le_sup (f := fun a => (ch₂ a).queries) (Finset.mem_univ _)
      omega

theorem evalRandom_prodTree (ε : ℝ) (t₁ : ParallelDecisionTree ι α)
    (t₂ : ParallelDecisionTree ι β) (x : ι → Bool) :
    evalRandom ε (prodTree t₁ t₂) x =
      (evalRandom ε t₁ x).bind (fun a => (evalRandom ε t₂ x).map (fun b => (a, b))) := by
  induction t₁ generalizing t₂ with
  | leaf a =>
    rw [prodTree_leaf, evalRandom_mapOutput, evalRandom, PMF.pure_bind]
  | node m₁ qs₁ ch₁ ih₁ =>
    cases t₂ with
    | leaf b =>
      rw [prodTree_node_leaf]
      simp only [evalRandom, PMF.bind_bind]
      congr 1
      funext η₁
      simpa [evalRandom] using ih₁ _ (.leaf b)
    | node m₂ qs₂ ch₂ =>
      classical
      rw [prodTree_node_node]
      simp only [evalRandom]
      let eAdd : (Fin (m₁ + m₂) → Bool) ≃ (Fin m₁ → Bool) × (Fin m₂ → Bool) :=
        { toFun := fun η => (fun i => η (Fin.castAdd m₂ i), fun j => η (Fin.natAdd m₁ j))
          invFun := fun p => Fin.append p.1 p.2
          left_inv := fun η => by
            funext k
            refine Fin.addCases (fun i => ?_) (fun j => ?_) k
            · simp [Fin.append_left]
            · simp [Fin.append_right]
          right_inv := fun ⟨η₁, η₂⟩ => by
            ext i
            · simp [Fin.append_left]
            · simp [Fin.append_right] }
      have hsplit :
          randomDist (Fin (m₁ + m₂)) ε =
            (randomDist (Fin m₁) ε).bind fun η₁ =>
              (randomDist (Fin m₂) ε).map fun η₂ => Fin.append η₁ η₂ := by
        ext η
        rw [PMF.bind_apply, tsum_fintype]
        rw [Finset.sum_eq_single (fun i => η (Fin.castAdd m₂ i))]
        · rw [PMF.map_apply, tsum_fintype]
          rw [Finset.sum_eq_single (fun j => η (Fin.natAdd m₁ j))]
          · have heq : η = Fin.append (fun i => η (Fin.castAdd m₂ i))
                (fun j => η (Fin.natAdd m₁ j)) := (eAdd.left_inv η).symm
            rw [ite_eq_left heq, randomDist_apply, randomDist_apply, randomDist_apply,
              Fin.prod_univ_add]
          · intro η₂ _ hne
            have hne' : η ≠ Fin.append (fun i => η (Fin.castAdd m₂ i)) η₂ := by
              intro heq
              apply hne
              have := congrArg eAdd heq
              simpa [eAdd] using (Prod.mk.inj this.symm).2
            exact ite_eq_right hne'
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro η₁ _ hne
          rw [PMF.map_apply, tsum_fintype]
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun η₂ _ => ?_)
          have hne' : η ≠ Fin.append η₁ η₂ := by
            intro heq
            apply hne
            have := congrArg eAdd heq
            simpa [eAdd] using (Prod.mk.inj this.symm).1
          exact ite_eq_right hne'
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsplit, PMF.bind_bind, PMF.bind_bind]
      congr 1
      funext η₁
      rw [PMF.bind_map]
      dsimp only [Function.comp_def]
      have hstep : ∀ η₂ : Fin m₂ → Bool,
          evalRandom ε
            (prodTree
              (ch₁ fun i => xor (x (Fin.append qs₁ qs₂ (Fin.castAdd m₂ i)))
                (Fin.append η₁ η₂ (Fin.castAdd m₂ i)))
              (ch₂ fun j => xor (x (Fin.append qs₁ qs₂ (Fin.natAdd m₁ j)))
                (Fin.append η₁ η₂ (Fin.natAdd m₁ j)))) x =
          (evalRandom ε (ch₁ fun i => xor (x (qs₁ i)) (η₁ i)) x).bind fun a =>
            (evalRandom ε (ch₂ fun j => xor (x (qs₂ j)) (η₂ j)) x).map fun b => (a, b) := by
        intro η₂
        have ha1 : (fun i => xor (x (Fin.append qs₁ qs₂ (Fin.castAdd m₂ i)))
            (Fin.append η₁ η₂ (Fin.castAdd m₂ i))) = fun i => xor (x (qs₁ i)) (η₁ i) := by
          funext i; rw [Fin.append_left, Fin.append_left]
        have ha2 : (fun j => xor (x (Fin.append qs₁ qs₂ (Fin.natAdd m₁ j)))
            (Fin.append η₁ η₂ (Fin.natAdd m₁ j))) = fun j => xor (x (qs₂ j)) (η₂ j) := by
          funext j; rw [Fin.append_right, Fin.append_right]
        rw [ha1, ha2]
        exact ih₁ _ _
      simp_rw [hstep]
      rw [PMF.bind_comm]
      congr 1
      funext a
      rw [PMF.map_bind]

/-- Sequencing a leaf tree passes its value directly to the continuation. -/
theorem bindTree_leaf (a : α) (f : α → ParallelDecisionTree ι β) :
    bindTree (.leaf a) f = f a := rfl

/-- Sequencing a node tree preserves its first round and sequences every child subtree. -/
theorem bindTree_node (m : ℕ) (qs : Fin m → ι)
    (ch : (Fin m → Bool) → ParallelDecisionTree ι α)
    (f : α → ParallelDecisionTree ι β) :
    bindTree (.node m qs ch) f = .node m qs (fun ans => bindTree (ch ans) f) := rfl

end ParallelDecisionTree

/-! ### Randomized Parallel Decision Trees -/

/-- A randomized parallel decision tree is a probability distribution (`PMF`) over deterministic
parallel decision trees. -/
abbrev RandomizedPDT (ι β : Type*) : Type _ :=
  PMF (ParallelDecisionTree ι β)

namespace RandomizedPDT

variable {ι β : Type*}

/-- Every tree in the support of `T` uses at most `r` rounds. -/
@[expose] def RoundsLe (T : RandomizedPDT ι β) (r : ℕ) : Prop :=
  ∀ t ∈ T.support, t.rounds ≤ r

/-- Every tree in the support of `T` uses at most `Q` queries. -/
@[expose] def QueriesLe (T : RandomizedPDT ι β) (Q : ℕ) : Prop :=
  ∀ t ∈ T.support, t.queries ≤ Q

/-- Output distribution of a randomized PNDT under the random noise model `ε`. -/
@[expose] noncomputable def evalRandom (ε : ℝ) (T : RandomizedPDT ι β) (x : ι → Bool) : PMF β :=
  T.bind (fun t => t.evalRandom ε x)

/-- Error probability of a randomized PNDT on input `x` against target value `y` under random
noise `ε`. -/
@[expose] noncomputable def errorProbRandom (ε : ℝ) (T : RandomizedPDT ι β)
    (x : ι → Bool) (y : β) : ℝ :=
  ((T.evalRandom ε x).toOuterMeasure {b | b ≠ y}).toReal

/-- Random-noise evaluation of a deterministic tree lifted via `PMF.pure`. -/
theorem evalRandom_pure (ε : ℝ) (t : ParallelDecisionTree ι β) (x : ι → Bool) :
    evalRandom ε (PMF.pure t) x = t.evalRandom ε x :=
  PMF.pure_bind _ _

/-- Random-noise evaluation of a mapped family of trees. -/
theorem evalRandom_map {γ : Type*} (ε : ℝ) (μ : PMF γ)
    (f : γ → ParallelDecisionTree ι β) (x : ι → Bool) :
    evalRandom ε (μ.map f) x = μ.bind (fun a => (f a).evalRandom ε x) :=
  PMF.bind_map _ _ _

/-- Random-noise evaluation of a bound family of randomized trees. -/
theorem evalRandom_bind {γ : Type*} (ε : ℝ) (μ : PMF γ)
    (f : γ → RandomizedPDT ι β) (x : ι → Bool) :
    evalRandom ε (μ.bind f) x = μ.bind (fun a => (f a).evalRandom ε x) :=
  PMF.bind_bind _ _ _

/-- If a randomized simulation `f t` matches `t.evalRandom ε₁ x₁` pointwise, then binding `T` with
`f` matches `T.evalRandom ε₁ x₁`. -/
theorem evalRandom_bind_eq {ι₁ ι₂ : Type*} {ε₁ ε₂ : ℝ} (T : RandomizedPDT ι₁ β)
    (f : ParallelDecisionTree ι₁ β → RandomizedPDT ι₂ β) (x₁ : ι₁ → Bool) (x₂ : ι₂ → Bool)
    (h : ∀ t, (f t).evalRandom ε₂ x₂ = t.evalRandom ε₁ x₁) :
    evalRandom ε₂ (T.bind f) x₂ = T.evalRandom ε₁ x₁ := by
  rw [evalRandom_bind, evalRandom]
  congr 1; funext t
  exact h t

/-- Associativity of binding on the output of `RandomizedPDT.evalRandom`. -/
theorem evalRandom_bind_left {γ : Type*} (ε : ℝ) (T : RandomizedPDT ι β)
    (x : ι → Bool) (g : β → PMF γ) :
    (T.evalRandom ε x).bind g = T.bind (fun t => (t.evalRandom ε x).bind g) :=
  PMF.bind_bind _ _ _

/-- Mapping on the output of `RandomizedPDT.evalRandom` pushes inside the tree distribution. -/
theorem map_evalRandom {γ : Type*} (ε : ℝ) (T : RandomizedPDT ι β)
    (x : ι → Bool) (g : β → γ) :
    (T.evalRandom ε x).map g = T.bind (fun t => (t.evalRandom ε x).map g) :=
  PMF.map_bind _ _ _

/-- Post-composing tree outputs with `g` maps the random-noise output distribution by `g`. -/
theorem evalRandom_mapOutput {γ : Type*} (ε : ℝ) (T : RandomizedPDT ι β)
    (g : β → γ) (x : ι → Bool) :
    evalRandom ε (T.map fun t => t.mapOutput g) x = (T.evalRandom ε x).map g := by
  rw [evalRandom_map, map_evalRandom]
  congr 1; funext t
  exact t.evalRandom_mapOutput ε g x

/-- Remapping queries of a randomized PNDT evaluates on the pulled-back input `x ∘ f`. -/
theorem evalRandom_mapQueries {ι' : Type*} (ε : ℝ) (T : RandomizedPDT ι β)
    (f : ι → ι') (x : ι' → Bool) :
    evalRandom ε (T.map fun t => t.mapQueries f) x = T.evalRandom ε (x ∘ f) := by
  rw [evalRandom_map, evalRandom]
  congr 1; funext t
  exact t.evalRandom_mapQueries ε f x

/-- Sequencing every tree in `T` with `f` binds the random-noise output distribution with `f`. -/
theorem evalRandom_bindTree_map {γ : Type*} (ε : ℝ) (T : RandomizedPDT ι β)
    (f : β → ParallelDecisionTree ι γ) (x : ι → Bool) :
    evalRandom ε (T.map fun t => t.bindTree f) x =
      (T.evalRandom ε x).bind (fun a => (f a).evalRandom ε x) := by
  rw [evalRandom_map, evalRandom_bind_left]
  congr 1; funext t
  exact ParallelDecisionTree.evalRandom_bindTree ε t f x

/-- Random-noise error probability of a deterministic tree lifted via `PMF.pure`. -/
theorem errorProbRandom_pure (ε : ℝ) (t : ParallelDecisionTree ι β)
    (x : ι → Bool) (y : β) :
    errorProbRandom ε (PMF.pure t) x y =
      ((t.evalRandom ε x).toOuterMeasure {b | b ≠ y}).toReal := by
  rw [errorProbRandom, evalRandom_pure]

/-- Expressing `errorProbRandom` via any distribution equal to `T.evalRandom ε x`. -/
theorem errorProbRandom_eq_of_evalRandom {ε : ℝ} {T : RandomizedPDT ι β}
    {x : ι → Bool} {y : β} {μ : PMF β} (h : T.evalRandom ε x = μ) :
    T.errorProbRandom ε x y = (μ.toOuterMeasure {b | b ≠ y}).toReal := by
  rw [errorProbRandom, h]

/-- Congruence for `errorProbRandom` under equal output distributions and targets. -/
theorem errorProbRandom_congr {ι₁ ι₂ : Type*} {ε : ℝ} {T₁ : RandomizedPDT ι₁ β}
    {T₂ : RandomizedPDT ι₂ β} {x₁ : ι₁ → Bool} {x₂ : ι₂ → Bool} {y₁ y₂ : β}
    (hd : T₁.evalRandom ε x₁ = T₂.evalRandom ε x₂) (hy : y₁ = y₂) :
    T₁.errorProbRandom ε x₁ y₁ = T₂.errorProbRandom ε x₂ y₂ := by
  rw [errorProbRandom, errorProbRandom, hd, hy]

/-- Finite-sum expansion of `errorProbRandom` for a mapped family of deterministic trees. -/
theorem errorProbRandom_map_eq_sum {γ : Type*} [Fintype γ] (ε : ℝ) (μ : PMF γ)
    (f : γ → ParallelDecisionTree ι β) (x : ι → Bool) (y : β) :
    errorProbRandom ε (μ.map f) x y =
      ∑ a : γ, (μ a).toReal * (((f a).evalRandom ε x).toOuterMeasure {b | b ≠ y}).toReal := by
  have hbind : ((μ.bind fun a => (f a).evalRandom ε x).toOuterMeasure {b | b ≠ y}) =
      ∑' a, μ a * ((f a).evalRandom ε x).toOuterMeasure {b | b ≠ y} := by
    rw [PMF.toOuterMeasure_apply]
    simp_rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun b => ?_
    by_cases hb : b ∈ ({b | b ≠ y} : Set β)
    · simp only [Set.indicator, hb, ite_true, PMF.bind_apply]
    · simp only [Set.indicator, hb, ite_false, mul_zero, tsum_zero]
  rw [errorProbRandom, evalRandom_map, hbind, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (toOuterMeasure_ne_top _ _))]
  simp_rw [ENNReal.toReal_mul]

/-- A randomized PNDT computes `f` with error strictly less than `δ` under the random noise
model `ε`. -/
@[expose] def ComputesRandomLt (ε δ : ℝ) (T : RandomizedPDT ι β) (f : (ι → Bool) → β) : Prop :=
  ∀ x, T.errorProbRandom ε x (f x) < δ

/-- A randomized PNDT computes `f` with error at most `δ` under the random noise model `ε`. -/
@[expose] def ComputesRandomLe (ε δ : ℝ) (T : RandomizedPDT ι β) (f : (ι → Bool) → β) : Prop :=
  ∀ x, T.errorProbRandom ε x (f x) ≤ δ

/-- A randomized PNDT computes `f` with error at most `δ` against every clairvoyant adversary
(which is assigned per deterministic tree `t` in the support). -/
@[expose] def ComputesClairvoyantLe (ε δ : ℝ) (T : RandomizedPDT ι β)
    (f : (ι → Bool) → β) : Prop :=
  ∀ (x : ι → Bool) (adv : (t : ParallelDecisionTree ι β) → PMF (t.Site → Bool)),
    (∀ t, IsClairvoyantDist ε (adv t)) →
    ((T.bind (fun t => t.evalDist x (adv t))).toOuterMeasure {b | b ≠ f x}).toReal ≤ δ

/-- A randomized PNDT computes `f` with error at most `δ` against every static adversary. -/
@[expose] def ComputesStaticLe (ε δ : ℝ) (T : RandomizedPDT ι β) (f : (ι → Bool) → β) : Prop :=
  ∀ (x : ι → Bool) (adv : (t : ParallelDecisionTree ι β) → PMF (t.Site → Bool)),
    (∀ t, IsStaticDist ε (adv t)) →
    ((T.bind (fun t => t.evalDist x (adv t))).toOuterMeasure {b | b ≠ f x}).toReal ≤ δ

theorem ComputesClairvoyantLe.computesStaticLe {ε δ : ℝ} {T : RandomizedPDT ι β}
    {f : (ι → Bool) → β} (hε1 : ε ≤ 1) (h : T.ComputesClairvoyantLe ε δ f) :
    T.ComputesStaticLe ε δ f :=
  fun x adv hadv => h x adv fun t => (hadv t).isClairvoyantDist hε1

theorem ComputesStaticLe.computesRandomLe {ε δ : ℝ} {T : RandomizedPDT ι β}
    {f : (ι → Bool) → β} (hε0 : 0 ≤ ε) (h : T.ComputesStaticLe ε δ f) :
    T.ComputesRandomLe ε δ f := by
  intro x
  have h1 := h x (fun t => randomDist t.Site ε) (fun _ => isStaticDist_randomDist hε0)
  have heq : T.bind (fun t => t.evalDist x (randomDist t.Site ε)) = T.evalRandom ε x := by
    simp only [evalRandom]
    congr 1
    funext t
    exact t.evalDist_randomNoise ε x
  rwa [heq] at h1

end RandomizedPDT

/-! ### Target Functions: `OR_n`, `WHP_n`, and `MAX_n` -/

/-- The Boolean `OR_n` function on `Fin n → Bool`. -/
@[expose] def orFn (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide (∃ i : Fin n, x i = true)

theorem orFn_eq_true_iff {n : ℕ} {x : Fin n → Bool} :
    orFn n x = true ↔ ∃ i : Fin n, x i = true := by
  simp [orFn]

theorem orFn_eq_false_iff {n : ℕ} {x : Fin n → Bool} :
    orFn n x = false ↔ ∀ i : Fin n, x i = false := by
  simp [orFn]

/-- The `k`-th unit vector `e_k ∈ {0, 1}^{2n}` for the Which Half Problem `WHP_n`. -/
@[expose] def whpInput (n : ℕ) (k : Fin (2 * n)) : Fin (2 * n) → Bool :=
  fun i => decide (i = k)

/-- The `k`-th unit vector evaluates to `true` at coordinate `k`. -/
theorem whpInput_self (n : ℕ) (k : Fin (2 * n)) : whpInput n k k = true := by
  simp [whpInput]

/-- The `k`-th unit vector evaluates to `false` at any coordinate `i ≠ k`. -/
theorem whpInput_ne {n : ℕ} {k i : Fin (2 * n)} (h : i ≠ k) : whpInput n k i = false := by
  simp [whpInput, h]

/-- `whpInput n k i = true` iff `i = k`. -/
theorem whpInput_eq_true_iff {n : ℕ} {k i : Fin (2 * n)} :
    whpInput n k i = true ↔ i = k := by
  simp [whpInput]

/-- `whpInput n k i = false` iff `i ≠ k`. -/
theorem whpInput_eq_false_iff {n : ℕ} {k i : Fin (2 * n)} :
    whpInput n k i = false ↔ i ≠ k := by
  simp [whpInput]

/-- Equality of two unit-vector entries reduces to equivalence of their index equalities. -/
theorem whpInput_eq_iff_eq {n₁ n₂ : ℕ} {k₁ i₁ : Fin (2 * n₁)} {k₂ i₂ : Fin (2 * n₂)} :
    whpInput n₁ k₁ i₁ = whpInput n₂ k₂ i₂ ↔ (i₁ = k₁ ↔ i₂ = k₂) := by
  simp [whpInput]

/-- The target Boolean output of `WHP_n` on `e_k`: `false` if `k < n`, `true` if `k ≥ n`. -/
@[expose] def whpTarget (n : ℕ) (k : Fin (2 * n)) : Bool :=
  decide (n ≤ k.val)

/-- `whpTarget n k = true` iff `n ≤ k.val`. -/
theorem whpTarget_eq_true_iff {n : ℕ} {k : Fin (2 * n)} :
    whpTarget n k = true ↔ n ≤ k.val := by
  simp [whpTarget]

/-- `whpTarget n k = false` iff `k.val < n`. -/
theorem whpTarget_eq_false_iff {n : ℕ} {k : Fin (2 * n)} :
    whpTarget n k = false ↔ k.val < n := by
  simp [whpTarget]

/-- `whpTarget n k = false` when `k.val < n`. -/
theorem whpTarget_of_lt {n : ℕ} {k : Fin (2 * n)} (h : k.val < n) :
    whpTarget n k = false :=
  whpTarget_eq_false_iff.mpr h

/-- `whpTarget n k = true` when `n ≤ k.val`. -/
theorem whpTarget_of_le {n : ℕ} {k : Fin (2 * n)} (h : n ≤ k.val) :
    whpTarget n k = true :=
  whpTarget_eq_true_iff.mpr h

/-- Evaluating `OR_n` on the upper half of `whpInput n k` equals `whpTarget n k`. -/
theorem orFn_comp_whpInput (n : ℕ) (k : Fin (2 * n)) :
    orFn n (fun i : Fin n => whpInput n k ⟨n + i.val, by omega⟩) = whpTarget n k := by
  simp only [orFn, whpInput, whpTarget, decide_eq_true_eq]
  rw [decide_eq_decide]
  constructor
  · rintro ⟨i, hi⟩
    have hv : n + i.val = k.val := congrArg Fin.val hi
    omega
  · intro hge
    exact ⟨⟨k.val - n, by omega⟩, Fin.ext (by dsimp only; omega)⟩

/-- A comparison query on `n` elements specifies an ordered pair `(i, j)` of distinct indices. -/
abbrev CompQuery (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 ≠ p.2}

/-- The noiseless comparison oracle for a vector `y : Fin n → U` in a linear order:
query `(i, j)` returns `true` iff `y i < y j`. -/
@[expose] def compOracle {n : ℕ} {U : Type*} [LinearOrder U] (y : Fin n → U) :
    CompQuery n → Bool :=
  fun q => decide (y q.1.1 < y q.1.2)

/-- `compOracle y q = true` iff `y q.1.1 < y q.1.2`. -/
theorem compOracle_eq_true_iff {n : ℕ} {U : Type*} [LinearOrder U]
    {y : Fin n → U} {q : CompQuery n} :
    compOracle y q = true ↔ y q.1.1 < y q.1.2 := by
  simp [compOracle]

/-- `compOracle y q = false` iff `y q.1.2 ≤ y q.1.1`. -/
theorem compOracle_eq_false_iff {n : ℕ} {U : Type*} [LinearOrder U]
    {y : Fin n → U} {q : CompQuery n} :
    compOracle y q = false ↔ y q.1.2 ≤ y q.1.1 := by
  simp [compOracle]

/-- `compOracle y q = true` when `y q.1.1 < y q.1.2`. -/
theorem compOracle_of_lt {n : ℕ} {U : Type*} [LinearOrder U]
    {y : Fin n → U} {q : CompQuery n} (h : y q.1.1 < y q.1.2) :
    compOracle y q = true :=
  compOracle_eq_true_iff.mpr h

/-- `compOracle y q = false` when `y q.1.2 ≤ y q.1.1`. -/
theorem compOracle_of_le {n : ℕ} {U : Type*} [LinearOrder U]
    {y : Fin n → U} {q : CompQuery n} (h : y q.1.2 ≤ y q.1.1) :
    compOracle y q = false :=
  compOracle_eq_false_iff.mpr h

/-- The unique index achieving the maximum of an injective vector `y : Fin n → U` (`0 < n`). -/
noncomputable def maxIdx {n : ℕ} (hn : 0 < n) {U : Type*} [LinearOrder U]
    (y : Fin n → U) : Fin n :=
  Classical.choose (Finset.exists_max_image Finset.univ y
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)))

theorem le_apply_maxIdx {n : ℕ} (hn : 0 < n) {U : Type*} [LinearOrder U]
    (y : Fin n → U) (i : Fin n) : y i ≤ y (maxIdx hn y) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ y
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)))).2 i (Finset.mem_univ i)

theorem eq_maxIdx_of_forall_le {n : ℕ} (hn : 0 < n) {U : Type*} [LinearOrder U]
    {y : Fin n → U} (hy : Function.Injective y) {i : Fin n} (hi : ∀ j, y j ≤ y i) :
    i = maxIdx hn y :=
  hy (le_antisymm (le_apply_maxIdx hn y i) (hi (maxIdx hn y)))

/-- A deterministic PNCT `t` computes `MAX_n` with error at most `δ` against every clairvoyant
adversary with noise parameter `ε`. -/
@[expose] def DetPNCTComputesMaxClairvoyant {n : ℕ} (hn : 0 < n) (ε δ : ℝ)
    (t : ParallelDecisionTree (CompQuery n) (Fin n)) : Prop :=
  ∀ {U : Type} [LinearOrder U] (y : Fin n → U), Function.Injective y →
    ∀ μ : PMF (t.Site → Bool), IsClairvoyantDist ε μ →
      ((t.evalDist (compOracle y) μ).toOuterMeasure {j | j ≠ maxIdx hn y}).toReal ≤ δ

/-- A deterministic PNCT `t` computes `MAX_n` with error at most `δ` against every static
adversary with noise parameter `ε`. -/
@[expose] def DetPNCTComputesMaxStatic {n : ℕ} (hn : 0 < n) (ε δ : ℝ)
    (t : ParallelDecisionTree (CompQuery n) (Fin n)) : Prop :=
  ∀ {U : Type} [LinearOrder U] (y : Fin n → U), Function.Injective y →
    ∀ μ : PMF (t.Site → Bool), IsStaticDist ε μ →
      ((t.evalDist (compOracle y) μ).toOuterMeasure {j | j ≠ maxIdx hn y}).toReal ≤ δ

/-- A deterministic PNCT `t` computes `MAX_n` with error at most `δ` in the random noise model
with noise parameter `ε`. -/
@[expose] def DetPNCTComputesMaxRandom {n : ℕ} (hn : 0 < n) (ε δ : ℝ)
    (t : ParallelDecisionTree (CompQuery n) (Fin n)) : Prop :=
  ∀ {U : Type} [LinearOrder U] (y : Fin n → U), Function.Injective y →
    ((t.evalRandom ε (compOracle y)).toOuterMeasure {j | j ≠ maxIdx hn y}).toReal ≤ δ

/-- A randomized PNCT `T` computes `MAX_n` with error at most `δ` against every clairvoyant
adversary with noise parameter `ε`. -/
@[expose] def RandPNCTComputesMaxClairvoyant {n : ℕ} (hn : 0 < n) (ε δ : ℝ)
    (T : RandomizedPDT (CompQuery n) (Fin n)) : Prop :=
  ∀ {U : Type} [LinearOrder U] (y : Fin n → U), Function.Injective y →
    ∀ adv : (t : ParallelDecisionTree (CompQuery n) (Fin n)) → PMF (t.Site → Bool),
      (∀ t, IsClairvoyantDist ε (adv t)) →
      ((T.bind (fun t => t.evalDist (compOracle y) (adv t))).toOuterMeasure
        {j | j ≠ maxIdx hn y}).toReal ≤ δ

/-- A randomized PNCT `T` computes `MAX_n` with error at most `δ` against every static
adversary with noise parameter `ε`. -/
@[expose] def RandPNCTComputesMaxStatic {n : ℕ} (hn : 0 < n) (ε δ : ℝ)
    (T : RandomizedPDT (CompQuery n) (Fin n)) : Prop :=
  ∀ {U : Type} [LinearOrder U] (y : Fin n → U), Function.Injective y →
    ∀ adv : (t : ParallelDecisionTree (CompQuery n) (Fin n)) → PMF (t.Site → Bool),
      (∀ t, IsStaticDist ε (adv t)) →
      ((T.bind (fun t => t.evalDist (compOracle y) (adv t))).toOuterMeasure
        {j | j ≠ maxIdx hn y}).toReal ≤ δ

/-- A randomized PNCT `T` computes `MAX_n` with error at most `δ` in the random noise model
with noise parameter `ε`. -/
@[expose] def RandPNCTComputesMaxRandom {n : ℕ} (hn : 0 < n) (ε δ : ℝ)
    (T : RandomizedPDT (CompQuery n) (Fin n)) : Prop :=
  ∀ {U : Type} [LinearOrder U] (y : Fin n → U), Function.Injective y →
    T.errorProbRandom ε (compOracle y) (maxIdx hn y) ≤ δ

theorem DetPNCTComputesMaxClairvoyant.toStatic {n : ℕ} {hn : 0 < n} {ε δ : ℝ}
    {t : ParallelDecisionTree (CompQuery n) (Fin n)} (hε1 : ε ≤ 1)
    (h : DetPNCTComputesMaxClairvoyant hn ε δ t) :
    DetPNCTComputesMaxStatic hn ε δ t :=
  fun y hy μ hμ => h y hy μ (hμ.isClairvoyantDist hε1)

theorem DetPNCTComputesMaxStatic.toRandom {n : ℕ} {hn : 0 < n} {ε δ : ℝ}
    {t : ParallelDecisionTree (CompQuery n) (Fin n)} (hε0 : 0 ≤ ε)
    (h : DetPNCTComputesMaxStatic hn ε δ t) :
    DetPNCTComputesMaxRandom hn ε δ t := by
  intro U _ y hy
  rw [← t.evalDist_randomNoise ε (compOracle y)]
  exact h y hy (randomDist t.Site ε) (isStaticDist_randomDist hε0)

theorem RandPNCTComputesMaxClairvoyant.toStatic {n : ℕ} {hn : 0 < n} {ε δ : ℝ}
    {T : RandomizedPDT (CompQuery n) (Fin n)} (hε1 : ε ≤ 1)
    (h : RandPNCTComputesMaxClairvoyant hn ε δ T) :
    RandPNCTComputesMaxStatic hn ε δ T :=
  fun y hy adv hadv => h y hy adv fun t => (hadv t).isClairvoyantDist hε1

theorem RandPNCTComputesMaxStatic.toRandom {n : ℕ} {hn : 0 < n} {ε δ : ℝ}
    {T : RandomizedPDT (CompQuery n) (Fin n)} (hε0 : 0 ≤ ε)
    (h : RandPNCTComputesMaxStatic hn ε δ T) :
    RandPNCTComputesMaxRandom hn ε δ T := by
  intro U _ y hy
  have h1 := h y hy (fun t => randomDist t.Site ε) (fun _ => isStaticDist_randomDist hε0)
  have heq : T.bind (fun t => t.evalDist (compOracle y) (randomDist t.Site ε)) =
      T.evalRandom ε (compOracle y) := by
    simp only [RandomizedPDT.evalRandom]
    congr 1
    funext t
    exact t.evalDist_randomNoise ε (compOracle y)
  simpa [RandomizedPDT.errorProbRandom, heq] using h1

end Papers.toc_v006a006
