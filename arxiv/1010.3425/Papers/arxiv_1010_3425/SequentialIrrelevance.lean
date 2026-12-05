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

public import Papers.arxiv_1010_3425.ExtendedStability

/-!
# Sequential Irrelevance and Indispensability of Extended Positivity

Formalization of Section 6.2.2 of `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`), proving that
observational sequential irrelevance combined with extended stability and extended positivity
regains simple stability and all-regime sequential irrelevance, together with an explicit binary
counterexample showing that extended positivity is indispensable, under standard Lean axioms.

## Main declarations

- **Sequential irrelevance**:
  `HasAllRegimeSeqIrrelevance`, `HasObsSeqIrrelevance`,
  `jointRegimeCondIndep_of_hasExtObsStability`,
  `isSimpleStable_and_allRegimeSeqIrrelevance_of_hasExtObsStability`,
  `jointRegimeCondIndep_of_hasObsSeqIrrelevance`,
  `isSimpleStable_and_allRegimeSeqIrrelevance_of_hasObsSeqIrrelevance`.
- **Extended positivity indispensability witness**: `seqIrrCounterexampleDist`,
  `isProbDist_seqIrrCounterexampleDist`, `seqIrrCounterexample_positivity_indispensable`.

## Source correspondence

Source: `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`):
- `\label{cond:pa1a}`, `\label{eq:stab0}`: `HasAllRegimeSeqIrrelevance`,
  `HasObsSeqIrrelevance`, `jointRegimeCondIndep_of_hasExtObsStability`,
  `isSimpleStable_and_allRegimeSeqIrrelevance_of_hasObsSeqIrrelevance`,
  `seqIrrCounterexampleDist`, `seqIrrCounterexample_positivity_indispensable`.
-/

@[expose] public section

namespace Papers.arxiv_1010_3425

open Digraph Function ProbabilityTheory Relation
open scoped BigOperators

/-! ### 3. Sequential Irrelevance, Regaining Simple Stability, and Positivity Indispensability -/

section SequentialIrrelevance
universe u
variable {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u} {U : Fin (N + 1) → Type u}
  {S : Type*} [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] [∀ i, Fintype (U i)]

/-- Uniform sequential irrelevance across all regimes: at every observation stage
`i : Fin (N + 1)`, `L_{i+1}` is conditionally independent of `Ū_i` given `(L̄_i, Ā_i)` in every
regime `s : S`. -/
def HasAllRegimeSeqIrrelevance {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ}
    (hp : ∀ s, IsProbDist (p s)) : Prop :=
  ∀ i : Fin (N + 1), AllRegimesCondIndep hp {Sum.inl (Sum.inl i)}
    (confounderPrefix N i.1) (extObsHistAfterAct N i.1)

/-- Definitional unfolding of `HasAllRegimeSeqIrrelevance`. -/
lemma hasAllRegimeSeqIrrelevance_def {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ}
    (hp : ∀ s, IsProbDist (p s)) :
    HasAllRegimeSeqIrrelevance hp = ∀ i : Fin (N + 1), AllRegimesCondIndep hp
      {Sum.inl (Sum.inl i)} (confounderPrefix N i.1) (extObsHistAfterAct N i.1) := rfl

@[simp, grind =] lemma hasAllRegimeSeqIrrelevance_iff
    {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ} {hp : ∀ s, IsProbDist (p s)} :
    HasAllRegimeSeqIrrelevance hp ↔ ∀ i : Fin (N + 1), AllRegimesCondIndep hp
      {Sum.inl (Sum.inl i)} (confounderPrefix N i.1) (extObsHistAfterAct N i.1) := Iff.rfl

/-- Observational sequential irrelevance at a single reference regime `o : S`: at every stage
`i : Fin (N + 1)`, `L_{i+1}` is conditionally independent of `Ū_i` given `(L̄_i, Ā_i)` under
`p o`. -/
def HasObsSeqIrrelevance {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ}
    (hp : ∀ s, IsProbDist (p s)) (o : S) : Prop :=
  ∀ i : Fin (N + 1), WithinRegimeCondIndep hp o {Sum.inl (Sum.inl i)}
    (confounderPrefix N i.1) (extObsHistAfterAct N i.1)

/-- Definitional unfolding of `HasObsSeqIrrelevance`. -/
lemma hasObsSeqIrrelevance_def {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ}
    (hp : ∀ s, IsProbDist (p s)) (o : S) :
    HasObsSeqIrrelevance hp o = ∀ i : Fin (N + 1), WithinRegimeCondIndep hp o
      {Sum.inl (Sum.inl i)} (confounderPrefix N i.1) (extObsHistAfterAct N i.1) := rfl

@[simp, grind =] lemma hasObsSeqIrrelevance_iff
    {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ} {hp : ∀ s, IsProbDist (p s)} {o : S} :
    HasObsSeqIrrelevance hp o ↔ ∀ i : Fin (N + 1), WithinRegimeCondIndep hp o
      {Sum.inl (Sum.inl i)} (confounderPrefix N i.1) (extObsHistAfterAct N i.1) := Iff.rfl

/-- `HasAllRegimeSeqIrrelevance hp` holds iff `HasObsSeqIrrelevance hp s` holds for all `s : S`. -/
theorem hasAllRegimeSeqIrrelevance_iff_forall_hasObsSeqIrrelevance
    {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ} {hp : ∀ s, IsProbDist (p s)} :
    HasAllRegimeSeqIrrelevance hp ↔ ∀ s : S, HasObsSeqIrrelevance hp s := by
  simp only [hasAllRegimeSeqIrrelevance_iff, hasObsSeqIrrelevance_iff, allRegimesCondIndep_iff,
    withinRegimeCondIndep_iff]
  exact forall_comm

/-- Under observable-component extended stability `HasExtObsStability p`, observational sequential
irrelevance `HasObsSeqIrrelevance hp o`, and extended positivity `∀ s, HasExtendedPositivity p s o`,
joint variable-and-regime conditional independence
`L_{i+1} ⊥ (Ū_i, σ) | (L̄_i, Ā_i)` holds at every stage `i : Fin (N + 1)`. -/
theorem jointRegimeCondIndep_of_hasExtObsStability
    {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ} (hp : ∀ s, IsProbDist (p s)) {o : S}
    (hES0 : HasExtObsStability p) (hSIo : HasObsSeqIrrelevance hp o)
    (hpos : ∀ s, HasExtendedPositivity p s o) (i : Fin (N + 1)) :
    JointRegimeCondIndep p {Sum.inl (Sum.inl i)} (confounderPrefix N i.1)
      (extObsHistAfterAct N i.1) := by
  set A₀ : Set (ExtSeqVar N) := {Sum.inl (Sum.inl i)}
  set B₀ : Set (ExtSeqVar N) := confounderPrefix N i.1
  set C₀ : Set (ExtSeqVar N) := extObsHistAfterAct N i.1
  have hdisj : Disjoint A₀ B₀ := by simp [A₀, B₀]
  have hBC_eq : B₀ ∪ C₀ = extHistAfterAct N i.1 := by
    rw [extHistAfterAct_def, Set.union_comm]
  refine ⟨fun x ↦ cylinderMarginal (p o) (A₀ ∪ C₀) x / cylinderMarginal (p o) C₀ x,
    fun x₁ x₂ hxy ↦ by
      simp only [dependsOn_cylinderMarginal (p o) (A₀ ∪ C₀) hxy,
        dependsOn_cylinderMarginal (p o) C₀ (fun w hw ↦ hxy w (.inr hw))],
    fun s x hs_BC ↦ ?_⟩
  have ho_BC : 0 < cylinderMarginal (p o) (B₀ ∪ C₀) x :=
    (isDiscreteAbsCont_iff_cylinderMarginal (hp s) (hp o)).mp (hpos s) (B₀ ∪ C₀) x hs_BC
  have ho_C : 0 < cylinderMarginal (p o) C₀ x :=
    ho_BC.trans_le (cylinderMarginal_mono_subset (hp o).nonneg Set.subset_union_right x)
  have hcross := crossRegimeIndep_iff_eq_of_pos.mp (hES0 i) s o x
    (hBC_eq ▸ hs_BC) (hBC_eq ▸ ho_BC)
  rw [← hBC_eq, ← Set.union_assoc] at hcross
  have hmul := (configCondIndep_iff_cylinderMarginal_of_disjoint (hp o) hdisj).mp
    (withinRegimeCondIndep_iff.mp (hSIo i)) x
  exact hcross.trans ((div_eq_div_iff ho_BC.ne' ho_C.ne').mpr hmul)

/-- Under `HasExtObsStability p`, `HasObsSeqIrrelevance hp o`, and
`∀ s, HasExtendedPositivity p s o`, both `IsSimpleStable (extObsMarginalDist p)` and
`HasAllRegimeSeqIrrelevance hp` hold. -/
theorem isSimpleStable_and_allRegimeSeqIrrelevance_of_hasExtObsStability
    {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ} (hp : ∀ s, IsProbDist (p s)) {o : S}
    (hES0 : HasExtObsStability p) (hSIo : HasObsSeqIrrelevance hp o)
    (hpos : ∀ s, HasExtendedPositivity p s o) :
    IsSimpleStable (extObsMarginalDist p) ∧ HasAllRegimeSeqIrrelevance hp := by
  have hjoint := jointRegimeCondIndep_of_hasExtObsStability hp hES0 hSIo hpos
  refine ⟨(isSimpleStable_extObsMarginalDist_iff hp).mpr fun i ↦
    (hjoint i).crossRegimeIndep_of_disjoint hp (by simp), fun i ↦
    (hjoint i).allRegimesCondIndep_of_disjoint hp (by simp)⟩

/-- Under `IsExtendedStable p`, `HasObsSeqIrrelevance hp o`, and `∀ s, HasExtendedPositivity p s o`,
joint variable-and-regime conditional independence `L_{i+1} ⊥ (Ū_i, σ) | (L̄_i, Ā_i)` holds for
every `i : Fin (N + 1)`. -/
theorem jointRegimeCondIndep_of_hasObsSeqIrrelevance
    {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ} (hp : ∀ s, IsProbDist (p s)) {o : S}
    (hES : IsExtendedStable p) (hSIo : HasObsSeqIrrelevance hp o)
    (hpos : ∀ s, HasExtendedPositivity p s o) (i : Fin (N + 1)) :
    JointRegimeCondIndep p {Sum.inl (Sum.inl i)} (confounderPrefix N i.1)
      (extObsHistAfterAct N i.1) :=
  jointRegimeCondIndep_of_hasExtObsStability hp (hES.hasExtObsStability hp) hSIo hpos i

/-- **Sequential irrelevance and extended positivity regain simple stability**: under
`IsExtendedStable p`, observational sequential irrelevance `HasObsSeqIrrelevance hp o`, and
extended positivity `∀ s, HasExtendedPositivity p s o`, both `IsSimpleStable (extObsMarginalDist p)`
and uniform sequential irrelevance `HasAllRegimeSeqIrrelevance hp` hold. -/
theorem isSimpleStable_and_allRegimeSeqIrrelevance_of_hasObsSeqIrrelevance
    {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ} (hp : ∀ s, IsProbDist (p s)) {o : S}
    (hES : IsExtendedStable p) (hSIo : HasObsSeqIrrelevance hp o)
    (hpos : ∀ s, HasExtendedPositivity p s o) :
    IsSimpleStable (extObsMarginalDist p) ∧ HasAllRegimeSeqIrrelevance hp :=
  isSimpleStable_and_allRegimeSeqIrrelevance_of_hasExtObsStability hp
    (hES.hasExtObsStability hp) hSIo hpos

end SequentialIrrelevance

section SeqIrrPositivityCounterexample

/-- Explicit one-stage (`N = 1`) binary regime family (`false` = observational `o`, `true` =
interventional `e`) witnessing indispensability of extended positivity for sequential irrelevance:
`U₁ ~ Unif{false, true}` in both regimes, `L₁ = false`, `U₂ = false`, `A₁ = U₁` under `false` and
`A₁ = false` under `true`, and `Y = bne U₁ A₁`. -/
noncomputable def seqIrrCounterexampleDist (s : Bool)
    (x : ∀ w : ExtSeqVar 1, extSeqSpace (fun _ ↦ Bool) (fun _ ↦ Bool) (fun _ ↦ Bool) w) : ℝ :=
  let u₁ : Bool := x (Sum.inr 0)
  let u₂ : Bool := x (Sum.inr 1)
  let l₁ : Bool := x (Sum.inl (Sum.inl 0))
  let y : Bool := x (Sum.inl (Sum.inl 1))
  let a₁ : Bool := x (Sum.inl (Sum.inr 0))
  if l₁ = false ∧ u₂ = false ∧ (a₁ = if s then false else u₁) ∧ y = bne u₁ a₁ then 1 / 2 else 0

/-- Definitional unfolding of `seqIrrCounterexampleDist`. -/
lemma seqIrrCounterexampleDist_def (s : Bool)
    (x : ∀ w : ExtSeqVar 1, extSeqSpace (fun _ ↦ Bool) (fun _ ↦ Bool) (fun _ ↦ Bool) w) :
    seqIrrCounterexampleDist s x =
      if (show Bool from x (Sum.inl (Sum.inl 0))) = false ∧
          (show Bool from x (Sum.inr 1)) = false ∧
          ((show Bool from x (Sum.inl (Sum.inr 0))) =
            if s then false else (show Bool from x (Sum.inr 0))) ∧
          (show Bool from x (Sum.inl (Sum.inl 1))) =
            bne (show Bool from x (Sum.inr 0)) (show Bool from x (Sum.inl (Sum.inr 0)))
      then 1 / 2 else 0 := rfl

private def seqIrrSupportPoint (s u₁ : Bool) :
    ∀ w : ExtSeqVar 1, extSeqSpace (fun _ ↦ Bool) (fun _ ↦ Bool) (fun _ ↦ Bool) w
  | Sum.inl (Sum.inl 0) => false
  | Sum.inl (Sum.inl 1) => bne u₁ (if s then false else u₁)
  | Sum.inl (Sum.inr 0) => if s then false else u₁
  | Sum.inr 0 => u₁
  | Sum.inr 1 => false

private lemma seqIrrSupportPoint_inj (s : Bool) : Injective (seqIrrSupportPoint s) :=
  fun _ _ h ↦ congrFun h (Sum.inr 0)

private lemma seqIrrCounterexampleDist_eq_ite_support (s : Bool)
    (x : ∀ w : ExtSeqVar 1, extSeqSpace (fun _ ↦ Bool) (fun _ ↦ Bool) (fun _ ↦ Bool) w) :
    seqIrrCounterexampleDist s x =
      if x = seqIrrSupportPoint s false ∨ x = seqIrrSupportPoint s true then 1 / 2 else 0 := by
  classical
  rw [seqIrrCounterexampleDist_def]
  have hiff : ((show Bool from x (Sum.inl (Sum.inl 0))) = false ∧
      (show Bool from x (Sum.inr 1)) = false ∧
      ((show Bool from x (Sum.inl (Sum.inr 0))) =
        if s then false else (show Bool from x (Sum.inr 0))) ∧
      (show Bool from x (Sum.inl (Sum.inl 1))) =
        bne (show Bool from x (Sum.inr 0)) (show Bool from x (Sum.inl (Sum.inr 0)))) ↔
      (x = seqIrrSupportPoint s false ∨ x = seqIrrSupportPoint s true) := by
    constructor
    · rintro ⟨hl, hu2, ha, hy⟩
      cases hu1 : (show Bool from x (Sum.inr 0))
      · left; funext w
        rcases w with (i | j) | k
        · fin_cases i <;> dsimp only [seqIrrSupportPoint]
          · exact hl
          · change (show Bool from x (Sum.inl (Sum.inl 1))) =
              bne false (if s then false else false)
            rw [hy, ha, hu1]
        · fin_cases j; dsimp only [seqIrrSupportPoint]
          change (show Bool from x (Sum.inl (Sum.inr 0))) = if s then false else false
          rw [ha, hu1]
        · fin_cases k <;> dsimp only [seqIrrSupportPoint]
          · exact hu1
          · exact hu2
      · right; funext w
        rcases w with (i | j) | k
        · fin_cases i <;> dsimp only [seqIrrSupportPoint]
          · exact hl
          · change (show Bool from x (Sum.inl (Sum.inl 1))) =
              bne true (if s then false else true)
            rw [hy, ha, hu1]
        · fin_cases j; dsimp only [seqIrrSupportPoint]
          change (show Bool from x (Sum.inl (Sum.inr 0))) = if s then false else true
          rw [ha, hu1]
        · fin_cases k <;> dsimp only [seqIrrSupportPoint]
          · exact hu1
          · exact hu2
    · rintro (rfl | rfl) <;> exact ⟨rfl, rfl, rfl, rfl⟩
  exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma sum_seqIrrCounterexampleDist_filter (s : Bool)
    (P : (∀ w : ExtSeqVar 1, extSeqSpace (fun _ ↦ Bool) (fun _ ↦ Bool) (fun _ ↦ Bool) w) → Prop)
    [DecidablePred P] :
    (∑ y, if P y then seqIrrCounterexampleDist s y else 0) =
      (if P (seqIrrSupportPoint s false) then (1 / 2 : ℝ) else 0) +
        (if P (seqIrrSupportPoint s true) then (1 / 2 : ℝ) else 0) := by
  classical
  have hne : seqIrrSupportPoint s false ≠ seqIrrSupportPoint s true :=
    fun h ↦ Bool.false_ne_true (seqIrrSupportPoint_inj s h)
  have hpair : (∑ y, if P y then seqIrrCounterexampleDist s y else 0) =
      ∑ y ∈ ({seqIrrSupportPoint s false, seqIrrSupportPoint s true} : Finset _),
        if P y then seqIrrCounterexampleDist s y else 0 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_).symm
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    rw [seqIrrCounterexampleDist_eq_ite_support, ite_eq_right (not_or.mpr hy), ite_self]
  have hval_f : seqIrrCounterexampleDist s (seqIrrSupportPoint s false) = 1 / 2 := by
    rw [seqIrrCounterexampleDist_eq_ite_support, ite_eq_left (Or.inl rfl)]
  have hval_t : seqIrrCounterexampleDist s (seqIrrSupportPoint s true) = 1 / 2 := by
    rw [seqIrrCounterexampleDist_eq_ite_support, ite_eq_left (Or.inr rfl)]
  rw [hpair, Finset.sum_pair hne, hval_f, hval_t]

/-- `seqIrrCounterexampleDist s` is a valid probability distribution for each `s : Bool`. -/
theorem isProbDist_seqIrrCounterexampleDist (s : Bool) :
    IsProbDist (seqIrrCounterexampleDist s) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ by rw [seqIrrCounterexampleDist_def]; split_ifs <;> norm_num, ?_⟩
  have hsum := sum_seqIrrCounterexampleDist_filter s (fun _ ↦ True)
  simpa using hsum.trans (by norm_num)

private lemma cylinderMarginal_seqIrrCounterexampleDist (s : Bool) (T : Set (ExtSeqVar 1))
    [DecidablePred (· ∈ T)]
    (x : ∀ w : ExtSeqVar 1, extSeqSpace (fun _ ↦ Bool) (fun _ ↦ Bool) (fun _ ↦ Bool) w) :
    cylinderMarginal (seqIrrCounterexampleDist s) T x =
      (if ∀ w ∈ T, seqIrrSupportPoint s false w = x w then (1 / 2 : ℝ) else 0) +
        (if ∀ w ∈ T, seqIrrSupportPoint s true w = x w then (1 / 2 : ℝ) else 0) := by
  classical
  rw [cylinderMarginal_eq_sum]
  exact sum_seqIrrCounterexampleDist_filter s (fun y ↦ ∀ w ∈ T, y w = x w)

private lemma isExtendedStable_seqIrrCounterexampleDist :
    IsExtendedStable seqIrrCounterexampleDist := by
  classical
  have hp := isProbDist_seqIrrCounterexampleDist
  intro i; fin_cases i <;> dsimp only
  · rw [crossRegimeIndep_iff_mul_eq hp]
    intro s₀ s₁ x
    simp only [Fin.zero_eta, extHistAfterAct_zero, Set.union_empty, cylinderMarginal_empty,
      (hp s₀).sum_eq_one, (hp s₁).sum_eq_one, mul_one]
    rw [cylinderMarginal_seqIrrCounterexampleDist, cylinderMarginal_seqIrrCounterexampleDist]
    have hcond : ∀ s u : Bool,
        (∀ w ∈ ({Sum.inl (Sum.inl 0), Sum.inr 0} : Set (ExtSeqVar 1)),
          seqIrrSupportPoint s u w = x w) ↔
        (false = (show Bool from x (Sum.inl (Sum.inl 0))) ∧
          u = (show Bool from x (Sum.inr 0))) := fun s u ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
      rfl
    simp only [hcond]
  · let q : (∀ w : ExtSeqVar 1,
        extSeqSpace (fun _ ↦ Bool) (fun _ ↦ Bool) (fun _ ↦ Bool) w) → ℝ :=
      fun x ↦ if (show Bool from x (Sum.inl (Sum.inl 1))) =
          bne (show Bool from x (Sum.inr 0)) (show Bool from x (Sum.inl (Sum.inr 0))) ∧
        (show Bool from x (Sum.inr 1)) = false then 1 else 0
    refine ⟨q, fun x₁ x₂ hxy ↦ ?_, fun s x hpos ↦ ?_⟩
    · have h1 : x₁ (Sum.inl (Sum.inl 1)) = x₂ (Sum.inl (Sum.inl 1)) := hxy _ (.inl (.inl rfl))
      have h2 : x₁ (Sum.inr 1) = x₂ (Sum.inr 1) := hxy _ (.inl (.inr rfl))
      have h3 : x₁ (Sum.inr 0) = x₂ (Sum.inr 0) :=
        hxy _ (.inr (inr_mem_extHistAfterAct_iff.mpr (by decide)))
      have h4 : x₁ (Sum.inl (Sum.inr 0)) = x₂ (Sum.inl (Sum.inr 0)) :=
        hxy _ (.inr (inl_mem_extHistAfterAct_iff.mpr (inr_mem_histAfterAct_iff.mpr (by decide))))
      dsimp only [q]; rw [h1, h2, h3, h4]
    · rw [div_eq_iff hpos.ne']
      dsimp only [q]
      by_cases hmatch : (show Bool from x (Sum.inl (Sum.inl 1))) =
          bne (show Bool from x (Sum.inr 0)) (show Bool from x (Sum.inl (Sum.inr 0))) ∧
          (show Bool from x (Sum.inr 1)) = false
      · rw [ite_eq_left hmatch, one_mul, cylinderMarginal_eq_sum, cylinderMarginal_eq_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hy0 : seqIrrCounterexampleDist s y = 0
        · simp [hy0]
        · have hy_rel : (show Bool from y (Sum.inl (Sum.inl 1))) =
              bne (show Bool from y (Sum.inr 0)) (show Bool from y (Sum.inl (Sum.inr 0))) ∧
              (show Bool from y (Sum.inr 1)) = false := by
            by_cases hmem : y = seqIrrSupportPoint s false ∨ y = seqIrrSupportPoint s true
            · rcases hmem with rfl | rfl <;> exact ⟨rfl, rfl⟩
            · rw [seqIrrCounterexampleDist_eq_ite_support, ite_eq_right hmem] at hy0
              exact (hy0 rfl).elim
          refine ite_congr (propext ⟨fun h w hw ↦ h w (.inr hw), fun h w hw ↦ ?_⟩)
            (fun _ ↦ rfl) (fun _ ↦ rfl)
          rcases hw with (rfl | rfl) | hwH
          · have hu0 : (show Bool from y (Sum.inr 0)) = x (Sum.inr 0) :=
              h _ (inr_mem_extHistAfterAct_iff.mpr (by decide))
            have ha0 : (show Bool from y (Sum.inl (Sum.inr 0))) = x (Sum.inl (Sum.inr 0)) :=
              h _ (inl_mem_extHistAfterAct_iff.mpr (inr_mem_histAfterAct_iff.mpr (by decide)))
            have hx1 : (show Bool from y (Sum.inl (Sum.inl 1))) =
                (show Bool from x (Sum.inl (Sum.inl 1))) := by
              rw [hy_rel.1, hu0, ha0]
              exact hmatch.1.symm
            exact hx1
          · exact hy_rel.2.trans hmatch.2.symm
          · exact h w hwH
      · rw [ite_eq_right hmatch, zero_mul, cylinderMarginal_eq_sum]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        split_ifs with hy
        · by_contra hy0
          have hy_mem : y = seqIrrSupportPoint s false ∨ y = seqIrrSupportPoint s true := by
            by_contra hnot
            rw [seqIrrCounterexampleDist_eq_ite_support, ite_eq_right hnot] at hy0
            exact hy0 rfl
          have hy_rel : (show Bool from y (Sum.inl (Sum.inl 1))) =
              bne (show Bool from y (Sum.inr 0)) (show Bool from y (Sum.inl (Sum.inr 0))) ∧
              (show Bool from y (Sum.inr 1)) = false := by
            rcases hy_mem with rfl | rfl <;> exact ⟨rfl, rfl⟩
          have hy1 : (show Bool from y (Sum.inl (Sum.inl 1))) = x (Sum.inl (Sum.inl 1)) :=
            hy (Sum.inl (Sum.inl 1)) (.inl (.inl rfl))
          have hy2 : (show Bool from y (Sum.inr 1)) = x (Sum.inr 1) :=
            hy (Sum.inr 1) (.inl (.inr rfl))
          have hu0 : (show Bool from y (Sum.inr 0)) = x (Sum.inr 0) :=
            hy (Sum.inr 0) (.inr (inr_mem_extHistAfterAct_iff.mpr (by decide)))
          have ha0 : (show Bool from y (Sum.inl (Sum.inr 0))) = x (Sum.inl (Sum.inr 0)) :=
            hy (Sum.inl (Sum.inr 0))
              (.inr (inl_mem_extHistAfterAct_iff.mpr (inr_mem_histAfterAct_iff.mpr (by decide))))
          exact hmatch ⟨by rw [← hy1, hy_rel.1, hu0, ha0], hy2.symm.trans hy_rel.2⟩
        · rfl

private lemma isDeterministicRegime_seqIrrCounterexampleDist :
    IsDeterministicRegime (extObsMarginalDist seqIrrCounterexampleDist true)
      (DynamicStrategy.static (fun _ : Fin 1 ↦ false)) := by
  classical
  rw [isDeterministicRegime_iff]
  intro j z hz_pos
  fin_cases j; dsimp only
  rw [actStepCondProb_apply, DynamicStrategy.actionKernel_apply]
  change cylinderMarginal (extObsMarginalDist seqIrrCounterexampleDist true)
      (histAfterAct 1 1) z /
    cylinderMarginal (extObsMarginalDist seqIrrCounterexampleDist true) (histBeforeAct 1 0) z =
    if false = (show Bool from z (Sum.inr 0)) then 1 else 0
  let xz : ∀ w : ExtSeqVar 1, extSeqSpace (fun _ ↦ Bool) (fun _ ↦ Bool) (fun _ ↦ Bool) w :=
    (extSeqPiEquiv _ _ _).symm (z, fun _ ↦ false)
  have hproj : extObsProj xz = z := rfl
  have hnum_eq : cylinderMarginal (extObsMarginalDist seqIrrCounterexampleDist true)
      (histAfterAct 1 1) z =
      cylinderMarginal (seqIrrCounterexampleDist true) (Sum.inl '' histAfterAct 1 1) xz := by
    simpa only [← hproj] using
      cylinderMarginal_extObsMarginalDist seqIrrCounterexampleDist true (histAfterAct 1 1) xz
  have hden_eq : cylinderMarginal (extObsMarginalDist seqIrrCounterexampleDist true)
      (histBeforeAct 1 0) z =
      cylinderMarginal (seqIrrCounterexampleDist true) (Sum.inl '' histBeforeAct 1 0) xz := by
    simpa only [← hproj] using
      cylinderMarginal_extObsMarginalDist seqIrrCounterexampleDist true (histBeforeAct 1 0) xz
  rw [hden_eq] at hz_pos
  rw [hnum_eq, hden_eq]
  change cylinderMarginal (seqIrrCounterexampleDist true) (Sum.inl '' histAfterAct 1 1) xz /
      cylinderMarginal (seqIrrCounterexampleDist true) (Sum.inl '' histBeforeAct 1 0) xz =
    if false = (show Bool from z (Sum.inr 0)) then 1 else 0
  by_cases ha : false = (show Bool from z (Sum.inr 0))
  · rw [ite_eq_left ha, div_eq_one_iff_eq hz_pos.ne']
    rw [cylinderMarginal_seqIrrCounterexampleDist, cylinderMarginal_seqIrrCounterexampleDist]
    congr 1 <;> refine ite_congr (propext ⟨fun h w hw ↦
      h w (Set.image_mono (histBeforeAct_subset_histAfterAct_succ 1 0) hw), fun h w hw ↦ ?_⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
    · rcases hw with ⟨v, hv, rfl⟩
      rcases v with i | j'
      · exact h _ ⟨Sum.inl i, inl_mem_histBeforeAct_iff.mpr
          (Nat.le_of_lt_succ (inl_mem_histAfterAct_iff.mp hv)), rfl⟩
      · fin_cases j'; exact ha
    · rcases hw with ⟨v, hv, rfl⟩
      rcases v with i | j'
      · exact h _ ⟨Sum.inl i, inl_mem_histBeforeAct_iff.mpr
          (Nat.le_of_lt_succ (inl_mem_histAfterAct_iff.mp hv)), rfl⟩
      · fin_cases j'; exact ha
  · rw [ite_eq_right ha, div_eq_zero_iff]; left
    rw [cylinderMarginal_seqIrrCounterexampleDist]
    have hf : ¬ ∀ w ∈ Sum.inl '' histAfterAct 1 1, seqIrrSupportPoint true false w = xz w :=
      fun h ↦ ha (h (Sum.inl (Sum.inr 0)) ⟨Sum.inr 0, by simp, rfl⟩)
    have ht : ¬ ∀ w ∈ Sum.inl '' histAfterAct 1 1, seqIrrSupportPoint true true w = xz w :=
      fun h ↦ ha (h (Sum.inl (Sum.inr 0)) ⟨Sum.inr 0, by simp, rfl⟩)
    rw [ite_eq_right hf, ite_eq_right ht, add_zero]

private lemma hasObsSeqIrrelevance_seqIrrCounterexampleDist :
    HasObsSeqIrrelevance isProbDist_seqIrrCounterexampleDist false := by
  classical
  have hp := isProbDist_seqIrrCounterexampleDist
  intro i; fin_cases i <;> dsimp only
  · rw [withinRegimeCondIndep_iff]; simp only [Fin.zero_eta, confounderPrefix_zero]
    exact (isSemiGraphoid_configCondIndep (hp false)).trivial_right _ _
  · have hdisj : Disjoint ({Sum.inl (Sum.inl (1 : Fin 2))} : Set (ExtSeqVar 1))
        (confounderPrefix 1 1) := by simp
    rw [withinRegimeCondIndep_iff]
    change configCondIndep (hp false) {Sum.inl (Sum.inl (1 : Fin 2))}
      (confounderPrefix 1 1) (extObsHistAfterAct 1 1)
    rw [configCondIndep_iff_cylinderMarginal_of_disjoint (hp false) hdisj]
    intro x
    by_cases hy : (show Bool from x (Sum.inl (Sum.inl 1))) = false
    · have hdrop : ∀ D : Set (ExtSeqVar 1),
          cylinderMarginal (seqIrrCounterexampleDist false)
            ({Sum.inl (Sum.inl 1)} ∪ D) x =
            cylinderMarginal (seqIrrCounterexampleDist false) D x := fun D ↦ by
        rw [cylinderMarginal_seqIrrCounterexampleDist,
          cylinderMarginal_seqIrrCounterexampleDist]
        congr 1 <;> refine ite_congr (propext ⟨fun h w hw ↦ h w (.inr hw), fun h w hw ↦ ?_⟩)
          (fun _ ↦ rfl) (fun _ ↦ rfl)
        · rcases hw with rfl | hwD; exacts [hy.symm, h w hwD]
        · rcases hw with rfl | hwD; exacts [hy.symm, h w hwD]
      rw [Set.union_assoc, hdrop, hdrop, mul_comm]
    · have hzero : ∀ D : Set (ExtSeqVar 1),
          cylinderMarginal (seqIrrCounterexampleDist false)
            ({Sum.inl (Sum.inl 1)} ∪ D) x = 0 := fun D ↦ by
        rw [cylinderMarginal_seqIrrCounterexampleDist]
        have hf : ¬ ∀ w ∈ ({Sum.inl (Sum.inl 1)} : Set (ExtSeqVar 1)) ∪ D,
            seqIrrSupportPoint false false w = x w := fun h ↦ hy (h _ (.inl rfl)).symm
        have ht : ¬ ∀ w ∈ ({Sum.inl (Sum.inl 1)} : Set (ExtSeqVar 1)) ∪ D,
            seqIrrSupportPoint false true w = x w := fun h ↦ hy (h _ (.inl rfl)).symm
        rw [ite_eq_right hf, ite_eq_right ht, add_zero]
      rw [Set.union_assoc, hzero, hzero, zero_mul, zero_mul]

/-- **Indispensability of extended positivity in sequential irrelevance**:
`seqIrrCounterexampleDist` satisfies `IsExtendedStable`, `IsDeterministicRegime` (and hence
`IsExtControlStrategy`) at `e = true`, and observational sequential irrelevance
`HasObsSeqIrrelevance` at `o = false`, while `HasExtendedPositivity ... true false` fails, and
both `IsSimpleStable (extObsMarginalDist seqIrrCounterexampleDist)` and
`HasAllRegimeSeqIrrelevance` fail. -/
theorem seqIrrCounterexample_positivity_indispensable :
    let hp := isProbDist_seqIrrCounterexampleDist
    IsExtendedStable seqIrrCounterexampleDist ∧
      IsDeterministicRegime (extObsMarginalDist seqIrrCounterexampleDist true)
        (DynamicStrategy.static (fun _ : Fin 1 ↦ false)) ∧
      IsExtControlStrategy hp true ∧
      HasObsSeqIrrelevance hp false ∧
      ¬ HasExtendedPositivity seqIrrCounterexampleDist true false ∧
      ¬ IsSimpleStable (extObsMarginalDist seqIrrCounterexampleDist) ∧
      ¬ HasAllRegimeSeqIrrelevance hp := by
  classical
  intro hp
  have hES := isExtendedStable_seqIrrCounterexampleDist
  have hdet := isDeterministicRegime_seqIrrCounterexampleDist
  have hctrl : IsExtControlStrategy hp true := isExtControlStrategy_of_isDeterministicRegime hp hdet
  have hSIo := hasObsSeqIrrelevance_seqIrrCounterexampleDist
  have hnot_pos : ¬ HasExtendedPositivity seqIrrCounterexampleDist true false := by
    rw [hasExtendedPositivity_iff, isDiscreteAbsCont_iff_pointwise (hp true) (hp false)]
    intro hpt
    have he_pos : 0 < seqIrrCounterexampleDist true (seqIrrSupportPoint true true) := by
      rw [seqIrrCounterexampleDist_eq_ite_support, ite_eq_left (Or.inr rfl)]; norm_num
    have ho_pos := hpt (seqIrrSupportPoint true true) he_pos
    have ho_zero : seqIrrCounterexampleDist false (seqIrrSupportPoint true true) = 0 := by
      rw [seqIrrCounterexampleDist_eq_ite_support, ite_eq_right]
      rintro (h | h)
      · exact Bool.false_ne_true (congrFun h (Sum.inr 0)).symm
      · exact Bool.false_ne_true (congrFun h (Sum.inl (Sum.inr 0)))
    linarith
  let x_bad : ∀ w : ExtSeqVar 1, extSeqSpace (fun _ ↦ Bool) (fun _ ↦ Bool) (fun _ ↦ Bool) w :=
    seqIrrSupportPoint true true
  have hC_o : cylinderMarginal (seqIrrCounterexampleDist false) (extObsHistAfterAct 1 1) x_bad =
      1 / 2 := by
    rw [cylinderMarginal_seqIrrCounterexampleDist]
    have hf : ∀ w ∈ extObsHistAfterAct 1 1, seqIrrSupportPoint false false w = x_bad w := by
      rintro w ⟨v, hv, rfl⟩; rcases v with i | j
      · fin_cases i <;> dsimp only
        · rfl
        · simp at hv
      · fin_cases j; rfl
    have ht : ¬ ∀ w ∈ extObsHistAfterAct 1 1, seqIrrSupportPoint false true w = x_bad w :=
      fun h ↦ Bool.false_ne_true (h (Sum.inl (Sum.inr 0)) ⟨Sum.inr 0, by simp, rfl⟩).symm
    rw [ite_eq_left hf, ite_eq_right ht, add_zero]
  have hAC_o : cylinderMarginal (seqIrrCounterexampleDist false)
      ({Sum.inl (Sum.inl 1)} ∪ extObsHistAfterAct 1 1) x_bad = 0 := by
    rw [cylinderMarginal_seqIrrCounterexampleDist]
    have hf : ¬ ∀ w ∈ ({Sum.inl (Sum.inl 1)} : Set (ExtSeqVar 1)) ∪ extObsHistAfterAct 1 1,
        seqIrrSupportPoint false false w = x_bad w :=
      fun h ↦ Bool.false_ne_true (h (Sum.inl (Sum.inl 1)) (.inl rfl))
    have ht : ¬ ∀ w ∈ ({Sum.inl (Sum.inl 1)} : Set (ExtSeqVar 1)) ∪ extObsHistAfterAct 1 1,
        seqIrrSupportPoint false true w = x_bad w :=
      fun h ↦ Bool.false_ne_true (h (Sum.inl (Sum.inl 1)) (.inl rfl))
    rw [ite_eq_right hf, ite_eq_right ht, add_zero]
  have hC_e : cylinderMarginal (seqIrrCounterexampleDist true) (extObsHistAfterAct 1 1) x_bad =
      1 := by
    rw [cylinderMarginal_seqIrrCounterexampleDist]
    have hf : ∀ w ∈ extObsHistAfterAct 1 1, seqIrrSupportPoint true false w = x_bad w := by
      rintro w ⟨v, hv, rfl⟩; rcases v with i | j
      · fin_cases i <;> dsimp only; exacts [rfl, by simp at hv]
      · fin_cases j; rfl
    have ht : ∀ w ∈ extObsHistAfterAct 1 1, seqIrrSupportPoint true true w = x_bad w :=
      fun _ _ ↦ rfl
    rw [ite_eq_left hf, ite_eq_left ht]; norm_num
  have hAC_e : cylinderMarginal (seqIrrCounterexampleDist true)
      ({Sum.inl (Sum.inl 1)} ∪ extObsHistAfterAct 1 1) x_bad = 1 / 2 := by
    rw [cylinderMarginal_seqIrrCounterexampleDist]
    have hf : ¬ ∀ w ∈ ({Sum.inl (Sum.inl 1)} : Set (ExtSeqVar 1)) ∪ extObsHistAfterAct 1 1,
        seqIrrSupportPoint true false w = x_bad w :=
      fun h ↦ Bool.false_ne_true (h (Sum.inl (Sum.inl 1)) (.inl rfl))
    have ht : ∀ w ∈ ({Sum.inl (Sum.inl 1)} : Set (ExtSeqVar 1)) ∪ extObsHistAfterAct 1 1,
        seqIrrSupportPoint true true w = x_bad w := fun _ _ ↦ rfl
    rw [ite_eq_right hf, ite_eq_left ht, zero_add]
  have hnot_stab : ¬ IsSimpleStable (extObsMarginalDist seqIrrCounterexampleDist) := by
    rw [isSimpleStable_extObsMarginalDist_iff hp]; intro hstab
    have hmul := (crossRegimeIndep_iff_mul_eq hp).mp (hstab 1) false true x_bad
    change cylinderMarginal (seqIrrCounterexampleDist false)
        ({Sum.inl (Sum.inl 1)} ∪ extObsHistAfterAct 1 1) x_bad *
      cylinderMarginal (seqIrrCounterexampleDist true) (extObsHistAfterAct 1 1) x_bad =
      cylinderMarginal (seqIrrCounterexampleDist true)
        ({Sum.inl (Sum.inl 1)} ∪ extObsHistAfterAct 1 1) x_bad *
      cylinderMarginal (seqIrrCounterexampleDist false) (extObsHistAfterAct 1 1) x_bad at hmul
    rw [hAC_o, hC_e, hAC_e, hC_o] at hmul; norm_num at hmul
  have hnot_allSI : ¬ HasAllRegimeSeqIrrelevance hp := by
    intro hall
    have hdisj : Disjoint ({Sum.inl (Sum.inl (1 : Fin 2))} : Set (ExtSeqVar 1))
        (confounderPrefix 1 1) := by simp
    have h1 := allRegimesCondIndep_iff.mp (hall 1) true
    change configCondIndep (hp true) {Sum.inl (Sum.inl (1 : Fin 2))}
      (confounderPrefix 1 1) (extObsHistAfterAct 1 1) at h1
    have hmul := (configCondIndep_iff_cylinderMarginal_of_disjoint (hp true) hdisj).mp h1 x_bad
    have hBC_e : cylinderMarginal (seqIrrCounterexampleDist true)
        (confounderPrefix 1 1 ∪ extObsHistAfterAct 1 1) x_bad = 1 / 2 := by
      rw [cylinderMarginal_seqIrrCounterexampleDist]
      have hf : ¬ ∀ w ∈ confounderPrefix 1 1 ∪ extObsHistAfterAct 1 1,
          seqIrrSupportPoint true false w = x_bad w :=
        fun h ↦ Bool.false_ne_true (h (Sum.inr 0) (.inl (inr_mem_confounderPrefix_iff.mpr
          (by decide))))
      have ht : ∀ w ∈ confounderPrefix 1 1 ∪ extObsHistAfterAct 1 1,
          seqIrrSupportPoint true true w = x_bad w := fun _ _ ↦ rfl
      rw [ite_eq_right hf, ite_eq_left ht, zero_add]
    have hABC_e : cylinderMarginal (seqIrrCounterexampleDist true)
        ({Sum.inl (Sum.inl 1)} ∪ confounderPrefix 1 1 ∪ extObsHistAfterAct 1 1) x_bad = 1 / 2 := by
      rw [cylinderMarginal_seqIrrCounterexampleDist]
      have hf : ¬ ∀ w ∈ ({Sum.inl (Sum.inl 1)} : Set (ExtSeqVar 1)) ∪ confounderPrefix 1 1 ∪
          extObsHistAfterAct 1 1, seqIrrSupportPoint true false w = x_bad w :=
        fun h ↦ Bool.false_ne_true (h (Sum.inl (Sum.inl 1)) (.inl (.inl rfl)))
      have ht : ∀ w ∈ ({Sum.inl (Sum.inl 1)} : Set (ExtSeqVar 1)) ∪ confounderPrefix 1 1 ∪
          extObsHistAfterAct 1 1, seqIrrSupportPoint true true w = x_bad w := fun _ _ ↦ rfl
      rw [ite_eq_right hf, ite_eq_left ht, zero_add]
    rw [hABC_e, hC_e, hAC_e, hBC_e] at hmul; norm_num at hmul
  exact ⟨hES, hdet, hctrl, hSIo, hnot_pos, hnot_stab, hnot_allSI⟩

end SeqIrrPositivityCounterexample

end Papers.arxiv_1010_3425
