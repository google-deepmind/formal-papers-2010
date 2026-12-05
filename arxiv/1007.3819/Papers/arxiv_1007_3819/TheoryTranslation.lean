module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hou Ping, Broes De Cat, Marc Denecker,
   "FO(FD): Extending classical logic with rule-based fixpoint definitions", arXiv:1007.3819,
   https://arxiv.org/abs/1007.3819, DOI: https://doi.org/10.1017/S1471068410000293. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1007_3819.FOIDComparison
import Mathlib.Data.List.Dedup

/-!
# Theorem 3.5 Repairs, FO(ID)-to-FO(FD) Theory Translation, and Definability

This module builds on `FOIDComparison.lean` to establish:
1. Sharp repairs of Theorem 3.5 (`main.tex:285-287`):
   - `GID.theorem_3_5_repaired_bijection`: exact bijection between `Σ`-models of any GID `D` and
     `Σ'`-models of `D.toFOFDTheory` (`Δ_D` plus `∀ x̄, P^¬(x̄) ↔ ¬ P(x̄)`).
   - `GID.theorem_3_5_total_gid_bijection`: exact bijection with `Δ_D` alone for total GIDs.
2. Language-homomorphism transport (`FixpointDef.onLHom`) preserving models along injective
   vocabulary embeddings.
3. Rule-head normalization (`GID.normalizeHeads`, Section 2.1, `main.tex:140`) combining multiple
   rules with the same head predicate into a single disjunctive rule.
4. Equivalence-preserving translation of arbitrary FO(ID) theories into FO(FD) theories
   (`foidTheory_to_fofdTheory_equiv`, Section 3).
5. Definability predicates `GIDDefinable` and `FDDefinable` for relations on a structure, and the
   inclusion `gidDefinable_imp_fdDefinable` (first half of Corollary 3.6).
-/

public section

namespace Papers.arxiv_1007_3819

open FirstOrder Language

universe u v w

/-! ### Sharp Repairs of Theorem 3.5 (`main.tex:285-287`) -/

namespace GID

private theorem sigma_inl_ne_inr' {L : Language.{u, v}} {S : Set (RelSym L)}
    {n₁ n₂ : ℕ} {R₁ : L.Relations n₁} {R₂ : L.Relations n₂} {h₂ : (⟨n₂, R₂⟩ : RelSym L) ∈ S} :
    (⟨n₁, (Sum.inl R₁ : (extendNeg L S).Relations n₁)⟩ : RelSym (extendNeg L S)) ≠
      ⟨n₂, (Sum.inr ⟨R₂, h₂⟩ : (extendNeg L S).Relations n₂)⟩ := by
  intro he; cases he

private theorem sigma_inl_inj' {L : Language.{u, v}} {S : Set (RelSym L)}
    {n₁ n₂ : ℕ} {R₁ : L.Relations n₁} {R₂ : L.Relations n₂}
    (he : (⟨n₁, (Sum.inl R₁ : (extendNeg L S).Relations n₁)⟩ : RelSym (extendNeg L S)) =
      ⟨n₂, (Sum.inl R₂ : (extendNeg L S).Relations n₂)⟩) :
    (⟨n₁, R₁⟩ : RelSym L) = ⟨n₂, R₂⟩ := by
  cases he; rfl

/-- First-order sentence `∀ x̄, P^¬(x̄) ↔ ¬ P(x̄)` enforcing that `P^¬` is the complement of `P`
in `extendNeg L S`. -/
def complementSentence {L : Language.{u, v}} {S : Set (RelSym L)}
    (p : RelSym L) (hp : p ∈ S) : (extendNeg L S).Sentence :=
  BoundedFormula.alls
    ((BoundedFormula.rel (Sum.inr ⟨p.2, hp⟩ : (extendNeg L S).Relations p.1)
        (fun i ↦ Term.var (Sum.inr i))) ⇔
      ∼ (BoundedFormula.rel (Sum.inl p.2 : (extendNeg L S).Relations p.1)
        (fun i ↦ Term.var (Sum.inr i))))

theorem realize_complementSentence {L : Language.{u, v}} {M : Type w} {S : Set (RelSym L)}
    (I' : (extendNeg L S).Structure M) (p : RelSym L) (hp : p ∈ S) :
    @Sentence.Realize (extendNeg L S) M I' (complementSentence p hp) ↔
      ∀ xs : Fin p.1 → M, I'.RelMap (Sum.inr ⟨p.2, hp⟩) xs ↔ ¬ I'.RelMap (Sum.inl p.2) xs := by
  change Formula.Realize (complementSentence p hp) default ↔ _
  unfold complementSentence
  rw [BoundedFormula.realize_alls]
  refine forall_congr' (fun xs ↦ ?_)
  simp [BoundedFormula.realize_iff, BoundedFormula.Realize, Term.realize]

/-- Repaired FO(FD) theory `T_D = { Δ_D } ∪ { ∀ x̄, P^¬(x̄) ↔ ¬ P(x̄) | P ∈ def(D) }` for
Theorem 3.5 (`main.tex:285-287`). -/
noncomputable def toFOFDTheory {L : Language.{u, v}} (D : GID L) :
    FOFDTheory (extendNeg L D.definedPreds) where
  sentences := {φ | ∃ (p : RelSym L) (hp : p ∈ D.definedPreds), φ = complementSentence p hp}
  defs := {D.toFD}

/-- Sharp repair of Theorem 3.5 (`main.tex:285-287`): for any GID `D` (with unique heads,
per Section 2.1) and any domain `M`, there is a bijection between `Σ`-models `I` of `D` and
`Σ'`-models `I'` of `D.toFOFDTheory` (`Δ_D` plus `∀ x̄, P^¬(x̄) ↔ ¬ P(x̄)`) such that
`I'|_Σ = I` and `(P^¬)^{I'} = (P^I)^c` for every `P ∈ def(D)`. -/
noncomputable def theorem_3_5_repaired_bijection {L : Language.{u, v}} {M : Type w}
    (D : GID L) (huniq : D.HasUniqueHeads) :
    {I : L.Structure M // D.Models I} ≃
      {I' : (extendNeg L D.definedPreds).Structure M // D.toFOFDTheory.Models I'} where
  toFun := fun ⟨I, hM⟩ ↦
    ⟨liftStructure D.definedPreds I, by
      rw [FOFDTheory.models_iff]
      have hred : reductStructure (extendNegEmb L D.definedPreds)
          (liftStructure D.definedPreds I) = I := by
        apply structure_ext
        · intro _ _ _; rw [reductStructure_funMap]; exact liftStructure_funMap _ _ _ _
        · intro _ _ _
          rw [reductStructure_relMap]
          exact iff_of_eq (liftStructure_relMap_inl _ _ _ _)
      have hval := toFD_val_eq_wfModel D huniq I (liftStructure D.definedPreds I) hred
      have hM' := (GID.models_iff I D).mp hM
      refine ⟨?_, ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        rw [realize_complementSentence]
        intro xs
        rw [liftStructure_relMap_inr, liftStructure_relMap_inl]
      · intro d hd
        simp only [toFOFDTheory, Set.mem_singleton_iff] at hd; subst hd
        rw [FixpointDef.models_iff]
        funext ⟨⟨n, R⟩, hR⟩ xs
        cases R with
        | inl R₀ =>
          have hmem : (⟨n, R₀⟩ : RelSym L) ∈ D.definedPreds := by
            rcases (toFD_definedPreds_iff D _).mp hR with ⟨_, hq, he | he⟩
            · exact sigma_inl_inj' he ▸ hq
            · exact False.elim (sigma_inl_ne_inr' he)
          have h1 := hval.1 ⟨⟨n, R₀⟩, hmem⟩ xs
          have h2 := congrFun (congrFun hM'.1 ⟨⟨n, R₀⟩, hmem⟩) xs
          change (liftStructure D.definedPreds I).RelMap (Sum.inl R₀) xs = _
          rw [liftStructure_relMap_inl]
          exact propext ((iff_of_eq h2).trans h1.symm)
        | inr R₀ =>
          rcases R₀ with ⟨R₀, hR₀⟩
          have h1 := hval.2 ⟨⟨n, R₀⟩, hR₀⟩ xs
          have h2 := congrFun (congrFun (hM'.1.trans hM'.2) ⟨⟨n, R₀⟩, hR₀⟩) xs
          change (liftStructure D.definedPreds I).RelMap (Sum.inr ⟨R₀, hR₀⟩) xs = _
          rw [liftStructure_relMap_inr]
          exact propext ((not_congr (iff_of_eq h2)).trans h1.symm)⟩
  invFun := fun ⟨I', hM'⟩ ↦
    ⟨reductStructure (extendNegEmb L D.definedPreds) I', by
      rw [FOFDTheory.models_iff] at hM'
      have hFD : D.toFD.Models I' := hM'.2 D.toFD (Set.mem_singleton _)
      rw [FixpointDef.models_iff] at hFD
      have hval := toFD_val_eq_wfModel D huniq
        (reductStructure (extendNegEmb L D.definedPreds) I') I' rfl
      have hcomp : ∀ (p : D.definedPreds) (xs : Fin p.1.1 → M),
          I'.RelMap (Sum.inr ⟨p.1.2, p.2⟩) xs ↔ ¬ I'.RelMap (Sum.inl p.1.2) xs := by
        intro p xs
        exact (realize_complementSentence I' p.1 p.2).mp (hM'.1 _ ⟨p.1, p.2, rfl⟩) xs
      have hlow : restrictRel (reductStructure (extendNegEmb L D.definedPreds) I')
          D.definedPreds = wfLower D (reductStructure (extendNegEmb L D.definedPreds) I') := by
        funext p xs
        have h1 := congrFun (congrFun hFD
          ⟨⟨p.1.1, Sum.inl p.1.2⟩, (toFD_definedPreds_iff D _).mpr ⟨p.1, p.2, Or.inl rfl⟩⟩) xs
        have hredRel :
            restrictRel (reductStructure (extendNegEmb L D.definedPreds) I') D.definedPreds p xs =
              I'.RelMap (Sum.inl p.1.2) xs :=
          reductStructure_relMap (extendNegEmb L D.definedPreds) I' p.1.2 xs
        rw [hredRel]
        exact propext ((iff_of_eq h1).trans (hval.1 p xs))
      have htot : wfLower D (reductStructure (extendNegEmb L D.definedPreds) I') =
          wfUpper D (reductStructure (extendNegEmb L D.definedPreds) I') := by
        funext p xs
        have h1 := congrFun (congrFun hFD
          ⟨⟨p.1.1, Sum.inr ⟨p.1.2, p.2⟩⟩,
            (toFD_definedPreds_iff D _).mpr ⟨p.1, p.2, Or.inr rfl⟩⟩) xs
        have h2 : ¬ wfUpper D (reductStructure (extendNegEmb L D.definedPreds) I') p xs ↔
            ¬ I'.RelMap (Sum.inl p.1.2) xs :=
          (hval.2 p xs).symm.trans ((iff_of_eq h1.symm).trans (hcomp p xs))
        have h3 : wfUpper D (reductStructure (extendNegEmb L D.definedPreds) I') p xs ↔
            I'.RelMap (Sum.inl p.1.2) xs := not_iff_not.mp h2
        have h4 := congrFun (congrFun hlow p) xs
        have hredRel :
            restrictRel (reductStructure (extendNegEmb L D.definedPreds) I') D.definedPreds p xs =
              I'.RelMap (Sum.inl p.1.2) xs :=
          reductStructure_relMap (extendNegEmb L D.definedPreds) I' p.1.2 xs
        rw [hredRel] at h4
        exact propext ((iff_of_eq h4.symm).trans h3.symm)
      exact (GID.models_iff ..).mpr ⟨hlow, htot⟩⟩
  left_inv := fun ⟨I, _⟩ ↦ by
    apply Subtype.ext
    apply structure_ext
    · intro _ _ _; rw [reductStructure_funMap]; exact liftStructure_funMap _ _ _ _
    · intro _ _ _; rw [reductStructure_relMap]; exact iff_of_eq (liftStructure_relMap_inl _ _ _ _)
  right_inv := fun ⟨I', hM'⟩ ↦ by
    rw [FOFDTheory.models_iff] at hM'
    apply Subtype.ext
    apply structure_ext
    · intro n f xs
      exact (liftStructure_funMap ..).trans
        (reductStructure_funMap (extendNegEmb L D.definedPreds) I' f xs)
    · intro n R xs
      cases R with
      | inl R₀ =>
        rw [liftStructure_relMap_inl]
        exact iff_of_eq (reductStructure_relMap (extendNegEmb L D.definedPreds) I' R₀ xs)
      | inr R₀ =>
        rcases R₀ with ⟨R₀, hR₀⟩
        rw [liftStructure_relMap_inr]
        have hrel := reductStructure_relMap (extendNegEmb L D.definedPreds) I' R₀ xs
        have hcomp := (realize_complementSentence I' ⟨n, R₀⟩ hR₀).mp
          (hM'.1 _ ⟨⟨n, R₀⟩, hR₀, rfl⟩) xs
        exact (not_congr (iff_of_eq hrel)).trans hcomp.symm

/-- The bijection of `theorem_3_5_repaired_bijection` preserves the reduct on `Σ` and maps
each `P^¬` to the relative complement of `P^I`. -/
theorem theorem_3_5_repaired_bijection_spec {L : Language.{u, v}} {M : Type w}
    (D : GID L) (huniq : D.HasUniqueHeads)
    (I : {I : L.Structure M // D.Models I}) :
    reductStructure (extendNegEmb L D.definedPreds)
      (theorem_3_5_repaired_bijection D huniq I).1 = I.1 ∧
    ∀ {n : ℕ} (P : L.Relations n) (hP : (⟨n, P⟩ : RelSym L) ∈ D.definedPreds) (xs : Fin n → M),
      (theorem_3_5_repaired_bijection D huniq I).1.RelMap (Sum.inr ⟨P, hP⟩) xs ↔
        ¬ I.1.RelMap P xs := by
  refine ⟨?_, fun P hP xs ↦ by
    change (liftStructure D.definedPreds I.1).RelMap (Sum.inr ⟨P, hP⟩) xs ↔ _
    rw [liftStructure_relMap_inr]⟩
  apply structure_ext
  · intro _ _ _; rw [reductStructure_funMap]; exact liftStructure_funMap _ _ _ _
  · intro _ _ _; rw [reductStructure_relMap]; exact iff_of_eq (liftStructure_relMap_inl _ _ _ _)

/-- Second sharp repair of Theorem 3.5: when `D` is total on `M` (its well-founded model is
two-valued for every `L`-structure on `M`), `Δ_D` alone already admits the exact bijection
with `Σ`-models of `D`. -/
noncomputable def theorem_3_5_total_gid_bijection {L : Language.{u, v}} {M : Type w}
    (D : GID L) (huniq : D.HasUniqueHeads)
    (htotal : ∀ I : L.Structure M, D.IsTotalOn I) :
    {I : L.Structure M // D.Models I} ≃
      {I' : (extendNeg L D.definedPreds).Structure M // D.toFD.Models I'} :=
  (theorem_3_5_repaired_bijection D huniq).trans
    { toFun := fun ⟨I', hM'⟩ ↦
        ⟨I', ((FOFDTheory.models_iff ..).mp hM').2 D.toFD (Set.mem_singleton _)⟩
      invFun := fun ⟨I', hFD⟩ ↦
        ⟨I', by
          rw [FOFDTheory.models_iff]
          refine ⟨?_, fun d hd ↦ by
            simp only [toFOFDTheory, Set.mem_singleton_iff] at hd; subst hd; exact hFD⟩
          rintro _ ⟨p, hp, rfl⟩
          rw [realize_complementSentence]
          intro xs
          have hFD' := (FixpointDef.models_iff ..).mp hFD
          have hval := toFD_val_eq_wfModel D huniq
            (reductStructure (extendNegEmb L D.definedPreds) I') I' rfl
          have h1 := congrFun (congrFun hFD'
            ⟨⟨p.1, Sum.inl p.2⟩, (toFD_definedPreds_iff D _).mpr ⟨p, hp, Or.inl rfl⟩⟩) xs
          have h2 := congrFun (congrFun hFD'
            ⟨⟨p.1, Sum.inr ⟨p.2, hp⟩⟩, (toFD_definedPreds_iff D _).mpr ⟨p, hp, Or.inr rfl⟩⟩) xs
          have htot := congrFun (congrFun
            ((GID.isTotalOn_iff ..).mp
              (htotal (reductStructure (extendNegEmb L D.definedPreds) I'))) ⟨p, hp⟩) xs
          have hp_iff : I'.RelMap (Sum.inl p.2) xs ↔
              wfLower D (reductStructure (extendNegEmb L D.definedPreds) I') ⟨p, hp⟩ xs :=
            (iff_of_eq h1).trans (hval.1 ⟨p, hp⟩ xs)
          have hneg_iff : I'.RelMap (Sum.inr ⟨p.2, hp⟩) xs ↔
              ¬ wfUpper D (reductStructure (extendNegEmb L D.definedPreds) I') ⟨p, hp⟩ xs :=
            (iff_of_eq h2).trans (hval.2 ⟨p, hp⟩ xs)
          exact hneg_iff.trans ((not_congr (iff_of_eq htot.symm)).trans (not_congr hp_iff.symm))⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

end GID

/-! ### Transport of Fixpoint Definitions Along Injective Language Homomorphisms -/

/-- Lift a `Rule` along a language homomorphism `φ : L₁ →ᴸ L₂`. -/
def Rule.onLHom {L₁ L₂ : Language} (φ : L₁ →ᴸ L₂) (r : Rule L₁) : Rule L₂ where
  arity := r.arity
  head := φ.onRelation r.head
  body := φ.onFormula r.body

mutual

/-- Lift a `FixpointDef` along a language homomorphism `φ : L₁ →ᴸ L₂`. -/
def FixpointDef.onLHom {L₁ L₂ : Language} (φ : L₁ →ᴸ L₂) :
    FixpointDef L₁ → FixpointDef L₂
  | .mk k rs ds => .mk k (rs.map (Rule.onLHom φ)) (onLHomList φ ds)

/-- Lift a list of subdefinitions along `φ`. -/
def FixpointDef.onLHomList {L₁ L₂ : Language} (φ : L₁ →ᴸ L₂) :
    List (FixpointDef L₁) → List (FixpointDef L₂)
  | [] => []
  | d :: ds => FixpointDef.onLHom φ d :: onLHomList φ ds

end

theorem FixpointDef.onLHomList_eq_map {L₁ L₂ : Language} (φ : L₁ →ᴸ L₂)
    (ds : List (FixpointDef L₁)) :
    FixpointDef.onLHomList φ ds = ds.map (FixpointDef.onLHom φ) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change FixpointDef.onLHom φ d :: FixpointDef.onLHomList φ ds = _
    rw [ih]; rfl

theorem FixpointDef.onLHom_kind {L₁ L₂ : Language} (φ : L₁ →ᴸ L₂) (D : FixpointDef L₁) :
    (D.onLHom φ).kind = D.kind := by
  cases D; rfl

theorem FixpointDef.onLHom_definedPreds {L₁ L₂ : Language} (φ : L₁ →ᴸ L₂)
    (D : FixpointDef L₁) (p : RelSym L₂) :
    p ∈ (D.onLHom φ).definedPreds ↔
      ∃ q ∈ D.definedPreds, (⟨q.1, φ.onRelation q.2⟩ : RelSym L₂) = p := by
  induction D using FixpointDef.ind with
  | hmk k rs ds ih =>
    change p ∈ (FixpointDef.mk k (rs.map (Rule.onLHom φ)) (onLHomList φ ds)).definedPreds ↔ _
    rw [FixpointDef.mem_definedPreds_mk, FixpointDef.onLHomList_eq_map]
    simp only [List.mem_map]
    constructor
    · rintro (⟨_, ⟨r, hr, rfl⟩, rfl⟩ | ⟨_, ⟨d, hd, rfl⟩, hp⟩)
      · exact ⟨r.headSym, (FixpointDef.mem_definedPreds_mk ..).mpr (Or.inl ⟨r, hr, rfl⟩), rfl⟩
      · rcases (ih d hd).mp hp with ⟨q, hq, rfl⟩
        exact ⟨q, (FixpointDef.mem_definedPreds_mk ..).mpr (Or.inr ⟨d, hd, hq⟩), rfl⟩
    · rintro ⟨q, hq, rfl⟩
      rw [FixpointDef.mem_definedPreds_mk] at hq
      rcases hq with ⟨r, hr, rfl⟩ | ⟨d, hd, hqd⟩
      · exact Or.inl ⟨Rule.onLHom φ r, ⟨r, hr, rfl⟩, rfl⟩
      · exact Or.inr ⟨d.onLHom φ, ⟨d, hd, rfl⟩, (ih d hd).mpr ⟨q, hqd, rfl⟩⟩

private theorem relAssign_cast_eq {L : Language} {M : Type w} {S : Set (RelSym L)}
    (J : RelAssignment L M S) {p q : S} (heq : p.1 = q.1) (xs : Fin p.1.1 → M) :
    J q (fun i ↦ xs (Fin.cast (congrArg Sigma.fst heq.symm) i)) = J p xs := by
  rcases p with ⟨p, hp⟩
  rcases q with ⟨q, hq⟩
  dsimp only at heq
  subst heq
  rfl

/-- Transport of `FixpointDef.Models` along an injective language homomorphism. -/
theorem FixpointDef.onLHom_models_iff_of_inj {L₁ L₂ : Language} {M : Type w}
    (φ : L₁ →ᴸ L₂)
    (hinj : ∀ {n} {R₁ R₂ : L₁.Relations n}, φ.onRelation R₁ = φ.onRelation R₂ → R₁ = R₂)
    (D : FixpointDef L₁) (I₂ : L₂.Structure M) :
    (D.onLHom φ).Models I₂ ↔ D.Models (reductStructure φ I₂) := by
  let mapSym : RelSym L₁ → RelSym L₂ := fun q ↦ ⟨q.1, φ.onRelation q.2⟩
  have hmapInj : Function.Injective mapSym := by
    intro ⟨n₁, R₁⟩ ⟨n₂, R₂⟩ heq
    simp only [mapSym, Sigma.mk.injEq] at heq
    rcases heq with ⟨rfl, hheq⟩
    exact congrArg (Sigma.mk n₁) (hinj (eq_of_heq hheq))
  let e : ∀ (D : FixpointDef L₁),
      RelAssignment L₁ M D.definedPreds ≃o
      RelAssignment L₂ M (D.onLHom φ).definedPreds := fun D ↦
    { toFun := fun J p xs ↦
        let h := (FixpointDef.onLHom_definedPreds φ D p.1).mp p.2
        let q := Classical.choose h
        let hq := Classical.choose_spec h
        J ⟨q, hq.1⟩ (fun i ↦ xs (Fin.cast (congrArg Sigma.fst hq.2) i))
      invFun := fun J' q xs ↦
        J' ⟨mapSym q.1, (FixpointDef.onLHom_definedPreds φ D _).mpr ⟨q.1, q.2, rfl⟩⟩ xs
      left_inv := fun J ↦ by
        funext ⟨q, hq⟩ xs
        dsimp only
        set h := (FixpointDef.onLHom_definedPreds φ D (mapSym q)).mp
          ((FixpointDef.onLHom_definedPreds φ D _).mpr ⟨q, hq, rfl⟩)
        have hqeq : q = Classical.choose h := (hmapInj (Classical.choose_spec h).2).symm
        exact relAssign_cast_eq J (p := ⟨q, hq⟩)
          (q := ⟨Classical.choose h, (Classical.choose_spec h).1⟩) hqeq xs
      right_inv := fun J' ↦ by
        funext ⟨p, hp⟩ xs
        dsimp only
        set h := (FixpointDef.onLHom_definedPreds φ D p).mp hp
        have hqeq : p = mapSym (Classical.choose h) := (Classical.choose_spec h).2.symm
        exact relAssign_cast_eq J' (p := ⟨p, hp⟩)
          (q := ⟨mapSym (Classical.choose h),
            (FixpointDef.onLHom_definedPreds φ D _).mpr
              ⟨Classical.choose h, (Classical.choose_spec h).1, rfl⟩⟩) hqeq xs
      map_rel_iff' := by
        intro J₁ J₂
        constructor
        · intro hle q xs hxs
          have h := hle ⟨mapSym q.1,
            (FixpointDef.onLHom_definedPreds φ D _).mpr ⟨q.1, q.2, rfl⟩⟩ xs
          dsimp only at h
          set ex := (FixpointDef.onLHom_definedPreds φ D (mapSym q.1)).mp
            ((FixpointDef.onLHom_definedPreds φ D _).mpr ⟨q.1, q.2, rfl⟩)
          have hqeq : q.1 = Classical.choose ex := (hmapInj (Classical.choose_spec ex).2).symm
          have hc₁ := relAssign_cast_eq J₁ (p := q)
            (q := ⟨Classical.choose ex, (Classical.choose_spec ex).1⟩) hqeq xs
          have hc₂ := relAssign_cast_eq J₂ (p := q)
            (q := ⟨Classical.choose ex, (Classical.choose_spec ex).1⟩) hqeq xs
          exact (iff_of_eq hc₂).mp (h ((iff_of_eq hc₁).mpr hxs))
        · intro hle p xs hxs
          exact hle _ _ hxs }
  have heApply : ∀ (D : FixpointDef L₁) (J : RelAssignment L₁ M D.definedPreds)
      (q : D.definedPreds) (xs : Fin q.1.1 → M),
      e D J ⟨mapSym q.1, (FixpointDef.onLHom_definedPreds φ D _).mpr ⟨q.1, q.2, rfl⟩⟩ xs =
        J q xs := by
    intro D J q xs
    exact congrFun (congrFun ((e D).symm_apply_apply J) q) xs
  have hval : ∀ (D : FixpointDef L₁) (I₂ : L₂.Structure M),
      FixpointDef.fdVal (D.onLHom φ) I₂ = e D (FixpointDef.fdVal D (reductStructure φ I₂)) := by
    intro D
    induction D using FixpointDef.ind with
    | hmk k rs ds ih =>
      intro I₂
      have hop : ∀ (J : RelAssignment L₁ M (FixpointDef.mk k rs ds).definedPreds),
          FixpointDef.fdOpFun ((FixpointDef.mk k rs ds).onLHom φ) I₂ (e _ J) =
            e _ (FixpointDef.fdOpFun (.mk k rs ds) (reductStructure φ I₂) J) := by
        intro J
        apply (e _).symm.injective
        rw [OrderIso.symm_apply_apply]
        funext ⟨q, hq⟩ xs
        have hloc_iff : ∀ r : RelSym L₁,
            mapSym r ∈ ((FixpointDef.mk k rs ds).onLHom φ).localPreds ↔
              r ∈ (FixpointDef.mk k rs ds).localPreds := by
          intro r
          rw [FixpointDef.mem_localPreds_iff, FixpointDef.mem_localPreds_iff]
          change (∃ r' ∈ rs.map (Rule.onLHom φ), r'.headSym = mapSym r) ↔ _
          simp only [List.mem_map]
          constructor
          · rintro ⟨_, ⟨r₀, hr₀, rfl⟩, he⟩
            exact ⟨r₀, hr₀, hmapInj he⟩
          · rintro ⟨r₀, hr₀, rfl⟩
            exact ⟨Rule.onLHom φ r₀, ⟨r₀, hr₀, rfl⟩, rfl⟩
        let D₂ : FixpointDef L₂ := .mk k (rs.map (Rule.onLHom φ)) (FixpointDef.onLHomList φ ds)
        let J₂ : RelAssignment L₂ M D₂.definedPreds := e (.mk k rs ds) J
        let mq : D₂.definedPreds :=
          ⟨mapSym q, (FixpointDef.onLHom_definedPreds φ (.mk k rs ds) _).mpr ⟨q, hq, rfl⟩⟩
        have hJloc_reduct :
            reductStructure φ
              (overrideStructure I₂
                (restrictAssign (FixpointDef.localPreds_subset_definedPreds D₂) J₂)) =
            overrideStructure (reductStructure φ I₂)
              (restrictAssign (FixpointDef.localPreds_subset_definedPreds _) J) := by
          apply structure_ext
          · intro _ f ys
            rw [reductStructure_funMap, overrideStructure_funMap, overrideStructure_funMap,
              reductStructure_funMap]
          · intro n R ys
            rw [reductStructure_relMap]
            by_cases hl : (⟨n, R⟩ : RelSym L₁) ∈ (FixpointDef.mk k rs ds).localPreds
            · have hl2 : mapSym ⟨n, R⟩ ∈ D₂.localPreds := (hloc_iff ⟨n, R⟩).mpr hl
              rw [overrideStructure_relMap_of_mem I₂ _ hl2,
                overrideStructure_relMap_of_mem (reductStructure φ I₂) _ hl]
              exact iff_of_eq (heApply _ J
                ⟨⟨n, R⟩, FixpointDef.localPreds_subset_definedPreds _ hl⟩ ys)
            · have hl2 : mapSym ⟨n, R⟩ ∉ D₂.localPreds :=
                fun h ↦ hl ((hloc_iff ⟨n, R⟩).mp h)
              rw [overrideStructure_relMap_of_not_mem I₂ _ hl2,
                overrideStructure_relMap_of_not_mem (reductStructure φ I₂) _ hl,
                reductStructure_relMap]
        have happly : ∀ (ls : List (FixpointDef L₁))
            (hls : ∀ d ∈ ls, d ∈ ds) (I' : L₂.Structure M) (r : RelSym L₁) (ys : Fin r.1 → M),
            FixpointDef.applySubdefsVal (FixpointDef.onLHomList φ ls)
              (toRelValuation I₂) I' (mapSym r) ys =
            FixpointDef.applySubdefsVal ls (toRelValuation (reductStructure φ I₂))
              (reductStructure φ I') r ys := by
          intro ls hls I' r ys
          induction ls with
          | nil =>
            change FixpointDef.applySubdefsVal [] _ _ _ _ = _
            rw [FixpointDef.applySubdefsVal_nil, FixpointDef.applySubdefsVal_nil]
            exact (reductStructure_relMap φ I₂ r.2 ys).symm
          | cons d ds₀ ihls =>
            have hd : d ∈ ds := hls d (List.mem_cons_self ..)
            have hds₀ : ∀ d' ∈ ds₀, d' ∈ ds := fun d' hd' ↦ hls d' (List.mem_cons_of_mem _ hd')
            change FixpointDef.applySubdefsVal
              (d.onLHom φ :: FixpointDef.onLHomList φ ds₀) _ _ _ _ = _
            rw [FixpointDef.applySubdefsVal_cons, FixpointDef.applySubdefsVal_cons]
            by_cases hr : r ∈ d.definedPreds
            · have hr2 : mapSym r ∈ (d.onLHom φ).definedPreds :=
                (FixpointDef.onLHom_definedPreds φ d _).mpr ⟨r, hr, rfl⟩
              rw [overrideRelValuation_of_mem _ _ hr2, overrideRelValuation_of_mem _ _ hr,
                ih d hd I']
              exact heApply d _ ⟨r, hr⟩ ys
            · have hr2 : mapSym r ∉ (d.onLHom φ).definedPreds := by
                intro hm
                rcases (FixpointDef.onLHom_definedPreds φ d _).mp hm with ⟨q', hq', he⟩
                exact hr (hmapInj he ▸ hq')
              rw [overrideRelValuation_of_not_mem _ _ hr2, overrideRelValuation_of_not_mem _ _ hr]
              exact ihls hds₀
        change FixpointDef.fdOpFun D₂ I₂ J₂ mq xs = _
        by_cases hl : q ∈ (FixpointDef.mk k rs ds).localPreds
        · have hl2 : mq.1 ∈ D₂.localPreds := (hloc_iff q).mpr hl
          rw [FixpointDef.fdOpFun_local I₂ J₂ mq hl2 xs,
            FixpointDef.fdOpFun_local (reductStructure φ I₂) J ⟨q, hq⟩ hl xs]
          let S₂ : L₂.Structure M :=
            withRelValuation I₂
              (overrideRelValuation
                (FixpointDef.applySubdefsVal (FixpointDef.onLHomList φ ds)
                  (toRelValuation I₂)
                  (overrideStructure I₂
                    (restrictAssign (FixpointDef.localPreds_subset_definedPreds D₂) J₂)))
                (restrictAssign (FixpointDef.localPreds_subset_definedPreds D₂) J₂))
          have hStructRed :
              reductStructure φ S₂ =
              withRelValuation (reductStructure φ I₂)
                (overrideRelValuation
                  (FixpointDef.applySubdefsVal ds (toRelValuation (reductStructure φ I₂))
                    (overrideStructure (reductStructure φ I₂)
                      (restrictAssign (FixpointDef.localPreds_subset_definedPreds _) J)))
                  (restrictAssign (FixpointDef.localPreds_subset_definedPreds _) J)) := by
            apply structure_ext
            · intro _ f ys; rw [reductStructure_funMap, withRelValuation_funMap,
                withRelValuation_funMap, reductStructure_funMap]
            · intro n R ys
              rw [reductStructure_relMap, withRelValuation_relMap, withRelValuation_relMap]
              by_cases hrl : (⟨n, R⟩ : RelSym L₁) ∈ (FixpointDef.mk k rs ds).localPreds
              · have hrl2 : mapSym ⟨n, R⟩ ∈ D₂.localPreds := (hloc_iff ⟨n, R⟩).mpr hrl
                rw [overrideRelValuation_of_mem _ _ hrl2, overrideRelValuation_of_mem _ _ hrl]
                exact iff_of_eq (heApply _ J
                  ⟨⟨n, R⟩, FixpointDef.localPreds_subset_definedPreds _ hrl⟩ ys)
              · have hrl2 : mapSym ⟨n, R⟩ ∉ D₂.localPreds :=
                  fun h ↦ hrl ((hloc_iff ⟨n, R⟩).mp h)
                rw [overrideRelValuation_of_not_mem _ _ hrl2,
                  overrideRelValuation_of_not_mem _ _ hrl,
                  happly ds (fun _ h ↦ h) _ ⟨n, R⟩ ys, hJloc_reduct]
          apply propext
          rw [FixpointDef.evalRuleList_iff, FixpointDef.evalRuleList_iff]
          simp only [List.mem_map]
          constructor
          · rintro ⟨_, ⟨⟨ar, hd, bd⟩, hr, rfl⟩, hlen, hhead, hbody⟩
            dsimp only [Rule.onLHom] at hlen hhead hbody
            cases hlen
            have hhd : hd = q.2 := hinj hhead
            refine ⟨⟨_, hd, bd⟩, hr, rfl, hhd, ?_⟩
            have hrel := reductStructure_realize_onFormula φ S₂ bd xs
            rw [← hStructRed]
            exact hrel.mp hbody
          · rintro ⟨⟨ar, hd, bd⟩, hr, hlen, hhead, hbody⟩
            dsimp only at hlen hhead hbody
            cases hlen
            cases hhead
            refine ⟨Rule.onLHom φ ⟨_, q.2, bd⟩, ⟨⟨_, q.2, bd⟩, hr, rfl⟩, rfl, rfl, ?_⟩
            have hrel := reductStructure_realize_onFormula φ S₂ bd xs
            rw [← hStructRed] at hbody
            exact hrel.mpr hbody
        · have hl2 : mq.1 ∉ D₂.localPreds := fun h ↦ hl ((hloc_iff q).mp h)
          rw [FixpointDef.fdOpFun_not_local I₂ J₂ mq hl2 xs,
            FixpointDef.fdOpFun_not_local (reductStructure φ I₂) J ⟨q, hq⟩ hl xs,
            happly ds (fun _ h ↦ h) _ q xs, hJloc_reduct]
      cases k
      · rw [FixpointDef.fdVal_eq_rawLfp _ _ (FixpointDef.onLHom_kind φ _),
          FixpointDef.fdVal_eq_rawLfp _ _ rfl]
        exact FixpointDef.rawLfp_map_orderIso (e _) _ _ hop
      · rw [FixpointDef.fdVal_eq_rawGfp _ _ (FixpointDef.onLHom_kind φ _),
          FixpointDef.fdVal_eq_rawGfp _ _ rfl]
        exact FixpointDef.rawGfp_map_orderIso (e _) _ _ hop
  rw [FixpointDef.models_iff, FixpointDef.models_iff, hval D I₂]
  have hredEq : restrictRel I₂ (D.onLHom φ).definedPreds =
      e D (restrictRel (reductStructure φ I₂) D.definedPreds) := by
    apply (e D).symm.injective
    rw [OrderIso.symm_apply_apply]
    funext ⟨q, hq⟩ xs
    exact (reductStructure_relMap φ I₂ q.2 xs).symm
  rw [hredEq]
  exact (e D).injective.eq_iff

/-! ### Rule-Head Normalization (Section 2.1, `main.tex:140`) -/

/-- Disjunction of a finite list of formulas. -/
def bigSupFormula {L : Language.{u, v}} {α : Type*} : List (L.Formula α) → L.Formula α
  | [] => ⊥
  | φ :: φs => φ ⊔ bigSupFormula φs

theorem realize_bigSupFormula {L : Language.{u, v}} {M : Type w} {α : Type*}
    (I : L.Structure M) {S : Set (RelSym L)} (X Y : RelAssignment L M S)
    (φs : List (L.Formula α)) (v : α → M) :
    evalTwo I X Y (bigSupFormula φs) v Fin.elim0 ↔
      ∃ φ ∈ φs, evalTwo I X Y φ v Fin.elim0 := by
  induction φs with
  | nil => simp [bigSupFormula, evalTwo_bot]
  | cons φ φs ih =>
    simp only [bigSupFormula, List.mem_cons, exists_eq_or_imp, ← ih]
    exact evalTwo_sup I X Y φ (bigSupFormula φs) v Fin.elim0

/-- Combine all rules in `D` with the same head predicate into a single disjunctive rule
(Section 2.1, `main.tex:140`), producing a GID with `HasUniqueHeads` and identical semantics. -/
noncomputable def GID.normalizeHeads {L : Language.{u, v}} (D : GID L) : GID L := by
  classical
  let heads : List (RelSym L) := (D.rules.map Rule.headSym).dedup
  let mkRule : RelSym L → Rule L := fun p ↦
    let bodies : List (L.Formula (Fin p.1)) :=
      D.rules.filterMap (fun r ↦
        if h : r.arity = p.1 then
          if h ▸ r.head = p.2 then some (h ▸ r.body) else none
        else none)
    ⟨p.1, p.2, bigSupFormula bodies⟩
  exact ⟨heads.map mkRule⟩

theorem GID.normalizeHeads_hasUniqueHeads {L : Language.{u, v}} (D : GID L) :
    D.normalizeHeads.HasUniqueHeads := by
  classical
  rw [GID.hasUniqueHeads_iff]
  unfold GID.normalizeHeads
  simp only [List.map_map]
  change ((List.map Rule.headSym D.rules).dedup.map id).Nodup
  rw [List.map_id]
  exact List.nodup_dedup _

theorem GID.normalizeHeads_definedPreds {L : Language.{u, v}} (D : GID L) :
    D.normalizeHeads.definedPreds = D.definedPreds := by
  classical
  ext p
  rw [GID.mem_definedPreds_iff, GID.mem_definedPreds_iff]
  unfold GID.normalizeHeads
  simp only [List.mem_map, List.mem_dedup]
  constructor
  · rintro ⟨_, ⟨q, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩
    exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨_, ⟨r.headSym, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩

private theorem orderHom_lfp_map_orderIso {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    (e : α ≃o β) (f : α →o α) (g : β →o β) (hcomm : ∀ x, g (e x) = e (f x)) :
    g.lfp = e f.lfp := by
  apply le_antisymm
  · apply OrderHom.lfp_le
    rw [hcomm, OrderHom.map_lfp]
  · rw [← e.le_symm_apply]
    apply OrderHom.lfp_le
    rw [e.le_symm_apply, ← hcomm, e.apply_symm_apply, OrderHom.map_lfp]

/-- `GID.normalizeHeads` preserves `GID.Models` identically on every structure `I`. -/
theorem GID.normalizeHeads_models_iff {L : Language.{u, v}} {M : Type w}
    (D : GID L) (I : L.Structure M) :
    D.normalizeHeads.Models I ↔ D.Models I := by
  classical
  have hdef : D.normalizeHeads.definedPreds = D.definedPreds := D.normalizeHeads_definedPreds
  let castA : RelAssignment L M D.definedPreds ≃o RelAssignment L M D.normalizeHeads.definedPreds :=
    { toFun := fun J p xs ↦ J ⟨p.1, hdef ▸ p.2⟩ xs
      invFun := fun J p xs ↦ J ⟨p.1, hdef.symm ▸ p.2⟩ xs
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro J₁ J₂
        constructor
        · intro h p xs hx; exact h ⟨p.1, hdef.symm ▸ p.2⟩ xs hx
        · intro h p xs hx; exact h ⟨p.1, hdef ▸ p.2⟩ xs hx }
  have hpsi : ∀ (X Y : RelAssignment L M D.definedPreds),
      gidPsi D.normalizeHeads I (castA X) (castA Y) = castA (gidPsi D I X Y) := by
    intro X Y
    funext ⟨⟨n, P⟩, hp⟩ xs
    apply propext
    change gidPsi D.normalizeHeads I (castA X) (castA Y) ⟨⟨n, P⟩, hp⟩ xs ↔
      gidPsi D I X Y ⟨⟨n, P⟩, hdef ▸ hp⟩ xs
    rw [gidPsi_iff, gidPsi_iff]
    have hEvalEq : ∀ {k : ℕ} (φ : L.BoundedFormula (Fin k) 0) (v : Fin k → M),
        evalTwo I (castA X) (castA Y) φ v Fin.elim0 ↔ evalTwo I X Y φ v Fin.elim0 := by
      intro k φ v
      have hgen : ∀ {m : ℕ} (ψ : L.BoundedFormula (Fin k) m)
          (X' Y' : RelAssignment L M D.definedPreds) (ys : Fin m → M),
          evalTwo I (castA X') (castA Y') ψ v ys ↔ evalTwo I X' Y' ψ v ys := by
        intro m ψ
        induction ψ with
        | falsum =>
          intro _ _ _
          change evalTwo I _ _ ⊥ _ _ ↔ evalTwo I _ _ ⊥ _ _
          rw [evalTwo_bot, evalTwo_bot]
        | equal _ _ => intro _ _ _; rw [evalTwo_equal, evalTwo_equal]
        | rel R ts =>
          intro X' Y' ys
          rw [evalTwo_rel, evalTwo_rel]
          by_cases hm : (⟨_, R⟩ : RelSym L) ∈ D.definedPreds
          · have hm' : (⟨_, R⟩ : RelSym L) ∈ D.normalizeHeads.definedPreds := hdef.symm ▸ hm
            rw [dite_eq_left_of_eq_true (eq_true hm'), dite_eq_left_of_eq_true (eq_true hm)]
            rfl
          · have hm' : (⟨_, R⟩ : RelSym L) ∉ D.normalizeHeads.definedPreds :=
              fun h ↦ hm (hdef ▸ h)
            rw [dite_eq_right_of_eq_false (eq_false hm'), dite_eq_right_of_eq_false (eq_false hm)]
        | imp ψ₁ ψ₂ ih₁ ih₂ =>
          intro X' Y' ys
          rw [evalTwo_imp, evalTwo_imp, ih₁ Y' X' ys, ih₂ X' Y' ys]
        | all ψ ih =>
          intro X' Y' ys
          rw [evalTwo_all, evalTwo_all]
          exact forall_congr' (fun a ↦ ih X' Y' (Fin.snoc ys a))
      exact hgen φ X Y Fin.elim0
    constructor
    · rintro ⟨r', hr', hlen, hhead, hbody⟩
      unfold GID.normalizeHeads at hr'
      simp only [List.mem_map, List.mem_dedup] at hr'
      rcases hr' with ⟨⟨m, Q⟩, _, rfl⟩
      dsimp only at hlen hhead hbody
      subst hlen
      subst hhead
      rw [realize_bigSupFormula] at hbody
      rcases hbody with ⟨φ, hφ, hsat⟩
      simp only [List.mem_filterMap] at hφ
      rcases hφ with ⟨r, hr, hopt⟩
      by_cases h1 : r.arity = m
      · rw [dite_eq_left_of_eq_true (eq_true h1)] at hopt
        by_cases h2 : h1 ▸ r.head = Q
        · simp only [h2, ↓reduceIte, Option.some.injEq] at hopt
          subst hopt
          rw [hEvalEq] at hsat
          rcases r with ⟨ar, hd, bd⟩
          dsimp only at h1 h2 hsat
          subst h1
          exact ⟨⟨ar, hd, bd⟩, hr, rfl, h2, hsat⟩
        · simp only [h2, ↓reduceIte, reduceCtorEq] at hopt
      · rw [dite_eq_right_of_eq_false (eq_false h1)] at hopt; cases hopt
    · rintro ⟨⟨ar, hd, bd⟩, hr, hlen, hhead, hbody⟩
      dsimp only at hlen hhead hbody
      subst hlen
      subst hhead
      refine ⟨⟨ar, hd, bigSupFormula (D.rules.filterMap fun r ↦
        if h : r.arity = ar then if h ▸ r.head = hd then some (h ▸ r.body) else none else none)⟩,
        ?_, rfl, rfl, ?_⟩
      · unfold GID.normalizeHeads
        simp only [List.mem_map, List.mem_dedup]
        exact ⟨⟨ar, hd⟩, ⟨⟨ar, hd, bd⟩, hr, rfl⟩, rfl⟩
      · rw [realize_bigSupFormula]
        refine ⟨bd, ?_, ?_⟩
        · simp only [List.mem_filterMap]
          exact ⟨⟨ar, hd, bd⟩, hr, by simp⟩
        · rw [hEvalEq]
          exact hbody
  have hstable : ∀ Y, gidStable D.normalizeHeads I (castA Y) = castA (gidStable D I Y) := by
    intro Y
    rw [gidStable_eq_lfp, gidStable_eq_lfp]
    exact orderHom_lfp_map_orderIso castA (gidPsiHom D I Y) (gidPsiHom D.normalizeHeads I (castA Y))
      (fun X ↦ by rw [gidPsiHom_apply, gidPsiHom_apply]; exact hpsi X Y)
  have hlow : wfLower D.normalizeHeads I = castA (wfLower D I) := by
    rw [wfLower_eq_lfp, wfLower_eq_lfp]
    exact orderHom_lfp_map_orderIso castA (gidAltOp D I) (gidAltOp D.normalizeHeads I) (fun X ↦ by
      rw [gidAltOp_apply, gidAltOp_apply, hstable, hstable])
  have hup : wfUpper D.normalizeHeads I = castA (wfUpper D I) := by
    rw [wfUpper_eq_stable_wfLower, wfUpper_eq_stable_wfLower, hlow, hstable]
  rw [GID.models_iff, GID.models_iff, hlow, hup]
  have hres : restrictRel I D.normalizeHeads.definedPreds = castA (restrictRel I D.definedPreds) :=
    rfl
  rw [hres, castA.injective.eq_iff, castA.injective.eq_iff]

/-! ### Equivalence-Preserving Translation of Entire FO(ID) Theories to FO(FD) -/

/-- Extended vocabulary for translating an entire FO(ID) theory `T`: introduces a separate
negated predicate copy `(D, P)^¬` for each GID `D ∈ T.defs` and `P ∈ D.definedPreds`. -/
abbrev extendTheoryLang {L : Language.{u, v}} (T : FOIDTheory L) :
    Language.{u, max u v} where
  Functions := L.Functions
  Relations n :=
    ULift.{u} (L.Relations n) ⊕
      Σ D : T.defs, {R : L.Relations n // (⟨n, R⟩ : RelSym L) ∈ D.1.normalizeHeads.definedPreds}

/-- Embedding of `L` into `extendTheoryLang T`. -/
abbrev extendTheoryEmb {L : Language.{u, v}} (T : FOIDTheory L) :
    L →ᴸ extendTheoryLang T where
  onFunction _ f := f
  onRelation _ R := Sum.inl (ULift.up R)

/-- Embedding of `extendNeg L D.normalizeHeads.definedPreds` into `extendTheoryLang T`. -/
abbrev extendNegToTheory {L : Language.{u, v}} (T : FOIDTheory L) (D : T.defs) :
    extendNeg L D.1.normalizeHeads.definedPreds →ᴸ extendTheoryLang T where
  onFunction _ f := f
  onRelation _
    | Sum.inl R => Sum.inl (ULift.up R)
    | Sum.inr ⟨R, hR⟩ => Sum.inr ⟨D, ⟨R, hR⟩⟩

/-- Translation of an arbitrary FO(ID) theory `T` into an FO(FD) theory over
`extendTheoryLang T` (no unique-head assumption needed thanks to `GID.normalizeHeads`). -/
noncomputable def FOIDTheory.toFOFDTheory {L : Language.{u, v}} (T : FOIDTheory L) :
    FOFDTheory (extendTheoryLang T) where
  sentences :=
    ((extendTheoryEmb T).onSentence '' T.sentences) ∪
    {ψ | ∃ (D : T.defs) (p : RelSym L) (hp : p ∈ D.1.normalizeHeads.definedPreds),
      ψ = (extendNegToTheory T D).onSentence (GID.complementSentence p hp)}
  defs := {F | ∃ D : T.defs, F = D.1.normalizeHeads.toFD.onLHom (extendNegToTheory T D)}

/-- Equivalence-preserving translation from FO(ID) to FO(FD) (Section 3, `main.tex:267-287`):
for ANY FO(ID) theory `T` over `L` and ANY domain `M`, every `L`-model of `T` extends to a
model of `T.toFOFDTheory`, and every model of `T.toFOFDTheory` restricts to an `L`-model of
`T`. -/
theorem foidTheory_to_fofdTheory_equiv {L : Language.{u, v}} (T : FOIDTheory L) (M : Type w) :
    (∀ I : L.Structure M, T.Models I →
      ∃ I' : (extendTheoryLang T).Structure M,
        T.toFOFDTheory.Models I' ∧ reductStructure (extendTheoryEmb T) I' = I) ∧
    (∀ I' : (extendTheoryLang T).Structure M, T.toFOFDTheory.Models I' →
      T.Models (reductStructure (extendTheoryEmb T) I')) := by
  have hinj : ∀ (D : T.defs) {n : ℕ}
      {R₁ R₂ : (extendNeg L D.1.normalizeHeads.definedPreds).Relations n},
      (extendNegToTheory T D).onRelation R₁ = (extendNegToTheory T D).onRelation R₂ → R₁ = R₂ := by
    intro D n R₁ R₂ heq
    cases R₁ with
    | inl r₁ =>
      cases R₂ with
      | inl r₂ =>
        simp only [Sum.inl.injEq, ULift.up.injEq] at heq
        exact congrArg Sum.inl heq
      | inr r₂ => cases heq
    | inr r₁ =>
      cases R₂ with
      | inl r₂ => cases heq
      | inr r₂ =>
        simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at heq
        exact congrArg Sum.inr heq
  constructor
  · intro I hM
    rw [FOIDTheory.models_iff] at hM
    let I' : (extendTheoryLang T).Structure M :=
      { funMap := fun f xs ↦ I.funMap f xs
        RelMap := fun R xs ↦
          match R with
          | Sum.inl (ULift.up R₀) => I.RelMap R₀ xs
          | Sum.inr ⟨_, ⟨R₀, _⟩⟩ => ¬ I.RelMap R₀ xs }
    have hred : reductStructure (extendTheoryEmb T) I' = I := by
      apply structure_ext
      · intro _ _ _; rw [reductStructure_funMap]; rfl
      · intro _ _ _; rw [reductStructure_relMap]; rfl
    refine ⟨I', (FOFDTheory.models_iff ..).mpr ⟨?_, ?_⟩, hred⟩
    · rintro ψ (⟨φ, hφ, rfl⟩ | ⟨D, p, hp, rfl⟩)
      · rw [reductStructure_realize_onSentence (extendTheoryEmb T) I' φ, hred]
        exact hM.1 φ hφ
      · rw [reductStructure_realize_onSentence (extendNegToTheory T D) I',
          GID.realize_complementSentence]
        intro xs
        rw [reductStructure_relMap, reductStructure_relMap]
        rfl
    · rintro _ ⟨D, rfl⟩
      rw [FixpointDef.onLHom_models_iff_of_inj (extendNegToTheory T D) (hinj D)]
      have hlift : reductStructure (extendNegToTheory T D) I' =
          GID.liftStructure D.1.normalizeHeads.definedPreds I := by
        apply structure_ext
        · intro _ f xs
          rw [reductStructure_funMap]
          change I.funMap f xs = (GID.liftStructure D.1.normalizeHeads.definedPreds I).funMap f xs
          exact (GID.liftStructure_funMap _ _ _ _).symm
        · intro n R xs
          rw [reductStructure_relMap]
          cases R with
          | inl R₀ =>
            change I.RelMap R₀ xs ↔
              (GID.liftStructure D.1.normalizeHeads.definedPreds I).RelMap (Sum.inl R₀) xs
            exact iff_of_eq (GID.liftStructure_relMap_inl _ _ _ _).symm
          | inr R₀ =>
            rcases R₀ with ⟨R₀, hR₀⟩
            change (¬ I.RelMap R₀ xs) ↔
              (GID.liftStructure D.1.normalizeHeads.definedPreds I).RelMap (Sum.inr ⟨R₀, hR₀⟩) xs
            exact iff_of_eq (GID.liftStructure_relMap_inr _ _ _ _ _).symm
      rw [hlift]
      have hMD : D.1.normalizeHeads.Models I := (D.1.normalizeHeads_models_iff I).mpr (hM.2 D.1 D.2)
      exact ((FOFDTheory.models_iff ..).mp
        (GID.theorem_3_5_repaired_bijection D.1.normalizeHeads D.1.normalizeHeads_hasUniqueHeads
          ⟨I, hMD⟩).2).2 D.1.normalizeHeads.toFD (Set.mem_singleton _)
  · intro I' hM'
    rw [FOFDTheory.models_iff] at hM'
    rw [FOIDTheory.models_iff]
    refine ⟨?_, ?_⟩
    · intro φ hφ
      have hsat := hM'.1 _ (Or.inl ⟨φ, hφ, rfl⟩)
      exact (reductStructure_realize_onSentence (extendTheoryEmb T) I' φ).mp hsat
    · intro D hD
      let Dsub : T.defs := ⟨D, hD⟩
      have hFD' : (D.normalizeHeads.toFD.onLHom (extendNegToTheory T Dsub)).Models I' :=
        hM'.2 _ ⟨Dsub, rfl⟩
      rw [FixpointDef.onLHom_models_iff_of_inj (extendNegToTheory T Dsub) (hinj Dsub)] at hFD'
      have hTh : D.normalizeHeads.toFOFDTheory.Models
          (reductStructure (extendNegToTheory T Dsub) I') := by
        rw [FOFDTheory.models_iff]
        refine ⟨?_, fun d hd ↦ by
          simp only [GID.toFOFDTheory, Set.mem_singleton_iff] at hd; subst hd; exact hFD'⟩
        rintro _ ⟨p, hp, rfl⟩
        have hsat := hM'.1 _ (Or.inr ⟨Dsub, p, hp, rfl⟩)
        exact (reductStructure_realize_onSentence (extendNegToTheory T Dsub) I'
          (GID.complementSentence p hp)).mp hsat
      have hmod := ((GID.theorem_3_5_repaired_bijection D.normalizeHeads
        D.normalizeHeads_hasUniqueHeads).symm
        ⟨reductStructure (extendNegToTheory T Dsub) I', hTh⟩).2
      have hcomp : reductStructure (extendNegEmb L D.normalizeHeads.definedPreds)
          (reductStructure (extendNegToTheory T Dsub) I') =
          reductStructure (extendTheoryEmb T) I' := by
        apply structure_ext
        · intro _ _ _; rw [reductStructure_funMap, reductStructure_funMap, reductStructure_funMap]
        · intro _ _ _; rw [reductStructure_relMap, reductStructure_relMap, reductStructure_relMap]
      have hmod' : D.normalizeHeads.Models (reductStructure (extendTheoryEmb T) I') := by
        simpa [GID.theorem_3_5_repaired_bijection, hcomp] using hmod
      exact (D.normalizeHeads_models_iff _).mp hmod'

/-! ### Relation Definability in FO(ID) vs. FO(FD) -/

/-- A unary relation `R : M → Prop` on a structure `I₀ : L₀.Structure M` is **GID-definable**
(definable by a generalized inductive definition in FO(ID)) if there exists an expansion
`L` of `L₀` (with the same function symbols and injective relation embedding `ι : L₀ →ᴸ L`),
a GID `D` over `L` whose defined predicates are disjoint from `L₀` and whose open predicates
lie in `L₀`, a defined unary predicate `P₀ ∈ def(D)`, and a two-valued well-founded model `I`
of `D` expanding `I₀` such that `P₀^I = R`. -/
def GIDDefinable {L₀ : Language.{0, 0}} {M : Type w} (I₀ : L₀.Structure M) (R : M → Prop) :
    Prop :=
  ∃ (L : Language.{0, 0}) (ι : L₀ →ᴸ L) (_ : ∀ n, L.Functions n ≃ L₀.Functions n)
    (_ : ∀ {n} {a b : L₀.Relations n}, ι.onRelation a = ι.onRelation b → a = b)
    (D : GID L) (P₀ : L.Relations 1),
      (∀ q : RelSym L₀, (⟨q.1, ι.onRelation q.2⟩ : RelSym L) ∉ D.definedPreds) ∧
      (∀ p ∈ D.openPreds, ∃ q : RelSym L₀, (⟨q.1, ι.onRelation q.2⟩ : RelSym L) = p) ∧
      (⟨1, P₀⟩ : RelSym L) ∈ D.definedPreds ∧
      ∃ I : L.Structure M, reductStructure ι I = I₀ ∧ D.Models I ∧
        ∀ x, I.RelMap P₀ ![x] ↔ R x

theorem gidDefinable_iff {L₀ : Language.{0, 0}} {M : Type w} (I₀ : L₀.Structure M) (R : M → Prop) :
    GIDDefinable I₀ R ↔
      ∃ (L : Language.{0, 0}) (ι : L₀ →ᴸ L) (_ : ∀ n, L.Functions n ≃ L₀.Functions n)
        (_ : ∀ {n} {a b : L₀.Relations n}, ι.onRelation a = ι.onRelation b → a = b)
        (D : GID L) (P₀ : L.Relations 1),
          (∀ q : RelSym L₀, (⟨q.1, ι.onRelation q.2⟩ : RelSym L) ∉ D.definedPreds) ∧
          (∀ p ∈ D.openPreds, ∃ q : RelSym L₀, (⟨q.1, ι.onRelation q.2⟩ : RelSym L) = p) ∧
          (⟨1, P₀⟩ : RelSym L) ∈ D.definedPreds ∧
          ∃ I : L.Structure M, reductStructure ι I = I₀ ∧ D.Models I ∧
            ∀ x, I.RelMap P₀ ![x] ↔ R x :=
  Iff.rfl

/-- A unary relation `R : M → Prop` on a structure `I₀ : L₀.Structure M` is **FD-definable**
(definable by a single fixpoint definition in FO(FD)) if there exists an expansion `L` of `L₀`,
a well-formed fixpoint definition `F` over `L` whose defined predicates are disjoint from `L₀`
and whose open predicates lie in `L₀`, a defined unary predicate `P₀ ∈ def(F)`, and a model
`I` of `F` expanding `I₀` such that `P₀^I = R`. -/
def FDDefinable {L₀ : Language.{0, 0}} {M : Type w} (I₀ : L₀.Structure M) (R : M → Prop) :
    Prop :=
  ∃ (L : Language.{0, 0}) (ι : L₀ →ᴸ L) (_ : ∀ n, L.Functions n ≃ L₀.Functions n)
    (_ : ∀ {n} {a b : L₀.Relations n}, ι.onRelation a = ι.onRelation b → a = b)
    (F : FixpointDef L) (P₀ : L.Relations 1),
      F.WellFormed ∧
      (∀ q : RelSym L₀, (⟨q.1, ι.onRelation q.2⟩ : RelSym L) ∉ F.definedPreds) ∧
      (∀ p ∈ F.openPreds, ∃ q : RelSym L₀, (⟨q.1, ι.onRelation q.2⟩ : RelSym L) = p) ∧
      (⟨1, P₀⟩ : RelSym L) ∈ F.definedPreds ∧
      ∃ I : L.Structure M, reductStructure ι I = I₀ ∧ F.Models I ∧
        ∀ x, I.RelMap P₀ ![x] ↔ R x

theorem fdDefinable_iff {L₀ : Language.{0, 0}} {M : Type w} (I₀ : L₀.Structure M) (R : M → Prop) :
    FDDefinable I₀ R ↔
      ∃ (L : Language.{0, 0}) (ι : L₀ →ᴸ L) (_ : ∀ n, L.Functions n ≃ L₀.Functions n)
        (_ : ∀ {n} {a b : L₀.Relations n}, ι.onRelation a = ι.onRelation b → a = b)
        (F : FixpointDef L) (P₀ : L.Relations 1),
          F.WellFormed ∧
          (∀ q : RelSym L₀, (⟨q.1, ι.onRelation q.2⟩ : RelSym L) ∉ F.definedPreds) ∧
          (∀ p ∈ F.openPreds, ∃ q : RelSym L₀, (⟨q.1, ι.onRelation q.2⟩ : RelSym L) = p) ∧
          (⟨1, P₀⟩ : RelSym L) ∈ F.definedPreds ∧
          ∃ I : L.Structure M, reductStructure ι I = I₀ ∧ F.Models I ∧
            ∀ x, I.RelMap P₀ ![x] ↔ R x :=
  Iff.rfl

/-- Every GID-definable relation on any structure `I₀` is FD-definable (first half of
Corollary 3.6, `main.tex:292-294`). -/
theorem gidDefinable_imp_fdDefinable {L₀ : Language.{0, 0}} {M : Type w}
    (I₀ : L₀.Structure M) (R : M → Prop) :
    GIDDefinable I₀ R → FDDefinable I₀ R := by
  rintro ⟨L, ι, hfun, hinj, D, P₀, hdisj, hopen, hP₀, I, hred, hMD, hR⟩
  let D' := D.normalizeHeads
  have hdefEq : D'.definedPreds = D.definedPreds := D.normalizeHeads_definedPreds
  have hP₀' : (⟨1, P₀⟩ : RelSym L) ∈ D'.definedPreds := hdefEq.symm ▸ hP₀
  have hMD' : D'.Models I := (D.normalizeHeads_models_iff I).mpr hMD
  let ι' : L₀ →ᴸ extendNeg L D'.definedPreds := (extendNegEmb L D'.definedPreds).comp ι
  refine ⟨extendNeg L D'.definedPreds, ι', hfun, ?_, D'.toFD, Sum.inl P₀,
    D'.toFD_wellFormed, ?_, ?_, ?_, ?_⟩
  · intro n a b hab
    exact hinj (Sum.inl.inj hab)
  · intro q hmem
    rcases (GID.toFD_definedPreds_iff D' _).mp hmem with ⟨q', hq', he | he⟩
    · have hqq : (⟨q.1, ι.onRelation q.2⟩ : RelSym L) = q' := by
        rcases q with ⟨n₁, R₁⟩; rcases q' with ⟨n₂, R₂⟩
        simp only [ι', LHom.comp_onRelation, Sigma.mk.injEq] at he
        rcases he with ⟨rfl, hheq⟩
        exact congrArg (Sigma.mk n₁) (Sum.inl.inj (eq_of_heq hheq))
      exact hdisj q (hdefEq ▸ hqq ▸ hq')
    · rcases q with ⟨n₁, R₁⟩; rcases q' with ⟨n₂, R₂⟩
      cases he
  · intro p hp
    rcases D'.toFD_openPreds_subset p hp with ⟨q, hqOpen, rfl⟩
    have hocc_bigSup : ∀ {α : Type} (φs : List (L.Formula α)) (r : RelSym L),
        OccursRel (bigSupFormula φs) r → ∃ φ ∈ φs, OccursRel φ r := by
      intro α φs r
      induction φs with
      | nil => intro h; rw [bigSupFormula, occursRel_iff] at h; simp at h
      | cons φ φs ih =>
        intro h
        rw [bigSupFormula, occursRel_iff, occursWithPol_sup, occursWithPol_sup] at h
        rcases h with (h1 | h2) | (h1 | h2)
        · exact ⟨φ, List.mem_cons_self .., (occursRel_iff ..).mpr (Or.inl h1)⟩
        · rcases ih ((occursRel_iff ..).mpr (Or.inl h2)) with ⟨ψ, hψ, hr⟩
          exact ⟨ψ, List.mem_cons_of_mem _ hψ, hr⟩
        · exact ⟨φ, List.mem_cons_self .., (occursRel_iff ..).mpr (Or.inr h1)⟩
        · rcases ih ((occursRel_iff ..).mpr (Or.inr h2)) with ⟨ψ, hψ, hr⟩
          exact ⟨ψ, List.mem_cons_of_mem _ hψ, hr⟩
    have hqOpenD : q ∈ D.openPreds := by
      classical
      rw [GID.mem_openPreds_iff] at hqOpen ⊢
      refine ⟨?_, fun hqd ↦ hqOpen.2 (hdefEq.symm ▸ hqd)⟩
      rw [GID.occursPred_iff] at hqOpen ⊢
      rcases hqOpen.1 with ⟨r, hr, rfl | hbody⟩
      · exact False.elim (hqOpen.2 ((GID.mem_definedPreds_iff ..).mpr ⟨r, hr, rfl⟩))
      · unfold D' GID.normalizeHeads at hr
        simp only [List.mem_map, List.mem_dedup] at hr
        rcases hr with ⟨⟨m, Q⟩, _, rfl⟩
        dsimp only at hbody
        rcases hocc_bigSup _ q hbody with ⟨φ, hφ, hqφ⟩
        simp only [List.mem_filterMap] at hφ
        rcases hφ with ⟨⟨ar, hd, bd⟩, hr₀, hopt⟩
        dsimp only at hopt
        by_cases h1 : ar = m
        · rw [dite_eq_left_of_eq_true (eq_true h1)] at hopt
          by_cases h2 : h1 ▸ hd = Q
          · simp only [h2, ↓reduceIte, Option.some.injEq] at hopt
            subst hopt
            subst h1
            exact ⟨⟨ar, hd, bd⟩, hr₀, Or.inr hqφ⟩
          · simp only [h2, ↓reduceIte, reduceCtorEq] at hopt
        · rw [dite_eq_right_of_eq_false (eq_false h1)] at hopt; cases hopt
    rcases hopen q hqOpenD with ⟨q₀, hq₀⟩
    refine ⟨q₀, ?_⟩
    cases hq₀
    rfl
  · exact (GID.toFD_definedPreds_iff D' _).mpr ⟨⟨1, P₀⟩, hP₀', Or.inl rfl⟩
  · let res := GID.theorem_3_5_repaired_bijection D' D.normalizeHeads_hasUniqueHeads ⟨I, hMD'⟩
    refine ⟨res.1, ?_, ((FOFDTheory.models_iff ..).mp res.2).2 D'.toFD (Set.mem_singleton _), ?_⟩
    · have hspec : reductStructure (extendNegEmb L D'.definedPreds) res.1 = I :=
        (GID.theorem_3_5_repaired_bijection_spec D'
          D.normalizeHeads_hasUniqueHeads ⟨I, hMD'⟩).1
      apply structure_ext
      · intro n f xs
        rw [reductStructure_funMap, ← hred, ← hspec, reductStructure_funMap,
          reductStructure_funMap]
        rfl
      · intro n R xs
        rw [reductStructure_relMap, ← hred, ← hspec, reductStructure_relMap,
          reductStructure_relMap]
        rfl
    · intro x
      have hspec : reductStructure (extendNegEmb L D'.definedPreds) res.1 = I :=
        (GID.theorem_3_5_repaired_bijection_spec D'
          D.normalizeHeads_hasUniqueHeads ⟨I, hMD'⟩).1
      have hrel : res.1.RelMap (Sum.inl P₀) ![x] ↔ I.RelMap P₀ ![x] := by
        rw [← hspec, reductStructure_relMap]
      exact hrel.trans (hR x)

end Papers.arxiv_1007_3819
