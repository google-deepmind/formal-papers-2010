module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ahmad M. A. Alghamdi and Francesco G. Russo, "A generalization of the probability that the
commutator of two group elements is equal to a given element", arXiv:1004.0934 (v5),
https://arxiv.org/abs/1004.0934. Original paper copyright (c) 2010 Ahmad M. A. Alghamdi and
Francesco G. Russo, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_1004_0934.Defs
public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
import PaperLib.RepresentationTheory.CharacterTable.RationalCharacter
import TauCeti.RepresentationTheory.CharacterTable.CentralCharacter
import TauCeti.RepresentationTheory.Induction.Clifford.Dimension

/-!
# Character-Theoretic Commutator Probability Formulas (`arXiv:1004.0934v5`)

Character-theoretic and representation-theoretic formulas for target-element commutativity counts
`commutatorSolutionCount` and probabilities `relCommProbAt` from Alghamdi and Russo,
*A generalization of the probability that the commutator of two group elements is equal to a given
element* (`arXiv:1004.0934v5`), inside `namespace Papers.«arxiv-1004.0934»`.

## Main declarations

- **Schur trace identities**: `sum_character_commutator`, `sum_character_commutator_inv`,
  `sum_irreducibleCharacter_commutator`, `sum_irreducibleCharacter_commutator_inv`.
- **Commutator-twist class functions & Clifford realizability**:
  `commutatorSolutionCount_conj`, `commutatorSolutionCount_mem_classFunction`,
  `commutatorSolutionCountClassFunction`, `commTwistCount`, `commTwistCountClassFunction`,
  `exists_fdRep_character_eq_commTwistCount`.
- **Character formulas & genuine-character realizations**:
  `commutatorSolutionCount_one_one_top_eq_sum_centralizer`,
  `commutatorSolutionCount_one_one_top_eq_sum_centralizer_conjClasses`,
  `commutatorSolutionCount_one_one_top_eq_sum_characterPairing`,
  `relCommProbAt_one_one_top_eq_div`, `relCommProbAt_one_one_top_eq_sum_characterPairing`,
  `commutatorSolutionCount_one_one_top_top_eq_sum`, `relCommProbAt_one_one_top_top_eq_sum`,
  `relCommProbAt_one_top_top_eq_card_irreducibleCharacters_div`,
  `exists_nat_card_mul_characterPairing_res_div`,
  `exists_fdRep_character_eq_commutatorSolutionCount_one_one`,
  `exists_fdRep_character_eq_commutatorSolutionCount`,
  `exists_fdRep_character_eq_commutatorSolutionCount_top_top`.
- **Frobenius reciprocity, Isaacs's bound & index bounds**:
  `characterPairing_ofFDRep_indFDRep_eq`, `characterPairing_ofFDRep_indFDRep_resFDRep`,
  `characterPairing_res_re_le_index_mul`, `characterPairing_res_eq_index_mul_iff`,
  `characterPairing_ofFDRep_indFDRep_resFDRep_re_le`,
  `characterPairing_ofFDRep_indFDRep_resFDRep_eq_iff`,
  `characterPairing_res_irreducibleRepresentation_re_le`,
  `characterPairing_res_irreducibleRepresentation_eq_index_iff`,
  `relCommProbAt_one_one_top_le_index_mul`, `relCommProbAt_one_one_top_le_index_mul_commProb`,
  `relCommProbAt_one_one_top_eq_index_mul_iff`, `relCommProbAt_one_one_one_top_eq_index_mul_iff`,
  `forall_irreducibleCharacter_eq_zero_of_notMem_iff`,
  `relCommProbAt_one_one_one_top_eq_index_mul_iff_forall_irreducibleCharacter_eq_zero`.
- **Witnesses**: `forall_irreducibleCharacter_notMem_top_three`,
  `relCommProbAt_r_one_one_top_three_ne_index_mul`,
  `commutatorSolutionCount_swap_not_mem_classFunction`,
  `not_exists_fdRep_character_eq_commutatorSolutionCount_swap`.

## Source correspondence (`main.tex`, `arXiv:1004.0934v5`)

- Line 106, Eqs. (1.4)–(1.5): `commutatorSolutionCount_one_one_top_top_eq_sum`,
  `exists_fdRep_character_eq_commutatorSolutionCount_top_top`,
  `relCommProbAt_one_one_top_top_eq_sum`,
  `relCommProbAt_one_top_top_eq_card_irreducibleCharacters_div`.
- Eqs. (1.8), (2.9), (2.10), lines 328, 338–341:
  `commutatorSolutionCount_one_one_top_eq_sum_centralizer`,
  `commutatorSolutionCount_one_one_top_eq_sum_centralizer_conjClasses`,
  `commutatorSolutionCount_one_one_top_eq_sum_characterPairing`,
  `relCommProbAt_one_one_top_eq_div`, `relCommProbAt_one_one_top_eq_sum_characterPairing`,
  `exists_nat_card_mul_characterPairing_res_div`,
  `exists_fdRep_character_eq_commutatorSolutionCount_one_one`.
- Lines 265–289 (Frobenius & Isaacs Lemma 2.29): `characterPairing_ofFDRep_indFDRep_eq`,
  `characterPairing_ofFDRep_indFDRep_resFDRep`, `characterPairing_res_re_le_index_mul`,
  `characterPairing_res_eq_index_mul_iff`, `characterPairing_ofFDRep_indFDRep_resFDRep_re_le`,
  `characterPairing_ofFDRep_indFDRep_resFDRep_eq_iff`,
  `characterPairing_res_irreducibleRepresentation_re_le`,
  `characterPairing_res_irreducibleRepresentation_eq_index_iff`.
- Corollary 2.11 (lines 291–294): `relCommProbAt_one_one_top_le_index_mul`,
  `relCommProbAt_one_one_top_le_index_mul_commProb`, `relCommProbAt_one_one_top_eq_index_mul_iff`,
  `relCommProbAt_one_one_one_top_eq_index_mul_iff`,
  `forall_irreducibleCharacter_eq_zero_of_notMem_iff`,
  `relCommProbAt_one_one_one_top_eq_index_mul_iff_forall_irreducibleCharacter_eq_zero`,
  `forall_irreducibleCharacter_notMem_top_three`, `relCommProbAt_r_one_one_top_three_ne_index_mul`.
- Remark 2.12 (line 361): `exists_fdRep_character_eq_commutatorSolutionCount`,
  `commutatorSolutionCount_swap_not_mem_classFunction`,
  `not_exists_fdRep_character_eq_commutatorSolutionCount_swap`.

## Formalization notes

- Corollary 2.11 (lines 291–294) states `\mathrm{p}_g^{(1,1)}(H, G) = |G : H|\,\mathrm{p}_1(G)`
  iff all characters vanish on `G \setminus H` (equivalent to `H = \top`). The inequality holds
  unconditionally, and at `g = 1` equality holds iff `H = \top` (equivalently, all irreducible
  characters vanish off `H`), whereas for general `g ∈ G` equality holds iff `H = \top ∧ g = 1`;
  `DihedralGroup 3` with `H = \top` and `g = DihedralGroup.r 1 ∈ [G, G]` violates equality despite
  vanishing off `H`.
- Remark 2.12 notes numerical evidence that `\zeta^{(n,m)}(g)` is a genuine character of `G` when
  `H ◁ G` and `K = G`; this holds unconditionally for all `n` and `m ≥ 1` via Clifford's theorem on
  `H ◁ G` and character-degree divisibility, whereas dropping `[H.Normal]` breaks class-function
  invariance on `Equiv.Perm (Fin 4)` with `H = Subgroup.zpowers (Equiv.swap 0 1)`.
-/

public section

namespace Papers.arxiv_1004_0934
open Group

open scoped BigOperators MonoidAlgebra commutatorElement CategoryTheory.MonoidalCategory

/-! ### Schur central-sum commutator trace identities -/

open TauCeti

section SchurTrace

variable {G : Type*} [Group G]

private lemma sum_conj_mem_center [Fintype G] (z : G) :
    ∑ y : G, MonoidAlgebra.of ℂ G (y * z * y⁻¹) ∈
      Subalgebra.center ℂ (MonoidAlgebra ℂ G) := by
  classical
  rw [Subalgebra.mem_center_iff]
  intro a; induction a using MonoidAlgebra.induction_on with
  | of g =>
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun y ↦ ?_
      simp only [Equiv.coe_mulLeft, ← (MonoidAlgebra.of ℂ G).map_mul]; congr 1; group
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | smul r x hx => rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hx]

private lemma sum_representation_conj_eq_smul [Fintype G] {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : _root_.Representation ℂ G V) [ρ.IsIrreducible]
    (z : G) :
    ∑ y : G, ρ (y * z * y⁻¹) =
      ((Nat.card G : ℂ) * ρ.character z / (Module.finrank ℂ V : ℂ)) • LinearMap.id := by
  classical
  let s : Subalgebra.center ℂ (MonoidAlgebra ℂ G) := ⟨_, sum_conj_mem_center z⟩
  have has : ρ.asAlgebraHom (s : MonoidAlgebra ℂ G) = ∑ y : G, ρ (y * z * y⁻¹) := by
    simp only [s, map_sum, _root_.Representation.asAlgebraHom_of]
  have htr_lhs : LinearMap.trace ℂ V (∑ y : G, ρ (y * z * y⁻¹)) =
      (Nat.card G : ℂ) * ρ.character z := by
    rw [map_sum]
    have hconst : ∀ y : G, LinearMap.trace ℂ V (ρ (y * z * y⁻¹)) = ρ.character z := fun y ↦
      ρ.char_conj z y
    simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  have hdim_ne : (Module.finrank ℂ V : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (_root_.Representation.IsIrreducible.finrank_pos ‹_›).ne'
  have hc : TauCeti.Representation.centralCharacter ρ s =
      (Nat.card G : ℂ) * ρ.character z / (Module.finrank ℂ V : ℂ) := by
    rw [eq_div_iff hdim_ne, ← TauCeti.Representation.trace_asAlgebraHom_center ρ s, has, htr_lhs]
  rw [← has, TauCeti.Representation.asAlgebraHom_center ρ s, hc]

/-- For any finite-dimensional irreducible complex representation `ρ` of a finite group `G`,
summing `ρ.character ⁅x, y⁆` over `y : G` yields
`(Nat.card G : ℂ) * ρ.character x * ρ.character x⁻¹ / (Module.finrank ℂ V : ℂ)`. -/
theorem sum_character_commutator [Fintype G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : _root_.Representation ℂ G V) [ρ.IsIrreducible] (x : G) :
    ∑ y : G, ρ.character ⁅x, y⁆ =
      (Nat.card G : ℂ) * ρ.character x * ρ.character x⁻¹ / (Module.finrank ℂ V : ℂ) := by
  have hsum : ∑ y : G, ρ ⁅x, y⁆ =
      ((Nat.card G : ℂ) * ρ.character x⁻¹ / (Module.finrank ℂ V : ℂ)) • ρ x := by
    calc ∑ y : G, ρ ⁅x, y⁆
        = ∑ y : G, ρ x * ρ (y * x⁻¹ * y⁻¹) := Finset.sum_congr rfl fun y _ ↦ by
            rw [← map_mul, commutatorElement_def]; congr 1; group
      _ = ρ x ∘ₗ ∑ y : G, ρ (y * x⁻¹ * y⁻¹) := by rw [← Module.End.mul_eq_comp, Finset.mul_sum]
      _ = ((Nat.card G : ℂ) * ρ.character x⁻¹ / (Module.finrank ℂ V : ℂ)) • ρ x := by
          rw [sum_representation_conj_eq_smul ρ x⁻¹, LinearMap.comp_smul, LinearMap.comp_id]
  calc ∑ y : G, ρ.character ⁅x, y⁆
      = LinearMap.trace ℂ V (∑ y : G, ρ ⁅x, y⁆) := (map_sum _ _ _).symm
    _ = (Nat.card G : ℂ) * ρ.character x * ρ.character x⁻¹ / (Module.finrank ℂ V : ℂ) := by
        rw [hsum, map_smul, smul_eq_mul]; change _ * ρ.character x = _; ring

/-- For any finite-dimensional irreducible complex representation `ρ` of a finite group `G`,
summing `ρ.character ⁅x, y⁆⁻¹` over `y : G` yields
`(Nat.card G : ℂ) * ρ.character x * ρ.character x⁻¹ / (Module.finrank ℂ V : ℂ)`. -/
theorem sum_character_commutator_inv [Fintype G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : _root_.Representation ℂ G V) [ρ.IsIrreducible] (x : G) :
    ∑ y : G, ρ.character ⁅x, y⁆⁻¹ =
      (Nat.card G : ℂ) * ρ.character x * ρ.character x⁻¹ / (Module.finrank ℂ V : ℂ) := by
  have hsum : ∑ y : G, ρ ⁅x, y⁆⁻¹ =
      ((Nat.card G : ℂ) * ρ.character x / (Module.finrank ℂ V : ℂ)) • ρ x⁻¹ := by
    calc ∑ y : G, ρ ⁅x, y⁆⁻¹
        = ∑ y : G, ρ (y * x * y⁻¹) * ρ x⁻¹ := Finset.sum_congr rfl fun y _ ↦ by
            rw [← map_mul, commutatorElement_def]; congr 1; group
      _ = (∑ y : G, ρ (y * x * y⁻¹)) ∘ₗ ρ x⁻¹ := by rw [← Module.End.mul_eq_comp, Finset.sum_mul]
      _ = ((Nat.card G : ℂ) * ρ.character x / (Module.finrank ℂ V : ℂ)) • ρ x⁻¹ := by
          rw [sum_representation_conj_eq_smul ρ x, LinearMap.smul_comp, LinearMap.id_comp]
  calc ∑ y : G, ρ.character ⁅x, y⁆⁻¹
      = LinearMap.trace ℂ V (∑ y : G, ρ ⁅x, y⁆⁻¹) := (map_sum _ _ _).symm
    _ = (Nat.card G : ℂ) * ρ.character x * ρ.character x⁻¹ / (Module.finrank ℂ V : ℂ) := by
        rw [hsum, map_smul, smul_eq_mul]; change _ * ρ.character x⁻¹ = _; ring

/-- Trace sum of the `i`-th irreducible complex character over all commutators `⁅x, y⁆` (`y : G`).
-/
theorem sum_irreducibleCharacter_commutator [Fintype G]
    (i : Fin (Nat.card (ConjClasses G))) (x : G) :
    ∑ y : G, irreducibleCharacter ℂ i ⁅x, y⁆ =
      (Nat.card G : ℂ) * irreducibleCharacter ℂ i x * irreducibleCharacter ℂ i x⁻¹ /
        (characterDegree ℂ i : ℂ) := by
  simpa only [character_irreducibleRepresentation, Module.finrank_fin_fun] using
    sum_character_commutator (irreducibleRepresentation ℂ (G := G) i) x

/-- Trace sum of the `i`-th irreducible complex character over all inverse commutators `⁅x, y⁆⁻¹`
(`y : G`). -/
theorem sum_irreducibleCharacter_commutator_inv [Fintype G]
    (i : Fin (Nat.card (ConjClasses G))) (x : G) :
    ∑ y : G, irreducibleCharacter ℂ i ⁅x, y⁆⁻¹ =
      (Nat.card G : ℂ) * irreducibleCharacter ℂ i x * irreducibleCharacter ℂ i x⁻¹ /
        (characterDegree ℂ i : ℂ) := by
  simpa only [character_irreducibleRepresentation, Module.finrank_fin_fun] using
    sum_character_commutator_inv (irreducibleRepresentation ℂ (G := G) i) x

end SchurTrace

/-! ### Normal-subgroup commutator-twist class functions and Clifford realizability -/

section ClassFunctions

variable {G : Type*} [Group G]

/-- When `H` is normal in `G`, `commutatorSolutionCount g n m H ⊤` is invariant under conjugating
`g` by any `c : G`. -/
theorem commutatorSolutionCount_conj {H : Subgroup G} [H.Normal] (n m : ℕ) (g c : G) :
    commutatorSolutionCount (c * g * c⁻¹) n m H ⊤ = commutatorSolutionCount g n m H ⊤ := by
  let φ : G ≃* G := MulAut.conj c
  have hH : H.map (φ : G →* G) = H := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨c⁻¹ * x * c, ‹H.Normal›.conj_mem' x hx c, by
      change c * (c⁻¹ * x * c) * c⁻¹ = x; group⟩⟩
    rintro ⟨y, hy, rfl⟩; exact ‹H.Normal›.conj_mem y hy c
  have htop : (⊤ : Subgroup G).map (φ : G →* G) = ⊤ :=
    Subgroup.map_top_of_surjective _ φ.surjective
  have he := commutatorSolutionCount_congr φ g n m H ⊤; rw [hH, htop] at he; exact he

/-- Class-function invariance of `commutatorSolutionCount g n m H ⊤` when `H` is normal in `G`. -/
theorem commutatorSolutionCount_mem_classFunction {H : Subgroup G} [H.Normal] (n m : ℕ) :
    (fun g : G ↦ (commutatorSolutionCount g n m H ⊤ : ℂ)) ∈ TauCeti.ClassFunction ℂ G :=
  TauCeti.ClassFunction.mem_iff.mpr fun g c ↦
    congrArg Nat.cast (commutatorSolutionCount_conj n m g c)

/-- Target-element commutator solution count as a `TauCeti.ClassFunction ℂ G` (`H.Normal`). -/
@[expose]
noncomputable def commutatorSolutionCountClassFunction (n m : ℕ) (H : Subgroup G) [H.Normal] :
    TauCeti.ClassFunction ℂ G :=
  ⟨fun g ↦ (commutatorSolutionCount g n m H ⊤ : ℂ), commutatorSolutionCount_mem_classFunction n m⟩

/-- Definitional unfolding of `commutatorSolutionCountClassFunction`. -/
theorem commutatorSolutionCountClassFunction_def (n m : ℕ) (H : Subgroup G) [H.Normal] :
    commutatorSolutionCountClassFunction n m H =
      ⟨fun g ↦ (commutatorSolutionCount g n m H ⊤ : ℂ),
        commutatorSolutionCount_mem_classFunction n m⟩ := rfl

/-- Pointwise evaluation of `commutatorSolutionCountClassFunction`. -/
@[simp]
theorem commutatorSolutionCountClassFunction_apply (n m : ℕ) (H : Subgroup G) [H.Normal] (g : G) :
    (commutatorSolutionCountClassFunction n m H).1 g =
      (commutatorSolutionCount g n m H ⊤ : ℂ) := rfl

/-- Commutator-twist count: `∑ᶠ h : H, φ h * Nat.card {y : G // ⁅(h : G), y⁆ = g}`. -/
@[expose]
noncomputable def commTwistCount (H : Subgroup G) (φ : H → ℕ) (g : G) : ℕ :=
  ∑ᶠ h : H, φ h * Nat.card {y : G // ⁅(h : G), y⁆ = g}

/-- Definitional unfolding of `commTwistCount`. -/
theorem commTwistCount_def (H : Subgroup G) (φ : H → ℕ) (g : G) :
    commTwistCount H φ g = ∑ᶠ h : H, φ h * Nat.card {y : G // ⁅(h : G), y⁆ = g} := rfl

private lemma commTwistCount_eq_sum (H : Subgroup G) [Fintype H] (φ : H → ℕ) (g : G) :
    commTwistCount H φ g = ∑ h : H, φ h * Nat.card {y : G // ⁅(h : G), y⁆ = g} := by
  rw [commTwistCount_def, finsum_eq_sum_of_fintype]

/-- Conjugacy invariance of `commTwistCount H φ` when `H` is normal and `φ` is `G`-invariant. -/
theorem commTwistCount_conj [Finite G] {H : Subgroup G} [H.Normal] (φ : H → ℕ)
    (hφ : ∀ (c : G) (h : H), φ (MulAut.conjNormal c h) = φ h) (g c : G) :
    commTwistCount H φ (c * g * c⁻¹) = commTwistCount H φ g := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  rw [commTwistCount_eq_sum, commTwistCount_eq_sum]
  refine (Fintype.sum_equiv (MulAut.conjNormal (H := H) c).toEquiv _ _ fun h ↦ ?_).symm
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, hφ c h]; congr 1
  refine Nat.card_congr
    { toFun := fun y ↦ ⟨c * y.1 * c⁻¹, by
        have hm : ⁅(MulAut.conjNormal c h : G), c * y.1 * c⁻¹⁆ = c * ⁅(h : G), y.1⁆ * c⁻¹ := by
          simp only [MulAut.conjNormal_apply, commutatorElement_def]; group
        rw [hm, y.2]⟩
      invFun := fun y ↦ ⟨c⁻¹ * y.1 * c, by
        have hm : ⁅(h : G), c⁻¹ * y.1 * c⁆ = c⁻¹ * ⁅(MulAut.conjNormal c h : G), y.1⁆ * c := by
          simp only [MulAut.conjNormal_apply, commutatorElement_def]; group
        rw [hm, y.2]; group⟩
      left_inv := fun y ↦ Subtype.ext (by group), right_inv := fun y ↦ Subtype.ext (by group) }

/-- Complexified `commTwistCount` packaged as a `TauCeti.ClassFunction ℂ G`. -/
@[expose]
noncomputable def commTwistCountClassFunction [Finite G] (H : Subgroup G) [H.Normal]
    (φ : H → ℕ) (hφ : ∀ (c : G) (h : H), φ (MulAut.conjNormal c h) = φ h) :
    TauCeti.ClassFunction ℂ G :=
  ⟨fun g ↦ (commTwistCount H φ g : ℂ),
    TauCeti.ClassFunction.mem_iff.mpr fun g c ↦ congrArg Nat.cast (commTwistCount_conj φ hφ g c)⟩

/-- Definitional unfolding of `commTwistCountClassFunction`. -/
theorem commTwistCountClassFunction_def [Finite G] (H : Subgroup G) [H.Normal]
    (φ : H → ℕ) (hφ : ∀ (c : G) (h : H), φ (MulAut.conjNormal c h) = φ h) :
    commTwistCountClassFunction H φ hφ =
      ⟨fun g ↦ (commTwistCount H φ g : ℂ),
        TauCeti.ClassFunction.mem_iff.mpr fun g c ↦
          congrArg Nat.cast (commTwistCount_conj φ hφ g c)⟩ := rfl

/-- Pointwise evaluation of `commTwistCountClassFunction`. -/
@[simp]
theorem commTwistCountClassFunction_apply [Finite G] (H : Subgroup G) [H.Normal]
    (φ : H → ℕ) (hφ : ∀ (c : G) (h : H), φ (MulAut.conjNormal c h) = φ h) (g : G) :
    (commTwistCountClassFunction H φ hφ).1 g = (commTwistCount H φ g : ℂ) := rfl

/-- Pairing the `i`-th irreducible character of `G` with `commTwistCountClassFunction`. -/
theorem characterPairing_commTwistCountClassFunction [Fintype G]
    {H : Subgroup G} [H.Normal] [Fintype H] (φ : H → ℕ)
    (hφ : ∀ (c : G) (h : H), φ (MulAut.conjNormal c h) = φ h)
    (i : Fin (Nat.card (ConjClasses G))) :
    TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation ℂ (G := G) i))
        (commTwistCountClassFunction H φ hφ) =
      (∑ h : H, (φ h : ℂ) * TauCeti.irreducibleCharacter ℂ i (h : G) *
          TauCeti.irreducibleCharacter ℂ i (h : G)⁻¹) /
        (TauCeti.characterDegree ℂ i : ℂ) := by
  classical
  have hsum_y : ∀ h : H,
      ∑ g : G, (Nat.card {y : G // ⁅(h : G), y⁆ = g} : ℂ) *
          TauCeti.irreducibleCharacter ℂ i g⁻¹ =
        ∑ y : G, TauCeti.irreducibleCharacter ℂ i ⁅(h : G), y⁆⁻¹ := fun h ↦ by
    have hterm : ∀ g : G, (Nat.card {y : G // ⁅(h : G), y⁆ = g} : ℂ) *
          TauCeti.irreducibleCharacter ℂ i g⁻¹ =
        ∑ y : G, if ⁅(h : G), y⁆ = g then TauCeti.irreducibleCharacter ℂ i ⁅(h : G), y⁆⁻¹
          else 0 := fun g ↦ by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ ↦ by by_cases hy : ⁅(h : G), y⁆ = g <;> simp [hy]
    simp_rw [hterm]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ by simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hG_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [TauCeti.ClassFunction.characterPairing_symm, TauCeti.ClassFunction.characterPairing_apply]
  simp only [commTwistCountClassFunction_apply, TauCeti.ClassFunction.ofCharacter_apply,
    TauCeti.character_irreducibleRepresentation, commTwistCount_eq_sum, Nat.cast_sum, Nat.cast_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, hsum_y,
    sum_irreducibleCharacter_commutator_inv, ← mul_assoc, Finset.mul_sum]
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun h _ ↦ by field_simp

end ClassFunctions

open TauCeti

section CliffordRealization

private noncomputable def zeroFDRep (G : Type*) [Group G] : FDRep ℂ G :=
  FDRep.of (_root_.Representation.trivial ℂ G (Fin 0 → ℂ))

private noncomputable def nsmulFDRep {G : Type*} [Group G] : ℕ → FDRep ℂ G → FDRep ℂ G
  | 0, _ => zeroFDRep G
  | k + 1, A => A ⊞ nsmulFDRep k A

private theorem character_nsmulFDRep {G : Type*} [Group G] (m : ℕ) (A : FDRep ℂ G) :
    (nsmulFDRep m A).character = (m : ℂ) • A.character := by
  induction m with
  | zero =>
      ext g
      rw [nsmulFDRep, zeroFDRep, FDRep.character_of, _root_.Representation.char_trivial,
        Module.finrank_fin_fun]; simp
  | succ k ih =>
      rw [nsmulFDRep, FDRep.char_biprod, ih, Nat.cast_add, Nat.cast_one, add_smul, one_smul]; ring

private noncomputable def finSumFDRep {G : Type*} [Group G] :
    {r : ℕ} → (Fin r → FDRep ℂ G) → FDRep ℂ G
  | 0, _ => zeroFDRep G
  | _ + 1, F => F 0 ⊞ finSumFDRep (fun j ↦ F j.succ)

private theorem character_finSumFDRep {G : Type*} [Group G] :
    ∀ {r : ℕ} (F : Fin r → FDRep ℂ G),
      (finSumFDRep F).character = ∑ i : Fin r, (F i).character
  | 0, _ => by
      ext g
      rw [finSumFDRep, zeroFDRep, FDRep.character_of, _root_.Representation.char_trivial,
        Module.finrank_fin_fun]; simp
  | _ + 1, F => by
      rw [finSumFDRep, FDRep.char_biprod, character_finSumFDRep (fun j ↦ F j.succ),
        Fin.sum_univ_succ]

private lemma nonempty_iso_conjNormalFDRep_of_inertia_mem {G : Type*} [Group G]
    {H : Subgroup G} [H.Normal] (V : FDRep ℂ H) {a b : G} (hab : a⁻¹ * b ∈ inertia V) :
    Nonempty (conjNormalFDRep a V ≅ conjNormalFDRep b V) := by
  obtain ⟨i⟩ := mem_inertia_iff.mp hab
  have heq : conjNormalFDRep a (conjNormalFDRep (a⁻¹ * b) V) = conjNormalFDRep b V := by
    rw [← conjNormalFDRep_mul, mul_inv_cancel_left]
  exact ⟨((conjNormalFDRepFunctor a).mapIso i).symm ≪≫ CategoryTheory.eqToIso heq⟩

private lemma characterPairing_tensor_conjNormalFDRep_eq {G : Type*} [Group G]
    {H : Subgroup G} [H.Normal] [Fintype H] (U V : FDRep ℂ H) (φ : H → ℕ)
    (hU : ∀ h : H, U.character h = (φ h : ℂ))
    (hφ : ∀ (c : G) (h : H), φ (MulAut.conjNormal c h) = φ h) (a b : G) :
    ClassFunction.characterPairing (ClassFunction.ofFDRep (U ⊗ conjNormalFDRep a V))
        (ClassFunction.ofFDRep (conjNormalFDRep b V)) =
      ClassFunction.characterPairing (ClassFunction.ofFDRep (U ⊗ V))
        (ClassFunction.ofFDRep (conjNormalFDRep (a⁻¹ * b) V)) := by
  rw [ClassFunction.characterPairing_ofFDRep, ClassFunction.characterPairing_ofFDRep]; congr 1
  refine (Fintype.sum_equiv (MulAut.conjNormal (H := H) a).toEquiv _ _ fun h ↦ ?_).symm
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, FDRep.char_tensor, Pi.mul_apply,
    char_conjNormalFDRep, map_inv]
  have h1 : (MulAut.conjNormal a)⁻¹ ((MulAut.conjNormal a) h) = h :=
    (MulAut.conjNormal a).symm_apply_apply h
  have h2 : (MulAut.conjNormal b)⁻¹ ((MulAut.conjNormal a) h) =
      (MulAut.conjNormal (a⁻¹ * b))⁻¹ h :=
    Subtype.ext (by simp only [← map_inv, MulAut.conjNormal_apply]; group)
  rw [hU (MulAut.conjNormal a h), hφ a h, ← hU h, h1, h2]

private lemma simple_conjNormalFDRep {G : Type*} [Group G] {H : Subgroup G} [H.Normal]
    (g : G) (V : FDRep ℂ H) [CategoryTheory.Simple V] :
    CategoryTheory.Simple (conjNormalFDRep g V) := by
  have h := CategoryTheory.simple_obj (conjNormalFDRepEquiv (k := ℂ) (N := H) g).functor V
  rwa [conjNormalFDRepEquiv_functor] at h

private lemma clifford_res_expand {G : Type*} [Group G]
    {H : Subgroup G} [H.Normal] (W : FDRep ℂ G) [CategoryTheory.Simple W] :
    ∃ (V : FDRep ℂ H) (_ : CategoryTheory.Simple V) (inst : Fintype (G ⧸ inertia V)) (e : ℕ),
      e ≠ 0 ∧ Module.finrank ℂ W = e * (inertia V).index * Module.finrank ℂ V ∧
      ClassFunction.ofFDRep (Subgroup.resFDRep H W) =
        (e : ℂ) • ∑ q ∈ @Finset.univ (G ⧸ inertia V) inst,
          ClassFunction.ofFDRep (conjNormalFDRep (Quotient.out q) V) := by
  classical
  obtain ⟨V, hV, hfinite, e, he, ⟨iso⟩, hdim⟩ := W.clifford_restrict_finrank (N := H)
  let inst : Fintype (G ⧸ inertia V) := Fintype.ofFinite _
  refine ⟨V, hV, inst, e, he, hdim, ?_⟩
  ext h
  simp only [ClassFunction.ofFDRep_apply, Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, FDRep.char_iso iso, FDRep.character_cliffordSum,
    finsum_eq_sum_of_fintype]

private lemma clifford_res_tensor_pairing {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} [H.Normal] [Fintype H] (U : FDRep ℂ H) (φ : H → ℕ)
    (hU : ∀ h : H, U.character h = (φ h : ℂ))
    (hφ : ∀ (c : G) (h : H), φ (MulAut.conjNormal c h) = φ h)
    (W : FDRep ℂ G) [CategoryTheory.Simple W] :
    ∃ (V : FDRep ℂ H) (_ : CategoryTheory.Simple V) (e M : ℕ),
      e ≠ 0 ∧ Module.finrank ℂ W = e * (inertia V).index * Module.finrank ℂ V ∧
      ClassFunction.characterPairing (ClassFunction.ofFDRep (U ⊗ Subgroup.resFDRep H W))
          (ClassFunction.ofFDRep (Subgroup.resFDRep H W)) =
        (e : ℂ) ^ 2 * ((inertia V).index : ℂ) * (M : ℂ) := by
  classical
  obtain ⟨V, hV, inst, e, he, hdim, hRes⟩ := clifford_res_expand (H := H) W
  let _ : Fintype (G ⧸ inertia V) := inst
  let M : ℕ := ∑ q' : G ⧸ inertia V, Module.finrank ℂ (conjNormalFDRep (Quotient.out q') V ⟶ U ⊗ V)
  have hURes : ClassFunction.ofFDRep (U ⊗ Subgroup.resFDRep H W) =
      (e : ℂ) • ∑ q' : G ⧸ inertia V,
        ClassFunction.ofFDRep (U ⊗ conjNormalFDRep (Quotient.out q') V) := by
    ext h
    have hRes_h := congrFun (congrArg Subtype.val hRes) h
    rw [ClassFunction.ofFDRep_apply] at hRes_h
    rw [ClassFunction.ofFDRep_apply, FDRep.char_tensor, Pi.mul_apply, hRes_h]
    simp only [Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, ClassFunction.ofFDRep_apply, FDRep.char_tensor, Pi.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨V, hV, e, M, he, hdim, ?_⟩
  rw [hURes, hRes]
  simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  have hrow : ∀ q₁ : G ⧸ inertia V,
      ∑ q₂ : G ⧸ inertia V,
        ClassFunction.characterPairing
          (ClassFunction.ofFDRep (U ⊗ conjNormalFDRep (Quotient.out q₁) V))
          (ClassFunction.ofFDRep (conjNormalFDRep (Quotient.out q₂) V)) = (M : ℂ) := by
    intro q₁; let g := Quotient.out q₁
    have hterm : ∀ q₂ : G ⧸ inertia V,
        ClassFunction.characterPairing (ClassFunction.ofFDRep (U ⊗ conjNormalFDRep g V))
          (ClassFunction.ofFDRep (conjNormalFDRep (Quotient.out q₂) V)) =
        ClassFunction.characterPairing (ClassFunction.ofFDRep (U ⊗ V))
          (ClassFunction.ofFDRep (conjNormalFDRep (Quotient.out ((g⁻¹ : G) • q₂)) V)) := by
      intro q₂; rw [characterPairing_tensor_conjNormalFDRep_eq U V φ hU hφ]
      have hmem : (Quotient.out ((g⁻¹ : G) • q₂))⁻¹ * (g⁻¹ * Quotient.out q₂) ∈ inertia V := by
        rw [← QuotientGroup.eq, QuotientGroup.out_eq']
        exact congrArg ((g⁻¹ : G) • ·) (QuotientGroup.out_eq' q₂).symm
      obtain ⟨i_iso⟩ := nonempty_iso_conjNormalFDRep_of_inertia_mem V hmem
      rw [show ClassFunction.ofFDRep (conjNormalFDRep (g⁻¹ * Quotient.out q₂) V) =
          ClassFunction.ofFDRep (conjNormalFDRep (Quotient.out ((g⁻¹ : G) • q₂)) V) from by
        ext x; simp only [ClassFunction.ofFDRep_apply, FDRep.char_iso i_iso]]
    change ∑ q₂ : G ⧸ inertia V, ClassFunction.characterPairing
        (ClassFunction.ofFDRep (U ⊗ conjNormalFDRep g V))
        (ClassFunction.ofFDRep (conjNormalFDRep (Quotient.out q₂) V)) = (M : ℂ)
    simp_rw [hterm]
    rw [Fintype.sum_equiv (MulAction.toPerm (α := G) (β := G ⧸ inertia V) g⁻¹) _
      (fun q' ↦ ClassFunction.characterPairing (ClassFunction.ofFDRep (U ⊗ V))
        (ClassFunction.ofFDRep (conjNormalFDRep (Quotient.out q') V)))
      fun x ↦ congrArg (fun q' ↦ ClassFunction.characterPairing (ClassFunction.ofFDRep (U ⊗ V))
        (ClassFunction.ofFDRep (conjNormalFDRep (Quotient.out q') V)))
        (MulAction.toPerm_apply g⁻¹ x).symm]
    simp only [ClassFunction.characterPairing_ofFDRep_eq_finrank, M, Nat.cast_sum]
  simp_rw [← Finset.mul_sum]; rw [Finset.sum_comm]
  simp_rw [Finset.sum_congr rfl fun q₁ (_ : q₁ ∈ @Finset.univ (G ⧸ inertia V) inst) ↦ hrow q₁,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    ← Subgroup.index_eq_card]
  ring

private lemma clifford_res_pairing_self {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} [H.Normal] [Fintype H] (W : FDRep ℂ G) [CategoryTheory.Simple W] :
    ∃ (V : FDRep ℂ H) (_ : CategoryTheory.Simple V) (e : ℕ),
      e ≠ 0 ∧ Module.finrank ℂ W = e * (inertia V).index * Module.finrank ℂ V ∧
      ClassFunction.characterPairing (ClassFunction.ofFDRep (Subgroup.resFDRep H W))
          (ClassFunction.ofFDRep (Subgroup.resFDRep H W)) =
        (e : ℂ) ^ 2 * ((inertia V).index : ℂ) := by
  classical
  obtain ⟨V, hV, inst, e, he, hdim, hchar⟩ := clifford_res_expand (H := H) W
  let _ : Fintype (G ⧸ inertia V) := inst
  have hpairs : ∀ q₁ q₂ : G ⧸ inertia V,
      ClassFunction.characterPairing
          (ClassFunction.ofFDRep (conjNormalFDRep (Quotient.out q₁) V))
          (ClassFunction.ofFDRep (conjNormalFDRep (Quotient.out q₂) V)) =
        if q₁ = q₂ then 1 else 0 := fun q₁ q₂ ↦ by
    have hs1 := simple_conjNormalFDRep (Quotient.out q₁) V
    have hs2 := simple_conjNormalFDRep (Quotient.out q₂) V
    rw [ClassFunction.characterPairing_ofFDRep_orthonormal]
    refine if_congr ⟨fun ⟨i⟩ ↦ ?_, fun hq ↦ hq ▸ ⟨CategoryTheory.Iso.refl _⟩⟩ rfl rfl
    have hst : Quotient.out q₁ • CategoryTheory.toSkeleton V =
        Quotient.out q₂ • CategoryTheory.toSkeleton V := by
      rw [smul_toSkeleton, smul_toSkeleton]; exact CategoryTheory.congr_toSkeleton_of_iso i
    rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, QuotientGroup.eq,
      mem_inertia_iff, ← CategoryTheory.toSkeleton_eq_toSkeleton_iff, ← smul_toSkeleton,
      mul_smul, ← hst, inv_smul_smul]
  refine ⟨V, hV, e, he, hdim, ?_⟩
  rw [hchar]
  simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, hpairs,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, ← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
  ring

/-- **Clifford-twist character realizability**: if `H` is a normal subgroup of a finite group `G`,
and `φ : H → ℕ` is a `G`-conjugation-invariant genuine character of `H`, then `commTwistCount
H φ` is the character of a finite-dimensional complex representation of `G`. -/
theorem exists_fdRep_character_eq_commTwistCount {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) [H.Normal] (φ : H → ℕ) (U : FDRep ℂ H)
    (hU : ∀ h : H, U.character h = (φ h : ℂ))
    (hφ : ∀ (c : G) (h : H), φ (MulAut.conjNormal c h) = φ h) :
    ∃ W : FDRep ℂ G, ∀ g : G, W.character g = (commTwistCount H φ g : ℂ) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G; let _ : Fintype H := Fintype.ofFinite H
  have hcoeff : ∀ i : Fin (Nat.card (ConjClasses G)), ∃ m : ℕ,
      ClassFunction.characterPairing
          (ClassFunction.ofCharacter (irreducibleRepresentation ℂ (G := G) i))
          (commTwistCountClassFunction H φ hφ) = (m : ℂ) := by
    intro i
    let Wᵢ : FDRep ℂ G := FDRep.of (irreducibleRepresentation ℂ (G := G) i)
    have hW_irr : _root_.Representation.IsIrreducible Wᵢ.ρ := by
      change _root_.Representation.IsIrreducible (irreducibleRepresentation ℂ (G := G) i)
      infer_instance
    have hW_simple : CategoryTheory.Simple Wᵢ := FDRep.simple_of_isIrreducible Wᵢ
    obtain ⟨V, hV, e, M, he, hdim, hpair_H⟩ := clifford_res_tensor_pairing U φ hU hφ Wᵢ
    have hV_irr : _root_.Representation.IsIrreducible V.ρ := FDRep.isIrreducible_of_simple V
    let q : ℕ := Nat.card H / Module.finrank ℂ V
    have hcardH : Nat.card H = q * Module.finrank ℂ V :=
      (Nat.div_mul_cancel (FDRep.finrank_dvd_card V)).symm
    have hdeg_eq : characterDegree ℂ i = Module.finrank ℂ Wᵢ := (Module.finrank_fin_fun ℂ).symm
    have hnum_eq : ∑ h : H, (φ h : ℂ) * irreducibleCharacter ℂ i (h : G) *
          irreducibleCharacter ℂ i (h : G)⁻¹ =
        (Nat.card H : ℂ) * ClassFunction.characterPairing
          (ClassFunction.ofFDRep (U ⊗ Subgroup.resFDRep H Wᵢ))
          (ClassFunction.ofFDRep (Subgroup.resFDRep H Wᵢ)) := by
      have hH_ne : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      rw [ClassFunction.characterPairing_ofFDRep, ← mul_assoc, mul_inv_cancel₀ hH_ne, one_mul]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      simp only [FDRep.char_tensor, Pi.mul_apply, FDRep.character_actionRes, Subgroup.coe_subtype,
        Subgroup.coe_inv, hU h, Wᵢ, FDRep.character_of, character_irreducibleRepresentation]
    have he_ne : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr he
    have hind_ne : ((inertia V).index : ℂ) ≠ 0 := by
      have hpos : 0 < Module.finrank ℂ Wᵢ := by rw [← hdeg_eq]; exact characterDegree_pos ℂ i
      rw [hdim] at hpos; exact Nat.cast_ne_zero.mpr (by intro h0; simp [h0] at hpos)
    have hdimV_ne : (Module.finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hV_irr.finrank_pos.ne'
    refine ⟨e * q * M, ?_⟩
    rw [characterPairing_commTwistCountClassFunction, hnum_eq, hpair_H, hcardH, hdeg_eq, hdim]
    push_cast; field_simp
  choose m hm using hcoeff
  refine ⟨finSumFDRep (fun i ↦ nsmulFDRep (m i) (FDRep.of (irreducibleRepresentation ℂ i))),
    fun g ↦ ?_⟩
  have hfg := ClassFunction.apply_eq_sum_characterPairing_mul_character
    (irreducibleRepresentation ℂ (G := G)) (pairwise_isEmpty_equiv_irreducibleRepresentation ℂ)
    (by simp) (commTwistCountClassFunction H φ hφ) g
  rw [commTwistCountClassFunction_apply] at hfg
  rw [character_finSumFDRep, Finset.sum_apply, hfg]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [character_nsmulFDRep, Pi.smul_apply, smul_eq_mul, FDRep.character_of,
      character_irreducibleRepresentation, hm i]

end CliffordRealization

/-! ### Character formulas and genuine-character realizations for solution counts -/

section Formulas

variable {G : Type*} [Group G]

/-- Combinatorial centralizer-sum formula for `commutatorSolutionCount g 1 1 H ⊤` in a finite
group `G`, summed over `x ∈ H` with `g⁻¹ * (x : G) ∈ kConjClass ⊤ (x : G)`. -/
theorem commutatorSolutionCount_one_one_top_eq_sum_centralizer [Finite G]
    (H : Subgroup G) (g : G) :
    commutatorSolutionCount g 1 1 H ⊤ =
      ∑ᶠ x : {x : H // g⁻¹ * (x : G) ∈ kConjClass ⊤ (x : G)},
        Nat.card ↥(Subgroup.centralizer ({(x.1 : G)} : Set G)) := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype {x : H // g⁻¹ * (x : G) ∈ kConjClass ⊤ (x : G)} := Fintype.ofFinite _
  let P (x : H) (y : G) : Prop := ⁅(x : G), y⁆ = g
  have hcount : commutatorSolutionCount g 1 1 H ⊤ = Nat.card (Σ x : H, {y : G // P x y}) := by
    rw [commutatorSolutionCount_def]
    exact Nat.card_congr
      { toFun := fun p ↦ ⟨p.1.1 0, ⟨(p.1.2 0 : G), by
          simpa only [iteratedTupleComm_one_one] using p.2⟩⟩
        invFun := fun q ↦ ⟨(fun _ ↦ q.1, fun _ ↦ ⟨q.2.1, Subgroup.mem_top _⟩), by
          simpa only [iteratedTupleComm_one_one] using q.2.2⟩
        left_inv := fun p ↦ Subtype.ext (Prod.ext
          (funext fun i ↦ by rw [Fin.eq_zero i]) (funext fun j ↦ by rw [Fin.eq_zero j]))
        right_inv := fun _ ↦ rfl }
  have hiff : ∀ (x : H) (y : G), P x y ↔ y * (x : G) * y⁻¹ = g⁻¹ * (x : G) := fun x y ↦ by
    simp only [P, commutatorElement_def]
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · rw [← hy]; group
    · calc (x : G) * y * (x : G)⁻¹ * y⁻¹ = (x : G) * (y * (x : G) * y⁻¹)⁻¹ := by group
        _ = g := by rw [hy]; group
  have hterm : ∀ x : H, Nat.card {y : G // P x y} =
      if g⁻¹ * (x : G) ∈ kConjClass ⊤ (x : G) then
        Nat.card ↥(Subgroup.centralizer ({(x : G)} : Set G)) else 0 := fun x ↦ by
    by_cases hmem : g⁻¹ * (x : G) ∈ kConjClass ⊤ (x : G)
    · simp only [hmem, ↓reduceIte]
      obtain ⟨y₀, hy₀⟩ := (mem_kConjClass_iff).mp hmem
      refine Nat.card_congr
        { toFun := fun y ↦ ⟨(y₀ : G)⁻¹ * y.1, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
          invFun := fun z ↦ ⟨(y₀ : G) * z.1, (hiff x _).mpr ?_⟩
          left_inv := fun y ↦ Subtype.ext (mul_inv_cancel_left (y₀ : G) y.1)
          right_inv := fun z ↦ Subtype.ext (inv_mul_cancel_left (y₀ : G) z.1) }
      · have hy := ((hiff x y.1).mp y.2).trans hy₀.symm
        calc ((y₀ : G)⁻¹ * y.1) * (x : G)
            = (y₀ : G)⁻¹ * (y.1 * (x : G) * y.1⁻¹) * y.1 := by group
          _ = (x : G) * ((y₀ : G)⁻¹ * y.1) := by rw [hy]; group
      · have hz := Subgroup.mem_centralizer_singleton_iff.mp z.2
        calc (y₀ : G) * z.1 * (x : G) * ((y₀ : G) * z.1)⁻¹
            = (y₀ : G) * (z.1 * (x : G)) * z.1⁻¹ * (y₀ : G)⁻¹ := by group
          _ = g⁻¹ * (x : G) := by rw [hz, ← hy₀]; group
    · rw [ite_eq_right_iff.mpr fun h ↦ (hmem h).elim]
      exact Nat.card_eq_zero.mpr (Or.inl ⟨fun y ↦
        hmem (mem_kConjClass_iff.mpr ⟨⟨y.1, Subgroup.mem_top _⟩, (hiff x y.1).mp y.2⟩)⟩)
  rw [hcount, Nat.card_sigma, finsum_eq_sum_of_fintype]; simp_rw [hterm]
  rw [← Finset.sum_filter (p := fun x : H ↦ g⁻¹ * (x : G) ∈ kConjClass ⊤ (x : G))]
  exact (Finset.sum_bij (fun x _ ↦ x.1)
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)).symm

/-- Combinatorial centralizer-sum formula for `commutatorSolutionCount g 1 1 H ⊤` in a finite
group `G`, summed over `x ∈ H` with `g⁻¹ * (x : G) ∈ (ConjClasses.mk (x : G)).carrier`. -/
theorem commutatorSolutionCount_one_one_top_eq_sum_centralizer_conjClasses [Finite G]
    (H : Subgroup G) (g : G) :
    commutatorSolutionCount g 1 1 H ⊤ =
      ∑ᶠ x : {x : H // g⁻¹ * (x : G) ∈ (ConjClasses.mk (x : G)).carrier},
        Nat.card ↥(Subgroup.centralizer ({(x.1 : G)} : Set G)) := by
  classical
  let _ : Fintype {x : H // g⁻¹ * (x : G) ∈ kConjClass ⊤ (x : G)} := Fintype.ofFinite _
  let _ : Fintype {x : H // g⁻¹ * (x : G) ∈ (ConjClasses.mk (x : G)).carrier} := Fintype.ofFinite _
  rw [commutatorSolutionCount_one_one_top_eq_sum_centralizer H g, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun x ↦ by rw [kConjClass_top]) _ _ fun _ ↦ rfl

private lemma one_one_top_eq_commTwistCount_one [Finite G] (H : Subgroup G) (g : G) :
    commutatorSolutionCount g 1 1 H ⊤ = commTwistCount H (fun _ ↦ 1) g := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  rw [commutatorSolutionCount_def, commTwistCount_eq_sum]
  have heqv : {p : (Fin 1 → H) × (Fin 1 → (⊤ : Subgroup G)) //
        iteratedTupleComm 1 1 (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)) = g} ≃
      Σ h : H, {y : G // ⁅(h : G), y⁆ = g} :=
    { toFun := fun p ↦ ⟨p.1.1 0, ⟨(p.1.2 0 : G), by
        simpa only [iteratedTupleComm_one_one] using p.2⟩⟩
      invFun := fun q ↦ ⟨(fun _ ↦ q.1, fun _ ↦ ⟨q.2.1, Subgroup.mem_top _⟩), by
        simpa only [iteratedTupleComm_one_one] using q.2.2⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext
        (funext fun i ↦ by rw [Fin.eq_zero i]) (funext fun j ↦ by rw [Fin.eq_zero j]))
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heqv, Nat.card_sigma]; exact Finset.sum_congr rfl fun _ _ ↦ (one_mul _).symm

/-- Character formula for `commutatorSolutionCount g 1 1 H ⊤` when `H` is normal in `G`. -/
theorem commutatorSolutionCount_one_one_top_eq_sum_characterPairing [Finite G]
    (H : Subgroup G) [H.Normal] [Fintype H] (g : G) :
    (commutatorSolutionCount g 1 1 H ⊤ : ℂ) =
      (Nat.card H : ℂ) * ∑ i : Fin (Nat.card (ConjClasses G)),
        (TauCeti.ClassFunction.characterPairing
            (TauCeti.ClassFunction.comap H.subtype (TauCeti.ClassFunction.ofCharacter
              (TauCeti.irreducibleRepresentation ℂ (G := G) i)))
            (TauCeti.ClassFunction.comap H.subtype (TauCeti.ClassFunction.ofCharacter
              (TauCeti.irreducibleRepresentation ℂ (G := G) i))) /
          (TauCeti.characterDegree ℂ i : ℂ)) * TauCeti.irreducibleCharacter ℂ i g := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hinv : ∀ (c : G) (h : H), (fun _ : H ↦ (1 : ℕ)) (MulAut.conjNormal c h) = 1 := fun _ _ ↦ rfl
  have hexp := TauCeti.ClassFunction.apply_eq_sum_characterPairing_mul_character
    (TauCeti.irreducibleRepresentation ℂ (G := G))
    (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation ℂ) (by simp)
    (commTwistCountClassFunction H (fun _ ↦ 1) hinv) g
  rw [commTwistCountClassFunction_apply, ← one_one_top_eq_commTwistCount_one H g] at hexp
  rw [hexp, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [characterPairing_commTwistCountClassFunction,
    TauCeti.character_irreducibleRepresentation, TauCeti.ClassFunction.characterPairing_apply]
  simp only [Nat.cast_one, one_mul, TauCeti.ClassFunction.comap_apply, Subgroup.coe_subtype,
    TauCeti.ClassFunction.ofCharacter_apply, TauCeti.character_irreducibleRepresentation,
    Subgroup.coe_inv]
  have hH_ne : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  field_simp

/-- Solution-count ratio form of `relCommProbAt g 1 1 H ⊤`. -/
theorem relCommProbAt_one_one_top_eq_div (H : Subgroup G) (g : G) :
    relCommProbAt g 1 1 H ⊤ =
      (commutatorSolutionCount g 1 1 H ⊤ : ℚ) / ((Nat.card H : ℚ) * (Nat.card G : ℚ)) := by
  rw [relCommProbAt_def, pow_one, pow_one, Subgroup.card_top]

/-- Character formula for `relCommProbAt g 1 1 H ⊤` in `ℂ` when `H` is normal in `G`. -/
theorem relCommProbAt_one_one_top_eq_sum_characterPairing [Finite G]
    (H : Subgroup G) [H.Normal] [Fintype H] (g : G) :
    (relCommProbAt g 1 1 H ⊤ : ℂ) =
      (1 / ((Nat.card H : ℂ) * (Nat.card G : ℂ))) *
        ((Nat.card H : ℂ) * ∑ i : Fin (Nat.card (ConjClasses G)),
          (TauCeti.ClassFunction.characterPairing
              (TauCeti.ClassFunction.comap H.subtype (TauCeti.ClassFunction.ofCharacter
                (TauCeti.irreducibleRepresentation ℂ (G := G) i)))
              (TauCeti.ClassFunction.comap H.subtype (TauCeti.ClassFunction.ofCharacter
                (TauCeti.irreducibleRepresentation ℂ (G := G) i))) /
            (TauCeti.characterDegree ℂ i : ℂ)) * TauCeti.irreducibleCharacter ℂ i g) := by
  rw [relCommProbAt_one_one_top_eq_div]; push_cast
  rw [← commutatorSolutionCount_one_one_top_eq_sum_characterPairing H g, one_div_mul_eq_div]

/-- Character expansion for `commutatorSolutionCount g 1 1 ⊤ ⊤`:
`∑ i, (|G| / χᵢ(1)) * χᵢ(g)`. -/
theorem commutatorSolutionCount_one_one_top_top_eq_sum [Finite G] (g : G) :
    (commutatorSolutionCount g 1 1 ⊤ ⊤ : ℂ) =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        ((Nat.card G : ℂ) / (TauCeti.characterDegree ℂ i : ℂ)) *
          TauCeti.irreducibleCharacter ℂ i g := by
  classical
  let _ : Fintype G := Fintype.ofFinite G; let _ : Fintype (⊤ : Subgroup G) := Fintype.ofFinite _
  rw [commutatorSolutionCount_one_one_top_eq_sum_characterPairing ⊤ g, Subgroup.card_top,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpair :
      TauCeti.ClassFunction.characterPairing
          (TauCeti.ClassFunction.comap (⊤ : Subgroup G).subtype (TauCeti.ClassFunction.ofCharacter
            (TauCeti.irreducibleRepresentation ℂ (G := G) i)))
          (TauCeti.ClassFunction.comap (⊤ : Subgroup G).subtype (TauCeti.ClassFunction.ofCharacter
            (TauCeti.irreducibleRepresentation ℂ (G := G) i))) = 1 := by
    rw [TauCeti.ClassFunction.characterPairing_apply, Subgroup.card_top]
    simp only [TauCeti.ClassFunction.comap_apply, Subgroup.coe_subtype,
      TauCeti.ClassFunction.ofCharacter_apply, TauCeti.character_irreducibleRepresentation,
      Subgroup.coe_inv]
    rw [Fintype.sum_equiv (Subgroup.topEquiv (G := G)).toEquiv
      (fun x : (⊤ : Subgroup G) ↦
        TauCeti.irreducibleCharacter ℂ i (x : G) * TauCeti.irreducibleCharacter ℂ i ((x : G)⁻¹))
      (fun x : G ↦ TauCeti.irreducibleCharacter ℂ i x * TauCeti.irreducibleCharacter ℂ i x⁻¹)
      fun _ ↦ rfl]
    have hnorm := TauCeti.characterPairing_ofCharacter_irreducibleRepresentation_orthonormal
      (k := ℂ) (G := G) i i
    simp only [↓reduceIte, TauCeti.ClassFunction.characterPairing_ofCharacter,
      TauCeti.character_irreducibleRepresentation] at hnorm
    exact hnorm
  rw [hpair]; ring

/-- Character formula for `relCommProbAt g 1 1 ⊤ ⊤`: `|G|⁻¹ * ∑ i, χᵢ(g) / χᵢ(1)`. -/
theorem relCommProbAt_one_one_top_top_eq_sum [Finite G] (g : G) :
    (relCommProbAt g 1 1 ⊤ ⊤ : ℂ) =
      (Nat.card G : ℂ)⁻¹ * ∑ i : Fin (Nat.card (ConjClasses G)),
        TauCeti.irreducibleCharacter ℂ i g / (TauCeti.characterDegree ℂ i : ℂ) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hG_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [relCommProbAt_one_one_top_eq_div, Subgroup.card_top]; push_cast
  rw [commutatorSolutionCount_one_one_top_top_eq_sum g, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by field_simp

/-- Character-count formula for `relCommProbAt (1 : G) 1 1 ⊤ ⊤`:
`relCommProbAt (1 : G) 1 1 ⊤ ⊤ = Nat.card (TauCeti.irreducibleCharacters ℂ G) / Nat.card G`. -/
theorem relCommProbAt_one_top_top_eq_card_irreducibleCharacters_div [Finite G] :
    relCommProbAt (1 : G) 1 1 ⊤ ⊤ =
      (Nat.card (TauCeti.irreducibleCharacters ℂ G) : ℚ) / (Nat.card G : ℚ) := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [relCommProbAt_one_top_top, TauCeti.commProb_eq_card_irreducibleCharacters_div ℂ G]

/-- When `H` is normal in `G`, `|H| * ⟨(χᵢ)_H, (χᵢ)_H⟩_H / χᵢ(1)` is a natural number. -/
theorem exists_nat_card_mul_characterPairing_res_div [Finite G]
    (H : Subgroup G) [H.Normal] [Fintype H] (i : Fin (Nat.card (ConjClasses G))) :
    ∃ m : ℕ,
      (Nat.card H : ℂ) * TauCeti.ClassFunction.characterPairing
          (TauCeti.ClassFunction.comap H.subtype
            (TauCeti.ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation ℂ (G := G) i)))
          (TauCeti.ClassFunction.comap H.subtype
            (TauCeti.ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation ℂ (G := G) i))) /
        (TauCeti.characterDegree ℂ i : ℂ) = (m : ℂ) := by
  classical
  let Wᵢ : FDRep ℂ G := FDRep.of (TauCeti.irreducibleRepresentation ℂ (G := G) i)
  have hW_irr : _root_.Representation.IsIrreducible Wᵢ.ρ := by
    change _root_.Representation.IsIrreducible (TauCeti.irreducibleRepresentation ℂ (G := G) i)
    infer_instance
  have hW_simple : CategoryTheory.Simple Wᵢ := FDRep.simple_of_isIrreducible Wᵢ
  obtain ⟨V, hV, e, he, hdim, hpair⟩ := clifford_res_pairing_self (H := H) Wᵢ
  have hV_irr : _root_.Representation.IsIrreducible V.ρ := FDRep.isIrreducible_of_simple V
  let q : ℕ := Nat.card H / Module.finrank ℂ V
  have hcardH : Nat.card H = q * Module.finrank ℂ V :=
    (Nat.div_mul_cancel (FDRep.finrank_dvd_card V)).symm
  have hdeg_eq : TauCeti.characterDegree ℂ i = Module.finrank ℂ Wᵢ :=
    (Module.finrank_fin_fun ℂ).symm
  have hcomap : TauCeti.ClassFunction.comap H.subtype
      (TauCeti.ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation ℂ (G := G) i)) =
      TauCeti.ClassFunction.ofFDRep (Subgroup.resFDRep H Wᵢ) := by
    rw [← Subgroup.comap_subtype_ofFDRep H Wᵢ]; congr 1; ext x
    simp only [TauCeti.ClassFunction.ofCharacter_apply, TauCeti.ClassFunction.ofFDRep_apply, Wᵢ,
      FDRep.character_of]
  refine ⟨e * q, ?_⟩
  rw [hcomap, hpair, hcardH, hdeg_eq, hdim]
  have he_ne : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr he
  have hdimV_ne : (Module.finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hV_irr.finrank_pos.ne'
  have hind_ne : ((TauCeti.inertia V).index : ℂ) ≠ 0 := by
    have hdeg_pos : 0 < Module.finrank ℂ Wᵢ := by
      rw [← hdeg_eq]; exact TauCeti.characterDegree_pos ℂ i
    rw [hdim] at hdeg_pos; exact Nat.cast_ne_zero.mpr (by intro h0; simp [h0] at hdeg_pos)
  push_cast; field_simp

/-- When `H` is normal in `G`, `g ↦ (commutatorSolutionCount g 1 1 H ⊤ : ℂ)` is the character of
a finite-dimensional complex representation of `G`. -/
theorem exists_fdRep_character_eq_commutatorSolutionCount_one_one [Finite G]
    (H : Subgroup G) [H.Normal] :
    ∃ W : FDRep ℂ G, ∀ g : G, W.character g = (commutatorSolutionCount g 1 1 H ⊤ : ℂ) := by
  let U : FDRep ℂ H := FDRep.of (_root_.Representation.trivial ℂ H ℂ)
  have hU : ∀ h : H, U.character h = ((fun _ : H ↦ (1 : ℕ)) h : ℂ) := fun h ↦ by
    simp only [U, FDRep.character_of_trivial, Nat.cast_one]
  obtain ⟨W, hW⟩ := exists_fdRep_character_eq_commTwistCount H (fun _ ↦ 1) U hU
    (fun _ _ ↦ rfl)
  exact ⟨W, fun g ↦ (hW g).trans (congrArg Nat.cast (one_one_top_eq_commTwistCount_one H g).symm)⟩

/-- For any finite group `G`, `g ↦ (commutatorSolutionCount g 1 1 ⊤ ⊤ : ℂ)` is the character of a
finite-dimensional complex representation of `G`. -/
theorem exists_fdRep_character_eq_commutatorSolutionCount_top_top [Finite G] :
    ∃ W : FDRep ℂ G, ∀ g : G, W.character g = (commutatorSolutionCount g 1 1 ⊤ ⊤ : ℂ) :=
  exists_fdRep_character_eq_commutatorSolutionCount_one_one ⊤

private noncomputable def leftCommCount (K : Type*) [Group K] (k : ℕ) (u : K) : ℕ :=
  Nat.card {x : Fin (k + 1) → K // leftIteratedComm k x = u}

private lemma leftCommCount_zero {K : Type*} [Group K] (u : K) : leftCommCount K 0 u = 1 := by
  rw [leftCommCount]
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y ↦ Subtype.ext (funext fun i ↦ by
    rw [Fin.eq_zero i]; exact x.2.trans y.2.symm)⟩, ⟨⟨fun _ ↦ u, rfl⟩⟩⟩

private lemma natCard_comm_eq_commTwistCount [Finite G] (H : Subgroup G)
    {α : Type*} [Finite α] (q : α → H) (u : G) :
    Nat.card {p : α × G // ⁅(q p.1 : G), p.2⁆ = u} =
      commTwistCount H (fun h : H ↦ Nat.card {a : α // q a = h}) u := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype H := Fintype.ofFinite H
  have heqv : {p : α × G // ⁅(q p.1 : G), p.2⁆ = u} ≃
      Σ a : α, {y : G // ⁅(q a : G), y⁆ = u} :=
    { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩, invFun := fun r ↦ ⟨(r.1, r.2.1), r.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heqv, Nat.card_sigma, commTwistCount_eq_sum]
  have hrhs : ∀ h : H, Nat.card {a : α // q a = h} * Nat.card {y : G // ⁅(h : G), y⁆ = u} =
      ∑ a : α, if q a = h then Nat.card {y : G // ⁅(q a : G), y⁆ = u} else 0 := fun h ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : q a = h <;> simp [ha]
  simp_rw [hrhs]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ by simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma leftCommCount_succ {K : Type*} [Group K] [Finite K] (k : ℕ) (u : K) :
    leftCommCount K (k + 1) u = commTwistCount ⊤ (fun v : (⊤ : Subgroup K) ↦
      leftCommCount K k (v : K)) u := by
  classical
  let _ : Fintype (⊤ : Subgroup K) := Fintype.ofFinite _
  rw [leftCommCount]
  have heqv : {x : Fin (k + 2) → K // leftIteratedComm (k + 1) x = u} ≃
      {p : (Fin (k + 1) → K) × K //
        ⁅((⟨leftIteratedComm k p.1, Subgroup.mem_top _⟩ : (⊤ : Subgroup K)) : K), p.2⁆ = u} :=
    { toFun := fun x ↦ ⟨(Fin.init x.1, x.1 (Fin.last (k + 1))), by
        simpa only [leftIteratedComm_succ] using x.2⟩
      invFun := fun p ↦ ⟨Fin.snoc p.1.1 p.1.2, by rw [leftIteratedComm_snoc]; exact p.2⟩
      left_inv := fun x ↦ Subtype.ext (Fin.snoc_init_self x.1)
      right_inv := fun p ↦ Subtype.ext (Prod.ext (by simp) (by simp)) }
  rw [Nat.card_congr heqv, natCard_comm_eq_commTwistCount (⊤ : Subgroup K)
    (fun x : Fin (k + 1) → K ↦ ⟨leftIteratedComm k x, Subgroup.mem_top _⟩) u,
    commTwistCount_eq_sum, commTwistCount_eq_sum]
  refine Finset.sum_congr rfl fun v _ ↦ congrArg (· * _) ?_
  rw [leftCommCount]; exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff)

private lemma leftCommCount_conj (H : Subgroup G) [H.Normal] (k : ℕ) (c : G) (h : H) :
    leftCommCount H k (MulAut.conjNormal c h) = leftCommCount H k h := by
  rw [leftCommCount, leftCommCount]; let φ := MulAut.conjNormal (H := H) c
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨fun i ↦ φ.symm (x.1 i), ?_⟩, invFun := fun x ↦ ⟨fun i ↦ φ (x.1 i), ?_⟩
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ φ.apply_symm_apply _)
      right_inv := fun x ↦ Subtype.ext (funext fun i ↦ φ.symm_apply_apply _) }
  · have hm := congrArg φ.symm x.2; rw [MonoidHom.map_leftIteratedComm] at hm
    simpa only [φ, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using hm
  · have hm := congrArg φ x.2; rw [MonoidHom.map_leftIteratedComm] at hm; exact hm

private lemma leftCommCount_top_eq {K : Type*} [Group K] (k : ℕ) (v : (⊤ : Subgroup K)) :
    leftCommCount (⊤ : Subgroup K) k v = leftCommCount K k (v : K) := by
  rw [leftCommCount, leftCommCount]
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨fun i ↦ (x.1 i : K),
        (MonoidHom.map_leftIteratedComm (⊤ : Subgroup K).subtype k x.1).symm.trans
          (congrArg Subtype.val x.2)⟩
      invFun := fun x ↦ ⟨fun i ↦ ⟨x.1 i, Subgroup.mem_top _⟩,
        Subtype.ext ((MonoidHom.map_leftIteratedComm (⊤ : Subgroup K).subtype k _).trans x.2)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private lemma exists_fdRep_character_eq_leftCommCount {K : Type*} [Group K] [Finite K] (k : ℕ) :
    ∃ U : FDRep ℂ K, ∀ u : K, U.character u = (leftCommCount K k u : ℂ) := by
  induction k with
  | zero =>
      refine ⟨FDRep.of (_root_.Representation.trivial ℂ K ℂ), fun u ↦ ?_⟩
      rw [FDRep.character_of_trivial, leftCommCount_zero, Nat.cast_one]
  | succ k ih =>
      obtain ⟨U, hU⟩ := ih; let eTop : (⊤ : Subgroup K) ≃* K := Subgroup.topEquiv
      let U' : FDRep ℂ (⊤ : Subgroup K) := (Action.res (FGModuleCat ℂ) eTop.toMonoidHom).obj U
      have hU' : ∀ v : (⊤ : Subgroup K), U'.character v = (leftCommCount K k (v : K) : ℂ) :=
        fun v ↦ (FDRep.character_actionRes U eTop.toMonoidHom v).trans (hU (v : K))
      have hinv : ∀ (c : K) (v : (⊤ : Subgroup K)),
          leftCommCount K k ((MulAut.conjNormal c v : (⊤ : Subgroup K)) : K) =
            leftCommCount K k (v : K) := fun c v ↦ by
        rw [← leftCommCount_top_eq, ← leftCommCount_top_eq, leftCommCount_conj]
      obtain ⟨W, hW⟩ := exists_fdRep_character_eq_commTwistCount
        (⊤ : Subgroup K) (fun v : (⊤ : Subgroup K) ↦ leftCommCount K k (v : K)) U' hU' hinv
      exact ⟨W, fun u ↦ (hW u).trans (congrArg Nat.cast (leftCommCount_succ k u).symm)⟩

private lemma commutatorSolutionCount_succ_one_eq_commTwistCount [Finite G]
    (H : Subgroup G) (k : ℕ) (g : G) :
    commutatorSolutionCount g (k + 1) 1 H ⊤ = commTwistCount H (leftCommCount H k) g := by
  classical
  rw [commutatorSolutionCount_def]
  have heqv : {p : (Fin (k + 1) → H) × (Fin 1 → (⊤ : Subgroup G)) //
        iteratedTupleComm (k + 1) 1 (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)) = g} ≃
      {q : (Fin (k + 1) → H) × G // ⁅((leftIteratedComm k q.1 : H) : G), q.2⁆ = g} :=
    { toFun := fun p ↦ ⟨(p.1.1, (p.1.2 0 : G)), by
        have hp := p.2
        have h1 : leftIteratedComm k (fun i ↦ (p.1.1 i : G)) =
            ((leftIteratedComm k p.1.1 : H) : G) :=
          (MonoidHom.map_leftIteratedComm H.subtype k p.1.1).symm
        rw [iteratedTupleComm_one_right, iteratedElemCommutator_succ] at hp
        dsimp only; rwa [h1] at hp⟩
      invFun := fun q ↦ ⟨(q.1.1, fun _ ↦ ⟨q.1.2, Subgroup.mem_top _⟩), by
        have h1 : leftIteratedComm k (fun i ↦ (q.1.1 i : G)) =
            ((leftIteratedComm k q.1.1 : H) : G) :=
          (MonoidHom.map_leftIteratedComm H.subtype k q.1.1).symm
        rw [iteratedTupleComm_one_right, iteratedElemCommutator_succ, h1]; exact q.2⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext rfl (funext fun j ↦ by rw [Fin.eq_zero j]))
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heqv, natCard_comm_eq_commTwistCount H (fun x : Fin (k + 1) → H ↦
    leftIteratedComm k x) g]; rfl

private lemma commutatorSolutionCount_succ_right_eq_commTwistCount [Finite G]
    (H : Subgroup G) (n m : ℕ) (hm : 1 ≤ m) (g : G) :
    commutatorSolutionCount g n (m + 1) H ⊤ =
      commTwistCount ⊤ (fun u : (⊤ : Subgroup G) ↦
        commutatorSolutionCount (u : G) n m H ⊤) g := by
  classical
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  let _ : Fintype ((Fin n → H) × (Fin (m' + 1) → (⊤ : Subgroup G))) := Fintype.ofFinite _
  let _ : Fintype (⊤ : Subgroup G) := Fintype.ofFinite _
  rw [commutatorSolutionCount_def]
  have heqv : {p : (Fin n → H) × (Fin (m' + 2) → (⊤ : Subgroup G)) //
        iteratedTupleComm n (m' + 2) (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)) = g} ≃
      {q : ((Fin n → H) × (Fin (m' + 1) → (⊤ : Subgroup G))) × G //
        ⁅((⟨iteratedTupleComm n (m' + 1) (fun i ↦ (q.1.1 i : G)) (fun j ↦ (q.1.2 j : G)),
          Subgroup.mem_top _⟩ : (⊤ : Subgroup G)) : G), q.2⁆ = g} :=
    { toFun := fun p ↦ ⟨((p.1.1, Fin.init p.1.2), (p.1.2 (Fin.last (m' + 1)) : G)), by
        have hp := p.2
        have hinit : Fin.init (fun j ↦ (p.1.2 j : G)) = fun j ↦ (Fin.init p.1.2 j : G) := rfl
        cases n with
        | zero =>
            rw [iteratedTupleComm_zero_succ, leftIteratedComm_succ, hinit] at hp
            simpa only [iteratedTupleComm_zero_succ] using hp
        | succ n' => rw [iteratedTupleComm_succ_right, hinit] at hp; exact hp⟩
      invFun := fun q ↦ ⟨(q.1.1.1, Fin.snoc q.1.1.2 ⟨q.1.2, Subgroup.mem_top _⟩), by
        have hsnoc : (fun j : Fin (m' + 2) ↦
            ((Fin.snoc (α := fun _ ↦ ↥(⊤ : Subgroup G))
              q.1.1.2 ⟨q.1.2, Subgroup.mem_top _⟩ j : ↥(⊤ : Subgroup G)) : G)) =
            Fin.snoc (fun j ↦ (q.1.1.2 j : G)) q.1.2 := by
          ext j; refine Fin.lastCases ?_ ?_ j <;> simp
        rw [hsnoc]
        cases n with
        | zero =>
            rw [iteratedTupleComm_zero_succ, leftIteratedComm_snoc]
            simpa only [iteratedTupleComm_zero_succ] using q.2
        | succ n' => rw [iteratedTupleComm_snoc_right]; exact q.2⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext rfl (Fin.snoc_init_self p.1.2))
      right_inv := fun q ↦ Subtype.ext (Prod.ext (Prod.ext rfl (by simp)) (by simp)) }
  rw [Nat.card_congr heqv, natCard_comm_eq_commTwistCount (⊤ : Subgroup G)
    (fun p : (Fin n → H) × (Fin (m' + 1) → (⊤ : Subgroup G)) ↦
      ⟨iteratedTupleComm n (m' + 1) (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)),
        Subgroup.mem_top _⟩) g, commTwistCount_eq_sum, commTwistCount_eq_sum]
  refine Finset.sum_congr rfl fun u _ ↦ congrArg (· * _) ?_
  rw [commutatorSolutionCount_def]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff)

/-- **Genuine character property for normal-subgroup iterated commutators**: for any finite group
`G`, normal subgroup `H`, and `n, m : ℕ` with `1 ≤ m`, `g ↦ (commutatorSolutionCount g n m H ⊤ : ℂ)`
is the character of a finite-dimensional complex representation of `G`. -/
theorem exists_fdRep_character_eq_commutatorSolutionCount [Finite G]
    (H : Subgroup G) [H.Normal] (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ W : FDRep ℂ G, ∀ g : G, W.character g = (commutatorSolutionCount g n m H ⊤ : ℂ) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction m' with
  | zero =>
      cases n with
      | zero =>
          refine ⟨FDRep.of (_root_.Representation.trivial ℂ G ℂ), fun g ↦ ?_⟩
          rw [FDRep.character_of_trivial, commutatorSolutionCount_def]
          have hcard : Nat.card {p : (Fin 0 → H) × (Fin 1 → (⊤ : Subgroup G)) //
              iteratedTupleComm 0 1 (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)) = g} = 1 :=
            Nat.card_eq_one_iff_unique.mpr ⟨⟨fun p q ↦ Subtype.ext (Prod.ext (Subsingleton.elim _ _)
              (funext fun j ↦ Subtype.ext (by
                rw [Fin.eq_zero j]; have hp := p.2; have hq := q.2
                simp only [iteratedTupleComm_zero_succ, leftIteratedComm_zero] at hp hq
                exact hp.trans hq.symm)))⟩,
              ⟨⟨(Fin.elim0, fun _ ↦ ⟨g, Subgroup.mem_top _⟩), by simp⟩⟩⟩
          rw [hcard, Nat.cast_one]
      | succ k =>
          obtain ⟨U, hU⟩ := exists_fdRep_character_eq_leftCommCount (K := H) k
          obtain ⟨W, hW⟩ := exists_fdRep_character_eq_commTwistCount H (leftCommCount H k) U
            hU (leftCommCount_conj H k)
          exact ⟨W, fun g ↦ (hW g).trans
            (congrArg Nat.cast (commutatorSolutionCount_succ_one_eq_commTwistCount H k g).symm)⟩
  | succ m' ih =>
      obtain ⟨U, hU⟩ := ih (Nat.le_add_left 1 m')
      let eTop : (⊤ : Subgroup G) ≃* G := Subgroup.topEquiv
      let U' : FDRep ℂ (⊤ : Subgroup G) := (Action.res (FGModuleCat ℂ) eTop.toMonoidHom).obj U
      have hU' : ∀ u : (⊤ : Subgroup G),
          U'.character u = (commutatorSolutionCount (u : G) n (m' + 1) H ⊤ : ℂ) := fun u ↦
        (FDRep.character_actionRes U eTop.toMonoidHom u).trans (hU (u : G))
      have hinv : ∀ (c : G) (u : (⊤ : Subgroup G)),
          commutatorSolutionCount ((MulAut.conjNormal c u : (⊤ : Subgroup G)) : G) n (m' + 1) H ⊤ =
            commutatorSolutionCount (u : G) n (m' + 1) H ⊤ := fun c u ↦ by
        simpa only [MulAut.conjNormal_apply, Subgroup.coe_mk] using
          commutatorSolutionCount_conj n (m' + 1) (u : G) c
      obtain ⟨W, hW⟩ := exists_fdRep_character_eq_commTwistCount
        (⊤ : Subgroup G) (fun u : (⊤ : Subgroup G) ↦ commutatorSolutionCount (u : G) n (m' + 1) H ⊤)
        U' hU' hinv
      exact ⟨W, fun g ↦ (hW g).trans (congrArg Nat.cast
        (commutatorSolutionCount_succ_right_eq_commTwistCount H n (m' + 1)
          (Nat.le_add_left 1 m') g).symm)⟩

end Formulas

/-! ### Frobenius reciprocity, Isaacs's restriction norm bound, and index bounds -/

open TauCeti

section FrobeniusAndIsaacs

variable {G : Type*} [Group G]

/-- Frobenius reciprocity in the character pairing: for any field `k` in which `|G|` is a unit,
`⟨W, Ind_H^G U⟩_G = ⟨Res_H W, U⟩_H`. -/
theorem characterPairing_ofFDRep_indFDRep_eq {k : Type*} [Field k] [Fintype G]
    (hG : IsUnit (Nat.card G : k)) (H : Subgroup G) [Fintype H] (W : FDRep k G) (U : FDRep k H) :
    ClassFunction.characterPairing (ClassFunction.ofFDRep W) (ClassFunction.ofFDRep (indFDRep U)) =
      ClassFunction.characterPairing (ClassFunction.ofFDRep (Subgroup.resFDRep H W))
        (ClassFunction.ofFDRep U) := by
  convert (characterPairing_resFDRep hG U W).symm

/-- Frobenius reciprocity specialized to `U = Res_H W`:
`⟨W, Ind_H^G (Res_H W)⟩_G = ⟨Res_H W, Res_H W⟩_H`. -/
theorem characterPairing_ofFDRep_indFDRep_resFDRep {k : Type*} [Field k] [Fintype G]
    (hG : IsUnit (Nat.card G : k)) (H : Subgroup G) [Fintype H] (W : FDRep k G) :
    ClassFunction.characterPairing (ClassFunction.ofFDRep W)
        (ClassFunction.ofFDRep (indFDRep (Subgroup.resFDRep H W))) =
      ClassFunction.characterPairing (ClassFunction.ofFDRep (Subgroup.resFDRep H W))
        (ClassFunction.ofFDRep (Subgroup.resFDRep H W)) :=
  characterPairing_ofFDRep_indFDRep_eq hG H W (Subgroup.resFDRep H W)

private lemma characterPairing_ofCharacter_self_eq_sum_normSq [Fintype G]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : _root_.Representation ℂ G V) :
    ClassFunction.characterPairing (ClassFunction.ofCharacter ρ) (ClassFunction.ofCharacter ρ) =
      (Nat.card G : ℂ)⁻¹ * ∑ g : G, (Complex.normSq (ρ.character g) : ℂ) := by
  rw [ClassFunction.characterPairing_ofCharacter]; congr 1
  exact Finset.sum_congr rfl fun g _ ↦ by rw [← ρ.conj_char g, Complex.mul_conj]

private lemma sum_subtype_filter_mem [Fintype G] (H : Subgroup G) [Fintype H]
    [DecidablePred (· ∈ H)] {β : Type*} [AddCommMonoid β] (f : G → β) :
    (∑ h : H, f (h : G)) = ∑ g ∈ Finset.univ.filter (· ∈ H), f g :=
  Finset.sum_bij (fun h _ ↦ (h : G)) (fun h _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩)
    (fun _ _ _ _ eq ↦ Subtype.ext eq)
    (fun g hg ↦ ⟨⟨g, (Finset.mem_filter.mp hg).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- **Isaacs's restriction norm bound (real-part inequality)**:
`(⟨Res_H ρ, Res_H ρ⟩_H).re ≤ H.index * (⟨ρ, ρ⟩_G).re`. -/
theorem characterPairing_res_re_le_index_mul [Fintype G] (H : Subgroup G) [Fintype H]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : _root_.Representation ℂ G V) :
    (ClassFunction.characterPairing (ClassFunction.ofCharacter (ρ.comp H.subtype))
        (ClassFunction.ofCharacter (ρ.comp H.subtype))).re ≤
      (H.index : ℝ) *
        (ClassFunction.characterPairing (ClassFunction.ofCharacter ρ)
          (ClassFunction.ofCharacter ρ)).re := by
  classical
  rw [characterPairing_ofCharacter_self_eq_sum_normSq,
    characterPairing_ofCharacter_self_eq_sum_normSq]
  have hre : ∀ (N : ℕ) (s : ℝ), (((N : ℂ)⁻¹ * (s : ℂ)).re) = (N : ℝ)⁻¹ * s := fun N s ↦ by
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [show (∑ h : H, (Complex.normSq (_root_.Representation.character (ρ.comp H.subtype) h) : ℂ)) =
      (((∑ h : H, Complex.normSq (ρ.character (h : G))) : ℝ) : ℂ) from by push_cast; rfl,
    show (∑ g : G, (Complex.normSq (ρ.character g) : ℂ)) =
      (((∑ g : G, Complex.normSq (ρ.character g)) : ℝ) : ℂ) from by push_cast; rfl, hre, hre]
  have hH_pos : (0 : ℝ) < Nat.card H := Nat.cast_pos.mpr Nat.card_pos
  have hsplit : (Nat.card G : ℝ) = (Nat.card H : ℝ) * (H.index : ℝ) := by
    exact_mod_cast H.card_mul_index.symm
  have hle : ∑ h : H, Complex.normSq (ρ.character (h : G)) ≤
      ∑ g : G, Complex.normSq (ρ.character g) := by
    rw [sum_subtype_filter_mem H (fun g ↦ Complex.normSq (ρ.character g))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ Complex.normSq_nonneg _
  calc (Nat.card H : ℝ)⁻¹ * ∑ h : H, Complex.normSq (ρ.character (h : G))
      ≤ (Nat.card H : ℝ)⁻¹ * ∑ g : G, Complex.normSq (ρ.character g) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hH_pos.le)
    _ = (H.index : ℝ) * ((Nat.card G : ℝ)⁻¹ * ∑ g : G, Complex.normSq (ρ.character g)) := by
        rw [hsplit]; have hH_ne : (Nat.card H : ℝ) ≠ 0 := hH_pos.ne'
        have hind_ne : (H.index : ℝ) ≠ 0 := (Nat.cast_pos.mpr Subgroup.index_pos).ne'; field_simp

/-- **Isaacs's restriction norm equality criterion**:
`⟨Res_H ρ, Res_H ρ⟩_H = H.index * ⟨ρ, ρ⟩_G` iff `ρ.character x = 0` for all `x ∉ H`. -/
theorem characterPairing_res_eq_index_mul_iff [Fintype G] (H : Subgroup G) [Fintype H]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : _root_.Representation ℂ G V) :
    ClassFunction.characterPairing (ClassFunction.ofCharacter (ρ.comp H.subtype))
        (ClassFunction.ofCharacter (ρ.comp H.subtype)) =
      (H.index : ℂ) *
        ClassFunction.characterPairing (ClassFunction.ofCharacter ρ)
          (ClassFunction.ofCharacter ρ) ↔ ∀ x : G, x ∉ H → ρ.character x = 0 := by
  classical
  rw [characterPairing_ofCharacter_self_eq_sum_normSq,
    characterPairing_ofCharacter_self_eq_sum_normSq]
  have hH_ne : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hsplit : (Nat.card G : ℂ) = (Nat.card H : ℂ) * (H.index : ℂ) := by
    exact_mod_cast H.card_mul_index.symm
  have hind_ne : (H.index : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.index_pos.ne'
  have h1 : (H.index : ℂ) * ((Nat.card G : ℂ)⁻¹ * ∑ g : G, (Complex.normSq (ρ.character g) : ℂ)) =
      (Nat.card H : ℂ)⁻¹ * ∑ g : G, (Complex.normSq (ρ.character g) : ℂ) := by
    rw [hsplit]; field_simp
  rw [h1, mul_right_inj' (inv_ne_zero hH_ne),
    show (∑ h : H, (Complex.normSq (_root_.Representation.character (ρ.comp H.subtype) h) : ℂ)) =
      (((∑ h : H, Complex.normSq (ρ.character (h : G))) : ℝ) : ℂ) from by push_cast; rfl,
    show (∑ g : G, (Complex.normSq (ρ.character g) : ℂ)) =
      (((∑ g : G, Complex.normSq (ρ.character g)) : ℝ) : ℂ) from by push_cast; rfl,
    Complex.ofReal_inj]
  have hsplit_sum : (∑ g : G, Complex.normSq (ρ.character g)) =
      (∑ h : H, Complex.normSq (ρ.character (h : G))) +
        ∑ g ∈ Finset.univ.filter (fun g : G ↦ g ∉ H), Complex.normSq (ρ.character g) := by
    rw [sum_subtype_filter_mem H (fun g ↦ Complex.normSq (ρ.character g))]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : G ↦ g ∈ H)
      (fun g ↦ Complex.normSq (ρ.character g))).symm
  rw [hsplit_sum, eq_comm, add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Complex.normSq_nonneg _)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Complex.normSq_eq_zero]

private lemma ofFDRep_resFDRep_eq_ofCharacter_comp (H : Subgroup G) (W : FDRep ℂ G) :
    ClassFunction.ofFDRep (Subgroup.resFDRep H W) =
      ClassFunction.ofCharacter (W.ρ.comp H.subtype) := by
  ext h; simp only [ClassFunction.ofFDRep_apply, FDRep.character_actionRes, Subgroup.coe_subtype,
    ClassFunction.ofCharacter_apply]; rfl

/-- Bundled `FDRep` / induced-representation form of Isaacs's restriction norm bound. -/
theorem characterPairing_ofFDRep_indFDRep_resFDRep_re_le [Fintype G]
    (H : Subgroup G) (W : FDRep ℂ G) :
    (ClassFunction.characterPairing (ClassFunction.ofFDRep W)
        (ClassFunction.ofFDRep (indFDRep (Subgroup.resFDRep H W)))).re ≤
      (H.index : ℝ) *
        (ClassFunction.characterPairing (ClassFunction.ofFDRep W)
          (ClassFunction.ofFDRep W)).re := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  have hG : IsUnit (Nat.card G : ℂ) := IsUnit.mk0 _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [characterPairing_ofFDRep_indFDRep_resFDRep hG H W,
    ofFDRep_resFDRep_eq_ofCharacter_comp H W, ClassFunction.ofFDRep_eq_ofCharacter]
  exact characterPairing_res_re_le_index_mul H W.ρ

/-- Bundled `FDRep` / induced-representation equality criterion for Isaacs's restriction norm
bound. -/
theorem characterPairing_ofFDRep_indFDRep_resFDRep_eq_iff [Fintype G]
    (H : Subgroup G) (W : FDRep ℂ G) :
    ClassFunction.characterPairing (ClassFunction.ofFDRep W)
        (ClassFunction.ofFDRep (indFDRep (Subgroup.resFDRep H W))) =
      (H.index : ℂ) *
        ClassFunction.characterPairing (ClassFunction.ofFDRep W) (ClassFunction.ofFDRep W) ↔
      ∀ x : G, x ∉ H → W.character x = 0 := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  have hG : IsUnit (Nat.card G : ℂ) := IsUnit.mk0 _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [characterPairing_ofFDRep_indFDRep_resFDRep hG H W,
    ofFDRep_resFDRep_eq_ofCharacter_comp H W, ClassFunction.ofFDRep_eq_ofCharacter]
  exact characterPairing_res_eq_index_mul_iff H W.ρ

/-- Isaacs's restriction norm bound specialized to an irreducible representation of `G`:
`(⟨(χᵢ)_H, (χᵢ)_H⟩_H).re ≤ H.index`. -/
theorem characterPairing_res_irreducibleRepresentation_re_le [Finite G]
    (H : Subgroup G) [Fintype H] (i : Fin (Nat.card (ConjClasses G))) :
    (ClassFunction.characterPairing
        (ClassFunction.ofCharacter ((irreducibleRepresentation ℂ (G := G) i).comp H.subtype))
        (ClassFunction.ofCharacter
          ((irreducibleRepresentation ℂ (G := G) i).comp H.subtype))).re ≤ (H.index : ℝ) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have h := characterPairing_res_re_le_index_mul H (irreducibleRepresentation ℂ (G := G) i)
  have hself := characterPairing_ofCharacter_irreducibleRepresentation_orthonormal (k := ℂ)
    (G := G) i i
  simp only [↓reduceIte] at hself; rw [hself, Complex.one_re, mul_one] at h; exact h

/-- Isaacs's restriction norm equality criterion specialized to an irreducible representation of
`G`: `⟨(χᵢ)_H, (χᵢ)_H⟩_H = H.index` iff `χᵢ` vanishes outside `H`. -/
theorem characterPairing_res_irreducibleRepresentation_eq_index_iff [Finite G]
    (H : Subgroup G) [Fintype H] (i : Fin (Nat.card (ConjClasses G))) :
    ClassFunction.characterPairing
        (ClassFunction.ofCharacter ((irreducibleRepresentation ℂ (G := G) i).comp H.subtype))
        (ClassFunction.ofCharacter
          ((irreducibleRepresentation ℂ (G := G) i).comp H.subtype)) = (H.index : ℂ) ↔
      ∀ x : G, x ∉ H → irreducibleCharacter ℂ i x = 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have h := characterPairing_res_eq_index_mul_iff H (irreducibleRepresentation ℂ (G := G) i)
  have hself := characterPairing_ofCharacter_irreducibleRepresentation_orthonormal (k := ℂ)
    (G := G) i i
  simp only [↓reduceIte] at hself; rw [hself, mul_one] at h
  simpa only [character_irreducibleRepresentation] using h

/-- All irreducible complex characters of a finite group `G` vanish outside `H` iff `H = ⊤`
(because the trivial character is irreducible and everywhere equal to `1`). -/
theorem forall_irreducibleCharacter_eq_zero_of_notMem_iff [Finite G] (H : Subgroup G) :
    (∀ (i : Fin (Nat.card (ConjClasses G))) (x : G), x ∉ H → irreducibleCharacter ℂ i x = 0) ↔
      H = ⊤ := by
  refine ⟨fun hall ↦ ?_, fun htop i x hx ↦ (hx (htop ▸ Subgroup.mem_top x)).elim⟩
  rw [Subgroup.eq_top_iff']; intro x; by_contra hx
  obtain ⟨i₀, hi₀⟩ := exists_irreducibleCharacter_eq_one ℂ G
  have h1 := hall i₀ x hx; rw [hi₀] at h1; exact one_ne_zero h1

end FrobeniusAndIsaacs

section IndexBound

variable {G : Type*} [Group G]

private lemma card_comm_eq_le_one [Finite G] (x g : G) :
    Nat.card {y : G // ⁅x, y⁆ = g} ≤ Nat.card {y : G // ⁅x, y⁆ = 1} := by
  by_cases hne : Nonempty {y : G // ⁅x, y⁆ = g}
  · obtain ⟨y₀, hy₀⟩ := hne
    refine Nat.card_le_card_of_injective (fun y : {y : G // ⁅x, y⁆ = g} ↦ (⟨y₀⁻¹ * y.1, by
        have hy := y.2; simp only [commutatorElement_def] at hy₀ hy ⊢
        calc x * (y₀⁻¹ * y.1) * x⁻¹ * (y₀⁻¹ * y.1)⁻¹
            = (x * y₀⁻¹ * x⁻¹ * y₀) * (y₀⁻¹ * (x * y.1 * x⁻¹ * y.1⁻¹) * y₀) := by group
          _ = 1 := by rw [hy, ← hy₀]; group⟩ : {y : G // ⁅x, y⁆ = 1}))
      fun _ _ h ↦ Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
  · rw [not_nonempty_iff] at hne; rw [Nat.card_eq_zero.mpr (Or.inl hne)]; exact Nat.zero_le _

private lemma commutatorSolutionCount_one_one_top_le_top_top [Finite G] (H : Subgroup G) (g : G) :
    commutatorSolutionCount g 1 1 H ⊤ ≤ commutatorSolutionCount g 1 1 ⊤ ⊤ := by
  rw [commutatorSolutionCount_def, commutatorSolutionCount_def]
  refine Nat.card_le_card_of_injective
    (fun p ↦ ⟨(fun i ↦ ⟨(p.1.1 i : G), Subgroup.mem_top _⟩, p.1.2), p.2⟩) ?_
  rintro ⟨⟨x₁, y₁⟩, hp₁⟩ ⟨⟨x₂, y₂⟩, hp₂⟩ h
  simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
  have hx : x₁ = x₂ := funext fun i ↦ Subtype.ext (Subtype.mk.inj (congrFun h.1 i))
  cases hx; cases h.2; rfl

private lemma commutatorSolutionCount_one_one_top_top_le_one [Finite G] (g : G) :
    commutatorSolutionCount g 1 1 ⊤ ⊤ ≤ commutatorSolutionCount (1 : G) 1 1 ⊤ ⊤ := by
  classical
  let _ : Fintype (⊤ : Subgroup G) := Fintype.ofFinite _
  rw [one_one_top_eq_commTwistCount_one, one_one_top_eq_commTwistCount_one,
    commTwistCount_eq_sum, commTwistCount_eq_sum]
  exact Finset.sum_le_sum fun x _ ↦ by simpa only [one_mul] using card_comm_eq_le_one (x : G) g

private lemma index_mul_relCommProbAt_one_one_top_top_eq_div [Finite G] (H : Subgroup G) :
    (H.index : ℚ) * relCommProbAt (1 : G) 1 1 ⊤ ⊤ =
      (commutatorSolutionCount (1 : G) 1 1 ⊤ ⊤ : ℚ) / ((Nat.card H : ℚ) * (Nat.card G : ℚ)) := by
  have hH_ne : (Nat.card H : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hind_ne : (H.index : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.index_pos.ne'
  have hsplit : (Nat.card G : ℚ) = (Nat.card H : ℚ) * (H.index : ℚ) := by
    exact_mod_cast H.card_mul_index.symm
  rw [relCommProbAt_one_one_top_eq_div, Subgroup.card_top, hsplit]; field_simp

/-- Universal subgroup-index upper bound on `relCommProbAt g 1 1 H ⊤` in any finite group `G`:
`relCommProbAt g 1 1 H ⊤ ≤ H.index * relCommProbAt (1 : G) 1 1 ⊤ ⊤`. -/
theorem relCommProbAt_one_one_top_le_index_mul [Finite G] (H : Subgroup G) (g : G) :
    relCommProbAt g 1 1 H ⊤ ≤ (H.index : ℚ) * relCommProbAt (1 : G) 1 1 ⊤ ⊤ := by
  have hcount := (commutatorSolutionCount_one_one_top_le_top_top H g).trans
    (commutatorSolutionCount_one_one_top_top_le_one g)
  rw [relCommProbAt_one_one_top_eq_div, index_mul_relCommProbAt_one_one_top_top_eq_div H]; gcongr

/-- Subgroup-index upper bound stated against `commProb G`. -/
theorem relCommProbAt_one_one_top_le_index_mul_commProb [Finite G] (H : Subgroup G) (g : G) :
    relCommProbAt g 1 1 H ⊤ ≤ (H.index : ℚ) * commProb G := by
  simpa only [relCommProbAt_one_top_top] using relCommProbAt_one_one_top_le_index_mul H g

/-- Exact equality characterization for
`relCommProbAt g 1 1 H ⊤ ≤ H.index * relCommProbAt (1 : G) 1 1 ⊤ ⊤` in any finite group `G`:
equality holds iff `H = ⊤` and `g = 1`. -/
theorem relCommProbAt_one_one_top_eq_index_mul_iff [Finite G] (H : Subgroup G) (g : G) :
    relCommProbAt g 1 1 H ⊤ = (H.index : ℚ) * relCommProbAt (1 : G) 1 1 ⊤ ⊤ ↔
      H = ⊤ ∧ g = 1 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G; let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (⊤ : Subgroup G) := Fintype.ofFinite _
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hden : (Nat.card H : ℚ) * (Nat.card G : ℚ) ≠ 0 :=
      (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)).ne'
    have hcount_eq : commutatorSolutionCount g 1 1 H ⊤ =
        commutatorSolutionCount (1 : G) 1 1 ⊤ ⊤ := by
      rw [relCommProbAt_one_one_top_eq_div, index_mul_relCommProbAt_one_one_top_top_eq_div H,
        div_left_inj₀ hden] at heq; exact Nat.cast_injective heq
    have hg_count := le_antisymm (commutatorSolutionCount_one_one_top_top_le_one g)
      (hcount_eq ▸ commutatorSolutionCount_one_one_top_le_top_top H g)
    have hg1 : g = 1 := by
      rw [one_one_top_eq_commTwistCount_one, one_one_top_eq_commTwistCount_one,
        commTwistCount_eq_sum, commTwistCount_eq_sum] at hg_count
      simp only [one_mul] at hg_count
      have hdiff : ∑ x : (⊤ : Subgroup G),
          (Nat.card {y : G // ⁅(x : G), y⁆ = 1} - Nat.card {y : G // ⁅(x : G), y⁆ = g}) = 0 := by
        have hsum_add := Finset.sum_congr (s₁ := (Finset.univ : Finset (⊤ : Subgroup G))) rfl
          fun x _ ↦ Nat.sub_add_cancel (card_comm_eq_le_one (x : G) g)
        rw [Finset.sum_add_distrib] at hsum_add; omega
      have h1_eq := Finset.sum_eq_zero_iff.mp hdiff (1 : (⊤ : Subgroup G)) (Finset.mem_univ _)
      simp only [OneMemClass.coe_one] at h1_eq
      have hpos1 : 0 < Nat.card {y : G // ⁅(1 : G), y⁆ = 1} :=
        Finite.card_pos_iff.mpr ⟨⟨1, commutatorElement_one_left (1 : G)⟩⟩
      have hposg : 0 < Nat.card {y : G // ⁅(1 : G), y⁆ = g} := by
        have := card_comm_eq_le_one (1 : G) g; omega
      obtain ⟨y, hy⟩ := Finite.card_pos_iff.mp hposg
      rw [commutatorElement_one_left] at hy; exact hy.symm
    subst hg1; refine ⟨?_, rfl⟩
    rw [Subgroup.eq_top_iff']; intro x; by_contra hx
    rw [one_one_top_eq_commTwistCount_one, one_one_top_eq_commTwistCount_one,
      commTwistCount_eq_sum, commTwistCount_eq_sum] at hcount_eq
    simp only [one_mul] at hcount_eq
    have hin := sum_subtype_filter_mem H (fun u ↦ Nat.card {y : G // ⁅u, y⁆ = 1})
    have htop_sum : ∑ u : (⊤ : Subgroup G), Nat.card {y : G // ⁅(u : G), y⁆ = 1} =
        ∑ u : G, Nat.card {y : G // ⁅u, y⁆ = 1} :=
      Fintype.sum_equiv (Subgroup.topEquiv (G := G)).toEquiv _ _ fun _ ↦ rfl
    rw [hin, htop_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ H)
      (fun u ↦ Nat.card {y : G // ⁅u, y⁆ = 1}), eq_comm, add_eq_left] at hcount_eq
    have hx_zero :=
      Finset.sum_eq_zero_iff.mp hcount_eq x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    have hx_pos : 0 < Nat.card {y : G // ⁅x, y⁆ = 1} :=
      Finite.card_pos_iff.mpr ⟨⟨1, commutatorElement_one_right x⟩⟩
    omega
  · rintro ⟨rfl, rfl⟩; rw [Subgroup.index_top, Nat.cast_one, one_mul]

/-- At `g = 1`, `relCommProbAt (1 : G) 1 1 H ⊤ = H.index * relCommProbAt (1 : G) 1 1 ⊤ ⊤`
iff `H = ⊤`. -/
theorem relCommProbAt_one_one_one_top_eq_index_mul_iff [Finite G] (H : Subgroup G) :
    relCommProbAt (1 : G) 1 1 H ⊤ = (H.index : ℚ) * relCommProbAt (1 : G) 1 1 ⊤ ⊤ ↔ H = ⊤ := by
  simpa only [and_true] using relCommProbAt_one_one_top_eq_index_mul_iff H 1

/-- At `g = 1`, `relCommProbAt (1 : G) 1 1 H ⊤ = H.index * relCommProbAt (1 : G) 1 1 ⊤ ⊤`
iff all irreducible complex characters of `G` vanish outside `H`. -/
theorem relCommProbAt_one_one_one_top_eq_index_mul_iff_forall_irreducibleCharacter_eq_zero
    [Finite G] (H : Subgroup G) :
    relCommProbAt (1 : G) 1 1 H ⊤ = (H.index : ℚ) * relCommProbAt (1 : G) 1 1 ⊤ ⊤ ↔
      ∀ (i : Fin (Nat.card (ConjClasses G))) (x : G), x ∉ H →
        TauCeti.irreducibleCharacter ℂ i x = 0 :=
  (relCommProbAt_one_one_one_top_eq_index_mul_iff H).trans
    (forall_irreducibleCharacter_eq_zero_of_notMem_iff H).symm

end IndexBound

/-! ### Sharpness and boundary witnesses -/

open DihedralGroup

/-- All irreducible complex characters of `DihedralGroup 3` vanish outside `⊤` (vacuously). -/
theorem forall_irreducibleCharacter_notMem_top_three :
    ∀ (i : Fin (Nat.card (ConjClasses (DihedralGroup 3)))) (x : DihedralGroup 3),
      x ∉ (⊤ : Subgroup (DihedralGroup 3)) → TauCeti.irreducibleCharacter ℂ i x = 0 :=
  (forall_irreducibleCharacter_eq_zero_of_notMem_iff ⊤).mpr rfl

/-- Counterexample to the unrestricted backward implication of the probability-index equality
criterion: on `DihedralGroup 3` with `H = ⊤` and `g = DihedralGroup.r 1 ∈ _root_.commutator
(DihedralGroup 3)`, all irreducible characters vanish outside `⊤` while
`relCommProbAt (DihedralGroup.r 1) 1 1 ⊤ ⊤ ≠ H.index * relCommProbAt 1 1 1 ⊤ ⊤`. -/
theorem relCommProbAt_r_one_one_top_three_ne_index_mul :
    relCommProbAt (DihedralGroup.r (1 : ZMod 3)) 1 1 ⊤ ⊤ ≠
      ((⊤ : Subgroup (DihedralGroup 3)).index : ℚ) *
        relCommProbAt (1 : DihedralGroup 3) 1 1 ⊤ ⊤ := by
  intro h; have hr : DihedralGroup.r (1 : ZMod 3) = 1 :=
    ((relCommProbAt_one_one_top_eq_index_mul_iff
      (⊤ : Subgroup (DihedralGroup 3)) (DihedralGroup.r 1)).mp h).2; cases hr

/-- Without normality of `H`, `g ↦ (commutatorSolutionCount g 1 1 H ⊤ : ℂ)` fails even to be a
class function: on `Equiv.Perm (Fin 4)` with `H = Subgroup.zpowers (Equiv.swap 0 1)`, the
conjugate elements `Equiv.swap 0 1 * Equiv.swap 2 3` and `Equiv.swap 0 2 * Equiv.swap 1 3` have
positive vs. zero solution counts. -/
theorem commutatorSolutionCount_swap_not_mem_classFunction :
    (fun g : Equiv.Perm (Fin 4) ↦ (commutatorSolutionCount g 1 1
        (Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1)) ⊤ : ℂ)) ∉
      TauCeti.ClassFunction ℂ (Equiv.Perm (Fin 4)) := by
  let s : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let H : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.zpowers s
  let g₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let g₂ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let c : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  have hconj : c * g₁ * c⁻¹ = g₂ := by decide
  have hpos : 0 < commutatorSolutionCount g₁ 1 1 H ⊤ := by
    rw [commutatorSolutionCount_def]
    refine Finite.card_pos_iff.mpr ⟨⟨(fun _ ↦ ⟨s, Subgroup.mem_zpowers s⟩,
      fun _ ↦ ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Subgroup.mem_top _⟩), ?_⟩⟩
    rw [iteratedTupleComm_one_one]; decide
  have hzero : commutatorSolutionCount g₂ 1 1 H ⊤ = 0 := by
    rw [commutatorSolutionCount_def, Nat.card_eq_zero]; left; rw [isEmpty_subtype]
    intro p hp; rw [iteratedTupleComm_one_one] at hp
    have hs2 : s ^ 2 = 1 := by decide
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (p.1 0).2
    have hcases : (p.1 0 : Equiv.Perm (Fin 4)) = 1 ∨ (p.1 0 : Equiv.Perm (Fin 4)) = s := by
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left; rw [← hk, ← two_mul, zpow_mul, show s ^ (2 : ℤ) = 1 from hs2, one_zpow]
      · right; rw [← hk, zpow_add, zpow_one, zpow_mul, show s ^ (2 : ℤ) = 1 from hs2,
          one_zpow, one_mul]
    rcases hcases with h1 | hs_eq
    · have hp1 : (1 : Equiv.Perm (Fin 4)) = g₂ := by
        simpa only [h1, commutatorElement_one_left] using hp
      revert hp1; decide
    · have hconj_s : (p.2 0 : Equiv.Perm (Fin 4)) * s⁻¹ * (p.2 0 : Equiv.Perm (Fin 4))⁻¹ =
          s⁻¹ * g₂ := eq_inv_mul_of_mul_eq (by
        simpa only [hs_eq, commutatorElement_def, mul_assoc] using hp)
      have hord_lhs : ((p.2 0 : Equiv.Perm (Fin 4)) * s⁻¹ *
          (p.2 0 : Equiv.Perm (Fin 4))⁻¹) ^ 2 = 1 := by
        have hs_sq : s⁻¹ ^ 2 = 1 := by decide
        rw [conj_pow, hs_sq, mul_one, mul_inv_cancel]
      have hord_rhs : (s⁻¹ * g₂) ^ 2 ≠ 1 := by decide
      exact hord_rhs (hconj_s ▸ hord_lhs)
  intro hmem; have heq := (TauCeti.ClassFunction.mem_iff.mp hmem) g₁ c
  rw [hconj, hzero, Nat.cast_zero, eq_comm, Nat.cast_eq_zero] at heq
  have h0 : commutatorSolutionCount g₁ 1 1 H ⊤ = 0 := heq; omega

/-- Without normality of `H`, `g ↦ (commutatorSolutionCount g 1 1 H ⊤ : ℂ)` fails to be the
character of any representation on `Equiv.Perm (Fin 4)` with
`H = Subgroup.zpowers (Equiv.swap 0 1)`. -/
theorem not_exists_fdRep_character_eq_commutatorSolutionCount_swap :
    ¬ ∃ W : FDRep ℂ (Equiv.Perm (Fin 4)), ∀ g : Equiv.Perm (Fin 4),
      W.character g = (commutatorSolutionCount g 1 1
        (Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1)) ⊤ : ℂ) := by
  rintro ⟨W, hW⟩; refine commutatorSolutionCount_swap_not_mem_classFunction ?_
  have hfun : (fun g : Equiv.Perm (Fin 4) ↦ (commutatorSolutionCount g 1 1
        (Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1)) ⊤ : ℂ)) =
      (TauCeti.ClassFunction.ofFDRep W : Equiv.Perm (Fin 4) → ℂ) :=
    funext fun g ↦ (hW g).symm.trans (TauCeti.ClassFunction.ofFDRep_apply W g).symm
  exact hfun ▸ (TauCeti.ClassFunction.ofFDRep W).2


end Papers.arxiv_1004_0934
