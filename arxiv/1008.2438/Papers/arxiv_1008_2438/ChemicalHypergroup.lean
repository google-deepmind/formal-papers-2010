module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bijan Davvaz and Akbar Dehghan-Nezhad,
"Chemical Examples in Hypergroups", arXiv:1008.2438 (v2), https://arxiv.org/abs/1008.2438v2
(Ratio Mathematica, Numero 14, 2003, 71-74). Original paper copyright (c) 2003-2010 the
author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.Hyperstructure.HvGroup
public import Mathlib.Data.Fintype.Card

/-!
# Chemical Hypergroups from Diatomic Chain Reactions

Lean 4 formalization of Bijan Davvaz and Akbar Dehghan-Nezhad, *Chemical Examples in Hypergroups*
(`arXiv:1008.2438v2`, *Ratio Mathematica* 14, 2003, 71–74;
`main.tex`).

For a diatomic chain reaction $A_2 + B_2 \leftrightarrow 2AB$ with radicals $A^o, B^o$, the
five-species set $\mathcal{H} = \{A^o, B^o, A_2, B_2, AB\}$ carries the Table 1 hyperaddition.
We formalize Table 1 verbatim, prove its stoichiometric atom-count characterization, establish
strict associativity, commutativity, totality, reproductivity, multivaluedness, and nonexistence
of a scalar identity, classify all subhypergroups, construct the hydrogen–halogen family
$A = H, B \in \{F, Cl, Br, I\}$, and analyze the printed $B = I$ table.

## Main declarations

- `DiatomicSpecies`, `card_diatomicSpecies`, `DiatomicSpecies.reactionHadd`,
  `DiatomicSpecies.instHyperAdd`, `DiatomicSpecies.countA`, `DiatomicSpecies.countB`,
  `DiatomicSpecies.mem_hadd_iff_count_le`: Table 1 carrier, hyperaddition, and stoichiometry.
- `DiatomicSpecies.instAddMartyHypergroup`, `DiatomicSpecies.instAddHvGroup`,
  `isHvGroup_diatomicSpecies`, `isMartyHypergroup_diatomicSpecies`, `isComm_diatomicSpecies`,
  `DiatomicSpecies.hadd_nontrivial`, `not_exists_isScalarId_diatomicSpecies`: hypergroup
  structure, multivaluedness, nonexistence of scalar identity, and the three sample calculations.
- `subH1`, `subH2`, `addHvSubgroupH1`, `addHvSubgroupH2`,
  `isAddSubhypergroup_univ_diatomic`, `not_forall_isAddSubhypergroup_eq_subH1_or_subH2`,
  `isAddSubhypergroup_diatomic_iff`, `isAddSubhypergroup_diatomic_and_ne_univ_iff`,
  `addHvSubgroup_diatomic_eq_or_top`, `addHvSubgroup_diatomic_ne_top_iff`: full and proper
  subhypergroup classifications.
- `Halogen`, `HydrogenHalogenSpecies`, `hydrogenHalogenToDiatomic`,
  `HydrogenHalogenSpecies.instHyperAdd`, `hydrogenHalogenEquiv`,
  `isHvGroup_hydrogenHalogenSpecies`, `isComm_hydrogenHalogenSpecies`, `hydrogenSubH1`,
  `hydrogenSubH2`, `isAddSubhypergroup_hydrogen_iff`,
  `isAddSubhypergroup_hydrogen_and_ne_univ_iff`: hydrogen–halogen hypergroups for
  $X \in \{F, Cl, Br, I\}$.
- `printedHydrogenIodineHadd`, `printedHydrogenIodineHadd_eq_hadd_iff`,
  `molH2_notMem_hopRight_printedHydrogenIodineHadd`,
  `not_isReproductive_printedHydrogenIodineHadd`, `not_isComm_printedHydrogenIodineHadd`,
  `not_isSubhypergroup_printedHydrogenIodineHadd`,
  `not_isHvGroup_printedHydrogenIodineHadd`: exact cell comparison and structural properties of
  the printed $B = I$ table.

## Source correspondence

- Specification file: `main.tex`
  - Section 1.1 (`main.tex` lines 37–69): `Hyperop.IsHvGroup`, `AddHvGroup`, `AddMartyHypergroup`,
    `Hyperop.IsSubhypergroup`, `IsAddSubhypergroup`, `AddHvSubgroup`.
  - Section 2.b (`main.tex` lines 112–128): `Halogen`.
  - Section 3, Table 1 (`main.tex` lines 134–160): `DiatomicSpecies`,
    `DiatomicSpecies.reactionHadd`, `DiatomicSpecies.instHyperAdd`.
  - Section 3, Theorem & calculations (`main.tex` lines 162–188): `isHvGroup_diatomicSpecies`,
    `isMartyHypergroup_diatomicSpecies`, `isComm_diatomicSpecies`, and sample ternary identities.
  - Section 3, Corollary (`main.tex` lines 190–191): `subH1`, `subH2`,
    `isAddSubhypergroup_diatomic_iff`, `isAddSubhypergroup_diatomic_and_ne_univ_iff`,
    `not_forall_isAddSubhypergroup_eq_subH1_or_subH2`.
  - Section 3, Hydrogen–Halogen & $B = I$ table (`main.tex` lines 192–205):
    `HydrogenHalogenSpecies`, `hydrogenHalogenEquiv`, `printedHydrogenIodineHadd`,
    `printedHydrogenIodineHadd_eq_hadd_iff`, `not_isHvGroup_printedHydrogenIodineHadd`.

## Formalization Notes

See `Papers/arxiv_1008_2438/README.md` (`## Formalization Notes`) for full details.

1. **Strict associativity and commutativity**: Section 3 (line 162) states only that
   $(\mathcal{H}, +)$ is an $H_v$-group. Table 1 satisfies strict associativity
   `(a + b) + c = a + (b + c)` and commutativity `x + y = y + x`, making $(\mathcal{H}, +)$ a
   commutative Marty hypergroup (`isMartyHypergroup_diatomicSpecies`, `isComm_diatomicSpecies`).
2. **Improper subhypergroup omitted in the Corollary**: Section 3 (lines 190–191) states that
   $\mathcal{H}_1 = \{A^o, A_2\}$ and $\mathcal{H}_2 = \{B^o, B_2\}$ are the only subhypergroups
   (also typesetting $A^0, B^0$ for $A^o, B^o$). Under Section 1.1 (lines 66–68), `Set.univ` is
   also a subhypergroup (`isAddSubhypergroup_univ_diatomic`), refuting the unguarded claim
   (`not_forall_isAddSubhypergroup_eq_subH1_or_subH2`), while `subH1` and `subH2` are the unique
   proper subhypergroups (`isAddSubhypergroup_diatomic_and_ne_univ_iff`).
3. **Printed $B = I$ table discrepancies**: Four cells in Section 3 (lines 196–203) differ from
   the $A = H, B = I$ specialization of Table 1 (`printedHydrogenIodineHadd_eq_hadd_iff`):
   `(H_2, I^o)` prints `I_2` for `H_2`, `(I_2, I^o)` and `(I_2, I_2)` print `H^o` for `I^o`, and
   `(HI, I_2)` prints `H_2` for `I_2`. Hence the printed table omits `H_2` from the `I^o` column
   (`molH2_notMem_hopRight_printedHydrogenIodineHadd`), is non-commutative
   (`not_isComm_printedHydrogenIodineHadd`), fails closure on `{I^o, I_2}`
   (`not_isSubhypergroup_printedHydrogenIodineHadd`), and is not an $H_v$-group
   (`not_isHvGroup_printedHydrogenIodineHadd`).
-/

@[expose] public section

namespace Papers.arxiv_1008_2438

/-! ### Part 1: Diatomic Chain-Reaction Hypergroup `DiatomicSpecies` -/

/-- The five chemical species participating in the diatomic chain reaction `A₂ + B₂ ↔ 2AB`:
free radicals `A^o`, `B^o` and diatomic molecules `A₂`, `B₂`, `AB`. -/
inductive DiatomicSpecies : Type
  /-- Free radical `A^o`. -/
  | radA
  /-- Free radical `B^o`. -/
  | radB
  /-- Homonuclear diatomic molecule `A₂`. -/
  | molA2
  /-- Homonuclear diatomic molecule `B₂`. -/
  | molB2
  /-- Heteronuclear diatomic molecule `AB`. -/
  | molAB
  deriving DecidableEq

namespace DiatomicSpecies

/-- Default inhabited instance choosing `radA` on `DiatomicSpecies`. -/
instance instInhabited : Inhabited DiatomicSpecies := ⟨.radA⟩

/-- `DiatomicSpecies` has at least two distinct elements (`radA ≠ radB`). -/
instance instNontrivial : Nontrivial DiatomicSpecies :=
  ⟨⟨.radA, .radB, fun h ↦ by cases h⟩⟩

/-- Canonical `Fintype` instance listing all five diatomic species. -/
instance instFintype : Fintype DiatomicSpecies where
  elems := {.radA, .radB, .molA2, .molB2, .molAB}
  complete x := by cases x <;> simp

end DiatomicSpecies

/-- The cardinality of `DiatomicSpecies` is `5`. -/
@[simp] theorem card_diatomicSpecies : Fintype.card DiatomicSpecies = 5 := by
  let e : DiatomicSpecies ≃ Fin 5 :=
    { toFun := fun | .radA => 0 | .radB => 1 | .molA2 => 2 | .molB2 => 3 | .molAB => 4
      invFun := fun
        | ⟨0, _⟩ => .radA | ⟨1, _⟩ => .radB | ⟨2, _⟩ => .molA2 | ⟨3, _⟩ => .molB2
        | ⟨4, _⟩ => .molAB
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun ⟨k, hk⟩ ↦ match k, hk with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl | _ + 5, hn => absurd hn (by omega) }
  exact (Fintype.card_congr e).trans (Fintype.card_fin 5)

namespace DiatomicSpecies

/-- The 25-entry binary reaction hyperaddition on `DiatomicSpecies`, defined directly from
every cell of the `A₂ + B₂ ↔ 2AB` reaction table. -/
def reactionHadd : DiatomicSpecies → DiatomicSpecies → Set DiatomicSpecies
  | .radA, .radA   => {.radA, .molA2}
  | .radA, .radB   => {.radA, .radB, .molAB}
  | .radA, .molA2  => {.radA, .molA2}
  | .radA, .molB2  => {.radA, .molB2, .radB, .molAB}
  | .radA, .molAB  => {.radA, .molAB, .molA2, .radB}
  | .radB, .radA   => {.radA, .radB, .molAB}
  | .radB, .radB   => {.radB, .molB2}
  | .radB, .molA2  => {.radA, .radB, .molAB, .molA2}
  | .radB, .molB2  => {.radB, .molB2}
  | .radB, .molAB  => {.radA, .radB, .molAB, .molB2}
  | .molA2, .radA  => {.radA, .molA2}
  | .molA2, .radB  => {.radA, .radB, .molAB, .molA2}
  | .molA2, .molA2 => {.radA, .molA2}
  | .molA2, .molB2 => {.radA, .radB, .molA2, .molB2, .molAB}
  | .molA2, .molAB => {.radA, .radB, .molA2, .molAB}
  | .molB2, .radA  => {.radA, .radB, .molB2, .molAB}
  | .molB2, .radB  => {.radB, .molB2}
  | .molB2, .molA2 => {.radA, .radB, .molA2, .molB2, .molAB}
  | .molB2, .molB2 => {.radB, .molB2}
  | .molB2, .molAB => {.radA, .radB, .molB2, .molAB}
  | .molAB, .radA  => {.radA, .molAB, .molA2, .radB}
  | .molAB, .radB  => {.radA, .radB, .molAB, .molB2}
  | .molAB, .molA2 => {.radA, .radB, .molA2, .molAB}
  | .molAB, .molB2 => {.radA, .radB, .molB2, .molAB}
  | .molAB, .molAB => {.radA, .radB, .molA2, .molB2, .molAB}

/-- `HyperAdd` instance on `DiatomicSpecies` given by `reactionHadd`. -/
instance instHyperAdd : HyperAdd DiatomicSpecies := ⟨reactionHadd⟩

/-- Definitional unfolding of `HyperAdd.hadd` on `DiatomicSpecies`. -/
lemma hadd_def (x y : DiatomicSpecies) : HyperAdd.hadd x y = reactionHadd x y := rfl

@[simp] lemma hadd_radA_radA : HyperAdd.hadd radA radA = {.radA, .molA2} := rfl
@[simp] lemma hadd_radA_radB : HyperAdd.hadd radA radB = {.radA, .radB, .molAB} := rfl
@[simp] lemma hadd_radA_molA2 : HyperAdd.hadd radA molA2 = {.radA, .molA2} := rfl
@[simp] lemma hadd_radA_molB2 : HyperAdd.hadd radA molB2 = {.radA, .molB2, .radB, .molAB} := rfl
@[simp] lemma hadd_radA_molAB : HyperAdd.hadd radA molAB = {.radA, .molAB, .molA2, .radB} := rfl
@[simp] lemma hadd_radB_radA : HyperAdd.hadd radB radA = {.radA, .radB, .molAB} := rfl
@[simp] lemma hadd_radB_radB : HyperAdd.hadd radB radB = {.radB, .molB2} := rfl
@[simp] lemma hadd_radB_molA2 : HyperAdd.hadd radB molA2 = {.radA, .radB, .molAB, .molA2} := rfl
@[simp] lemma hadd_radB_molB2 : HyperAdd.hadd radB molB2 = {.radB, .molB2} := rfl
@[simp] lemma hadd_radB_molAB : HyperAdd.hadd radB molAB = {.radA, .radB, .molAB, .molB2} := rfl
@[simp] lemma hadd_molA2_radA : HyperAdd.hadd molA2 radA = {.radA, .molA2} := rfl
@[simp] lemma hadd_molA2_radB : HyperAdd.hadd molA2 radB = {.radA, .radB, .molAB, .molA2} := rfl
@[simp] lemma hadd_molA2_molA2 : HyperAdd.hadd molA2 molA2 = {.radA, .molA2} := rfl
@[simp] lemma hadd_molA2_molB2 :
    HyperAdd.hadd molA2 molB2 = {.radA, .radB, .molA2, .molB2, .molAB} := rfl
@[simp] lemma hadd_molA2_molAB : HyperAdd.hadd molA2 molAB = {.radA, .radB, .molA2, .molAB} := rfl
@[simp] lemma hadd_molB2_radA : HyperAdd.hadd molB2 radA = {.radA, .radB, .molB2, .molAB} := rfl
@[simp] lemma hadd_molB2_radB : HyperAdd.hadd molB2 radB = {.radB, .molB2} := rfl
@[simp] lemma hadd_molB2_molA2 :
    HyperAdd.hadd molB2 molA2 = {.radA, .radB, .molA2, .molB2, .molAB} := rfl
@[simp] lemma hadd_molB2_molB2 : HyperAdd.hadd molB2 molB2 = {.radB, .molB2} := rfl
@[simp] lemma hadd_molB2_molAB : HyperAdd.hadd molB2 molAB = {.radA, .radB, .molB2, .molAB} := rfl
@[simp] lemma hadd_molAB_radA : HyperAdd.hadd molAB radA = {.radA, .molAB, .molA2, .radB} := rfl
@[simp] lemma hadd_molAB_radB : HyperAdd.hadd molAB radB = {.radA, .radB, .molAB, .molB2} := rfl
@[simp] lemma hadd_molAB_molA2 : HyperAdd.hadd molAB molA2 = {.radA, .radB, .molA2, .molAB} := rfl
@[simp] lemma hadd_molAB_molB2 : HyperAdd.hadd molAB molB2 = {.radA, .radB, .molB2, .molAB} := rfl
@[simp] lemma hadd_molAB_molAB :
    HyperAdd.hadd molAB molAB = {.radA, .radB, .molA2, .molB2, .molAB} := rfl

/-- Number of `A`-atoms in a species of `DiatomicSpecies`. -/
def countA : DiatomicSpecies → ℕ
  | .radA => 1 | .radB => 0 | .molA2 => 2 | .molB2 => 0 | .molAB => 1

/-- Number of `B`-atoms in a species of `DiatomicSpecies`. -/
def countB : DiatomicSpecies → ℕ
  | .radA => 0 | .radB => 1 | .molA2 => 0 | .molB2 => 2 | .molAB => 1

@[simp] lemma countA_radA : countA .radA = 1 := rfl
@[simp] lemma countA_radB : countA .radB = 0 := rfl
@[simp] lemma countA_molA2 : countA .molA2 = 2 := rfl
@[simp] lemma countA_molB2 : countA .molB2 = 0 := rfl
@[simp] lemma countA_molAB : countA .molAB = 1 := rfl
@[simp] lemma countB_radA : countB .radA = 0 := rfl
@[simp] lemma countB_radB : countB .radB = 1 := rfl
@[simp] lemma countB_molA2 : countB .molA2 = 0 := rfl
@[simp] lemma countB_molB2 : countB .molB2 = 2 := rfl
@[simp] lemma countB_molAB : countB .molAB = 1 := rfl

/-- The stoichiometric atom-count map `(countA, countB)` is injective on `DiatomicSpecies`. -/
theorem countPair_injective :
    Function.Injective (fun x : DiatomicSpecies ↦ (countA x, countB x)) := by
  intro x y h
  cases x <;> cases y <;> simp at h ⊢

/-- Exact image characterization of `(countA, countB)`: a pair `(a, b)` realizes a species in
`DiatomicSpecies` iff `(a ≠ 0 ∨ b ≠ 0)` and `a + b ≤ 2`. -/
theorem exists_countA_countB_iff {a b : ℕ} :
    (∃ x : DiatomicSpecies, countA x = a ∧ countB x = b) ↔ (a ≠ 0 ∨ b ≠ 0) ∧ a + b ≤ 2 := by
  constructor
  · rintro ⟨x, rfl, rfl⟩
    cases x <;> simp
  · rintro ⟨hab, hsum⟩
    rcases a with _ | _ | _
    · rcases b with _ | _ | _
      · simp at hab
      · exact ⟨.radB, rfl, rfl⟩
      · exact ⟨.molB2, rfl, by simp; omega⟩
    · rcases b with _ | _
      · exact ⟨.radA, rfl, rfl⟩
      · exact ⟨.molAB, rfl, by simp; omega⟩
    · rcases b with _ | _
      · exact ⟨.molA2, by simp; omega, rfl⟩
      · omega

private lemma count_pos_and_sum_le (x : DiatomicSpecies) :
    (countA x ≠ 0 ∨ countB x ≠ 0) ∧ countA x + countB x ≤ 2 :=
  exists_countA_countB_iff.mp ⟨x, rfl, rfl⟩

/-- Intrinsic stoichiometric characterization of Table 1: `z ∈ x + y` iff both `A`-atom and
`B`-atom counts of `z` are bounded by the combined atom counts of `x` and `y`. -/
@[grind =] theorem mem_hadd_iff_count_le {x y z : DiatomicSpecies} :
    z ∈ HyperAdd.hadd x y ↔ countA z ≤ countA x + countA y ∧ countB z ≤ countB x + countB y := by
  cases x <;> cases y <;> cases z <;> simp

/-- Every binary hypersum `x + y` contains its left reactant `x`. -/
theorem left_mem_hadd (x y : DiatomicSpecies) : x ∈ HyperAdd.hadd x y :=
  mem_hadd_iff_count_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩

/-- Every binary hypersum `x + y` contains its right reactant `y`. -/
theorem right_mem_hadd (x y : DiatomicSpecies) : y ∈ HyperAdd.hadd x y :=
  mem_hadd_iff_count_le.mpr ⟨Nat.le_add_left _ _, Nat.le_add_left _ _⟩

/-- Hyperaddition on `DiatomicSpecies` is commutative: `x + y = y + x`. -/
theorem hadd_comm (x y : DiatomicSpecies) : HyperAdd.hadd x y = HyperAdd.hadd y x := by
  ext z
  simp only [mem_hadd_iff_count_le]
  rw [Nat.add_comm (countA x), Nat.add_comm (countB x)]

/-- Every binary hypersum `x + y` in `DiatomicSpecies` is nonempty. -/
theorem hadd_nonempty (x y : DiatomicSpecies) : (HyperAdd.hadd x y).Nonempty :=
  ⟨x, left_mem_hadd x y⟩

/-- Three-fold stoichiometric characterization for `(a + b) + c` in `DiatomicSpecies`. -/
theorem mem_haddRight_hadd_iff_count_le {a b c z : DiatomicSpecies} :
    z ∈ haddRight (HyperAdd.hadd a b) c ↔
      countA z ≤ countA a + countA b + countA c ∧
        countB z ≤ countB a + countB b + countB c := by
  rw [mem_haddRight_iff]
  constructor
  · rintro ⟨u, hu, hzu⟩
    rw [mem_hadd_iff_count_le] at hu hzu
    omega
  · rintro ⟨hA, hB⟩
    let a' := min (countA a + countA b) (countA z)
    let b' := min (countB a + countB b) (countB z)
    by_cases hnz : a' ≠ 0 ∨ b' ≠ 0
    · have hsum : a' + b' ≤ 2 :=
        (Nat.add_le_add (Nat.min_le_right _ _) (Nat.min_le_right _ _)).trans
          (count_pos_and_sum_le z).2
      obtain ⟨u, huA, huB⟩ := exists_countA_countB_iff.mpr ⟨hnz, hsum⟩
      refine ⟨u, mem_hadd_iff_count_le.mpr ?_, mem_hadd_iff_count_le.mpr ?_⟩
      · exact ⟨huA ▸ Nat.min_le_left _ _, huB ▸ Nat.min_le_left _ _⟩
      · rw [huA, huB]
        exact ⟨by omega, by omega⟩
    · have ha' : a' = 0 := by tauto
      have hb' : b' = 0 := by tauto
      refine ⟨a, left_mem_hadd a b, mem_hadd_iff_count_le.mpr ⟨?_, ?_⟩⟩
      · rcases (by simpa [a'] using ha' : countA a + countA b = 0 ∨ countA z = 0) with h0 | h0 <;>
          omega
      · rcases (by simpa [b'] using hb' : countB a + countB b = 0 ∨ countB z = 0) with h0 | h0 <;>
          omega

/-- Three-fold stoichiometric characterization for `a + (b + c)` in `DiatomicSpecies`. -/
theorem mem_haddLeft_hadd_iff_count_le {a b c z : DiatomicSpecies} :
    z ∈ haddLeft a (HyperAdd.hadd b c) ↔
      countA z ≤ countA a + countA b + countA c ∧
        countB z ≤ countB a + countB b + countB c := by
  have hcomm : haddLeft a (HyperAdd.hadd b c) = haddRight (HyperAdd.hadd b c) a := by
    ext w; simp only [mem_haddLeft_iff, mem_haddRight_iff, hadd_comm]
  rw [hcomm, mem_haddRight_hadd_iff_count_le]
  constructor <;> rintro ⟨hA, hB⟩ <;> exact ⟨by omega, by omega⟩

/-- Hyperaddition on `DiatomicSpecies` is strictly associative: `(a + b) + c = a + (b + c)`. -/
theorem hadd_assoc (a b c : DiatomicSpecies) :
    haddRight (HyperAdd.hadd a b) c = haddLeft a (HyperAdd.hadd b c) := by
  ext z; simp only [mem_haddRight_hadd_iff_count_le, mem_haddLeft_hadd_iff_count_le]

/-- Left reproductivity `a + DiatomicSpecies = DiatomicSpecies`. -/
theorem reprod_left (a : DiatomicSpecies) : haddLeft a Set.univ = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun z ↦ mem_haddLeft_iff.mpr ⟨z, Set.mem_univ z, right_mem_hadd a z⟩

/-- Right reproductivity `DiatomicSpecies + a = DiatomicSpecies`. -/
theorem reprod_right (a : DiatomicSpecies) : haddRight Set.univ a = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun z ↦ mem_haddRight_iff.mpr ⟨z, Set.mem_univ z, left_mem_hadd z a⟩

/-- `DiatomicSpecies` forms an additive Marty hypergroup under Table 1 hyperaddition. -/
instance instAddMartyHypergroup : AddMartyHypergroup DiatomicSpecies where
  hadd_nonempty := hadd_nonempty
  hadd_assoc := hadd_assoc
  reprod_left := reprod_left
  reprod_right := reprod_right

/-- `DiatomicSpecies` forms an additive Vougiouklis $H_v$-group (synthesized coherently from
`AddMartyHypergroup.instAddHvGroup`). -/
instance instAddHvGroup : AddHvGroup DiatomicSpecies := AddMartyHypergroup.instAddHvGroup

/-- Every binary hypersum `x + y` in `DiatomicSpecies` has at least two distinct elements. -/
theorem hadd_nontrivial (x y : DiatomicSpecies) : (HyperAdd.hadd x y).Nontrivial := by
  by_cases hxy : x = y
  · subst hxy
    cases x <;> first
      | exact ⟨.radA, left_mem_hadd _ _, .molA2, by simp, fun h ↦ by cases h⟩
      | exact ⟨.radB, left_mem_hadd _ _, .molB2, by simp, fun h ↦ by cases h⟩
      | exact ⟨.radA, by simp, .molA2, left_mem_hadd _ _, fun h ↦ by cases h⟩
      | exact ⟨.radB, by simp, .molB2, left_mem_hadd _ _, fun h ↦ by cases h⟩
      | exact ⟨.radA, by simp, .radB, by simp, fun h ↦ by cases h⟩
  · exact ⟨x, left_mem_hadd x y, y, right_mem_hadd x y, hxy⟩

end DiatomicSpecies

/-- `(DiatomicSpecies, +)` is a Vougiouklis $H_v$-group. -/
theorem isHvGroup_diatomicSpecies : Hyperop.IsHvGroup (HyperAdd.hadd (H := DiatomicSpecies)) :=
  AddHvGroup.isHvGroup

/-- `(DiatomicSpecies, +)` is a Marty hypergroup. -/
theorem isMartyHypergroup_diatomicSpecies :
    Hyperop.IsMartyHypergroup (HyperAdd.hadd (H := DiatomicSpecies)) :=
  AddMartyHypergroup.isMartyHypergroup

/-- Hyperaddition on `DiatomicSpecies` is commutative. -/
theorem isComm_diatomicSpecies : Hyperop.IsComm (HyperAdd.hadd (H := DiatomicSpecies)) :=
  DiatomicSpecies.hadd_comm

/-- `(DiatomicSpecies, +)` admits no two-sided scalar identity element. -/
theorem not_exists_isScalarId_diatomicSpecies :
    ¬∃ e : DiatomicSpecies, Hyperop.IsScalarId HyperAdd.hadd e := by
  rintro ⟨e, he⟩
  obtain ⟨a, ha, b, hb, hab⟩ := DiatomicSpecies.hadd_nontrivial e e
  rw [(Hyperop.isScalarId_iff.mp he e).1] at ha hb
  exact hab (ha.trans hb.symm)

/-! #### Illustrative Sample Calculations from the Proof -/

namespace DiatomicSpecies

/-- Explicit set literal form `{AB, A₂, A^o, B^o}` for `AB + A₂` in Sample 1. -/
theorem hadd_molAB_molA2_sample : HyperAdd.hadd molAB molA2 = {.molAB, .molA2, .radA, .radB} :=
  by ext z; cases z <;> simp

/-- Explicit set literal form `{A₂, B₂, A^o, B^o, AB}` for `A₂ + B₂` in Sample 1. -/
theorem hadd_molA2_molB2_sample :
    HyperAdd.hadd molA2 molB2 = {.molA2, .molB2, .radA, .radB, .molAB} := by ext z; cases z <;> simp

/-- All five diatomic species cover `Set.univ`. -/
theorem set_molB2_molAB_molA2_radA_radB_eq_univ :
    ({.molB2, .molAB, .molA2, .radA, .radB} : Set DiatomicSpecies) = Set.univ := by
  ext z; cases z <;> simp

/-- Left-associated evaluation `(AB + A₂) + B₂ = Set.univ` in Sample 1. -/
theorem haddRight_hadd_molAB_molA2_molB2 : haddRight (HyperAdd.hadd molAB molA2) molB2 = Set.univ :=
  by ext z; cases z <;> simp

/-- Right-associated evaluation `AB + (A₂ + B₂) = Set.univ` in Sample 1. -/
theorem haddLeft_molAB_hadd_molA2_molB2 : haddLeft molAB (HyperAdd.hadd molA2 molB2) = Set.univ :=
  by ext z; cases z <;> simp

/-- Explicit set literal form `{AB, A^o, A₂, B^o}` for `AB + A^o` in Sample 2. -/
theorem hadd_molAB_radA_sample : HyperAdd.hadd molAB radA = {.molAB, .radA, .molA2, .radB} := by
  ext z; cases z <;> simp

/-- Explicit set literal form `{A₂, A^o}` for `A^o + A^o` in Sample 2. -/
theorem hadd_radA_radA_sample : HyperAdd.hadd radA radA = {.molA2, .radA} := by
  ext z; cases z <;> simp

/-- Left-associated evaluation `(AB + A^o) + A^o = {A₂, A^o, AB, B^o}` in Sample 2. -/
theorem haddRight_hadd_molAB_radA_radA :
    haddRight (HyperAdd.hadd molAB radA) radA = {.molA2, .radA, .molAB, .radB} := by
  ext z; cases z <;> simp

/-- Right-associated evaluation `AB + (A^o + A^o) = {A₂, AB, A^o, B^o}` in Sample 2. -/
theorem haddLeft_molAB_hadd_radA_radA :
    haddLeft molAB (HyperAdd.hadd radA radA) = {.molA2, .molAB, .radA, .radB} := by
  ext z; cases z <;> simp

/-- Equality of the two 4-element sets in Sample 2. -/
theorem set_sample2_eq :
    ({.molA2, .radA, .molAB, .radB} : Set DiatomicSpecies) = {.molA2, .molAB, .radA, .radB} := by
  ext z; cases z <;> simp

/-- Explicit set literal form `{AB, A^o, A₂, B^o}` for `A₂ + B^o` in Sample 3. -/
theorem hadd_molA2_radB_sample : HyperAdd.hadd molA2 radB = {.molAB, .radA, .molA2, .radB} := by
  ext z; cases z <;> simp

/-- Explicit set literal form `{B₂, B^o}` for `B^o + B₂` in Sample 3. -/
theorem hadd_radB_molB2_sample : HyperAdd.hadd radB molB2 = {.molB2, .radB} := by
  ext z; cases z <;> simp

/-- Left-associated evaluation `(A₂ + B^o) + B₂ = Set.univ` in Sample 3. -/
theorem haddRight_hadd_molA2_radB_molB2 : haddRight (HyperAdd.hadd molA2 radB) molB2 = Set.univ :=
  by ext z; cases z <;> simp

/-- Right-associated evaluation `A₂ + (B^o + B₂) = Set.univ` in Sample 3. -/
theorem haddLeft_molA2_hadd_radB_molB2 : haddLeft molA2 (HyperAdd.hadd radB molB2) = Set.univ := by
  ext z; cases z <;> simp

end DiatomicSpecies

/-! ### Part 2: Subhypergroup Classification & Corollary -/

/-- The `A`-species proper subhypergroup `H₁ = {A^o, A₂}` of `DiatomicSpecies`. -/
def subH1 : Set DiatomicSpecies := {.radA, .molA2}

/-- The `B`-species proper subhypergroup `H₂ = {B^o, B₂}` of `DiatomicSpecies`. -/
def subH2 : Set DiatomicSpecies := {.radB, .molB2}

/-- The two proper subhypergroups `subH1` and `subH2` are distinct. -/
theorem subH1_ne_subH2 : subH1 ≠ subH2 := fun h ↦ by
  have : DiatomicSpecies.radA ∈ subH2 := h ▸ by simp [subH1]
  simp [subH2] at this

/-- `subH1` is a proper subset of `DiatomicSpecies`. -/
theorem subH1_ne_univ : subH1 ≠ Set.univ := fun h ↦ by
  have : DiatomicSpecies.radB ∈ subH1 := h ▸ trivial
  simp [subH1] at this

/-- `subH2` is a proper subset of `DiatomicSpecies`. -/
theorem subH2_ne_univ : subH2 ≠ Set.univ := fun h ↦ by
  have : DiatomicSpecies.radA ∈ subH2 := h ▸ trivial
  simp [subH2] at this

/-- `subH1 = {A^o, A₂}` is an additive subhypergroup of `DiatomicSpecies`. -/
theorem isAddSubhypergroup_subH1 : IsAddSubhypergroup subH1 := by
  rw [isAddSubhypergroup_iff]
  refine ⟨⟨.radA, by simp [subH1]⟩, fun a ha ↦ ?_⟩
  simp only [subH1, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl <;>
    exact ⟨by ext z; cases z <;> simp [subH1, mem_haddLeft_iff],
      by ext z; cases z <;> simp [subH1, mem_haddRight_iff]⟩

/-- `subH2 = {B^o, B₂}` is an additive subhypergroup of `DiatomicSpecies`. -/
theorem isAddSubhypergroup_subH2 : IsAddSubhypergroup subH2 := by
  rw [isAddSubhypergroup_iff]
  refine ⟨⟨.radB, by simp [subH2]⟩, fun a ha ↦ ?_⟩
  simp only [subH2, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl <;>
    exact ⟨by ext z; cases z <;> simp [subH2, mem_haddLeft_iff],
      by ext z; cases z <;> simp [subH2, mem_haddRight_iff]⟩

/-- Bundled `AddHvSubgroup` corresponding to `subH1 = {A^o, A₂}`. -/
def addHvSubgroupH1 : AddHvSubgroup DiatomicSpecies :=
  AddHvSubgroup.ofIsAddSubhypergroup subH1 isAddSubhypergroup_subH1

/-- Bundled `AddHvSubgroup` corresponding to `subH2 = {B^o, B₂}`. -/
def addHvSubgroupH2 : AddHvSubgroup DiatomicSpecies :=
  AddHvSubgroup.ofIsAddSubhypergroup subH2 isAddSubhypergroup_subH2

/-- Coercion of `addHvSubgroupH1` to `Set DiatomicSpecies` is `subH1`. -/
@[simp] theorem coe_addHvSubgroupH1 : (addHvSubgroupH1 : Set DiatomicSpecies) = subH1 := rfl

/-- Coercion of `addHvSubgroupH2` to `Set DiatomicSpecies` is `subH2`. -/
@[simp] theorem coe_addHvSubgroupH2 : (addHvSubgroupH2 : Set DiatomicSpecies) = subH2 := rfl

/-- The whole space `Set.univ : Set DiatomicSpecies` is an improper subhypergroup. -/
theorem isAddSubhypergroup_univ_diatomic : IsAddSubhypergroup (Set.univ : Set DiatomicSpecies) :=
  AddHvGroup.isAddSubhypergroup_univ

/-- Counterexample to the unguarded claim that `subH1` and `subH2` are the only subhypergroups
of `(DiatomicSpecies, +)`: `Set.univ` is a third subhypergroup. -/
theorem not_forall_isAddSubhypergroup_eq_subH1_or_subH2 :
    ¬∀ K : Set DiatomicSpecies, IsAddSubhypergroup K → K = subH1 ∨ K = subH2 := by
  intro h
  rcases h Set.univ isAddSubhypergroup_univ_diatomic with h1 | h2
  · exact subH1_ne_univ h1.symm
  · exact subH2_ne_univ h2.symm

/-- Complete classification of all subhypergroups of `(DiatomicSpecies, +)`: `K` is an additive
subhypergroup iff `K = subH1`, `K = subH2`, or `K = Set.univ`. -/
theorem isAddSubhypergroup_diatomic_iff {K : Set DiatomicSpecies} :
    IsAddSubhypergroup K ↔ K = subH1 ∨ K = subH2 ∨ K = Set.univ := by
  refine ⟨fun hK ↦ ?_, ?_⟩
  · have hsub {a b : DiatomicSpecies} (ha : a ∈ K) (hb : b ∈ K) :
        HyperAdd.hadd a b ⊆ K := hK.hadd_subset ha hb
    have h_radA_molA2 : .radA ∈ K ↔ .molA2 ∈ K :=
      ⟨fun h ↦ hsub h h (by simp), fun h ↦ hsub h h (by simp)⟩
    have h_radB_molB2 : .radB ∈ K ↔ .molB2 ∈ K :=
      ⟨fun h ↦ hsub h h (by simp), fun h ↦ hsub h h (by simp)⟩
    have huniv : (.molAB ∈ K ∨ (.radA ∈ K ∧ .radB ∈ K)) → K = Set.univ := by
      rintro (hAB | ⟨hA, hB⟩)
      · exact Set.eq_univ_iff_forall.mpr fun z ↦
          hsub hAB hAB (DiatomicSpecies.mem_hadd_iff_count_le.mpr (by cases z <;> simp))
      · exact Set.eq_univ_iff_forall.mpr fun z ↦
          hsub (h_radA_molA2.mp hA) (h_radB_molB2.mp hB)
            (DiatomicSpecies.mem_hadd_iff_count_le.mpr (by cases z <;> simp))
    by_cases hAB : .molAB ∈ K
    · exact .inr (.inr (huniv (.inl hAB)))
    · by_cases hA : .radA ∈ K
      · by_cases hB : .radB ∈ K
        · exact .inr (.inr (huniv (.inr ⟨hA, hB⟩)))
        · have hA2 : .molA2 ∈ K := h_radA_molA2.mp hA
          have hB2 : .molB2 ∉ K := fun h ↦ hB (h_radB_molB2.mpr h)
          exact .inl (by ext z; cases z <;> simp [subH1, hA, hA2, hB, hB2, hAB])
      · have hA2 : .molA2 ∉ K := fun h ↦ hA (h_radA_molA2.mpr h)
        obtain ⟨x, hx⟩ := hK.nonempty
        have hB : .radB ∈ K := by
          cases x <;> first | exact hx | exact h_radB_molB2.mpr hx |
            exact absurd hx hA | exact absurd hx hA2 | exact absurd hx hAB
        have hB2 : .molB2 ∈ K := h_radB_molB2.mp hB
        exact .inr (.inl (by ext z; cases z <;> simp [subH2, hA, hA2, hB, hB2, hAB]))
  · rintro (rfl | rfl | rfl)
    · exact isAddSubhypergroup_subH1
    · exact isAddSubhypergroup_subH2
    · exact isAddSubhypergroup_univ_diatomic

/-- Sharp proper-subhypergroup classification: `K` is a proper additive subhypergroup of
`DiatomicSpecies` iff `K = subH1` or `K = subH2`. -/
theorem isAddSubhypergroup_diatomic_and_ne_univ_iff {K : Set DiatomicSpecies} :
    IsAddSubhypergroup K ∧ K ≠ Set.univ ↔ K = subH1 ∨ K = subH2 := by
  rw [isAddSubhypergroup_diatomic_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl, hne⟩
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd rfl hne
  · rintro (rfl | rfl)
    · exact ⟨.inl rfl, subH1_ne_univ⟩
    · exact ⟨.inr (.inl rfl), subH2_ne_univ⟩

/-- Every bundled `AddHvSubgroup DiatomicSpecies` is `addHvSubgroupH1`,
`addHvSubgroupH2`, or `⊤`. -/
theorem addHvSubgroup_diatomic_eq_or_top (K : AddHvSubgroup DiatomicSpecies) :
    K = addHvSubgroupH1 ∨ K = addHvSubgroupH2 ∨ K = ⊤ := by
  have h := isAddSubhypergroup_diatomic_iff.mp K.isAddSubhypergroup
  simpa only [← SetLike.coe_set_eq, coe_addHvSubgroupH1, coe_addHvSubgroupH2,
    AddHvSubgroup.coe_top] using h

/-- A bundled `AddHvSubgroup DiatomicSpecies` is proper (`≠ ⊤`) iff it equals
`addHvSubgroupH1` or `addHvSubgroupH2`. -/
theorem addHvSubgroup_diatomic_ne_top_iff {K : AddHvSubgroup DiatomicSpecies} :
    K ≠ ⊤ ↔ K = addHvSubgroupH1 ∨ K = addHvSubgroupH2 := by
  have h := @isAddSubhypergroup_diatomic_and_ne_univ_iff (K : Set DiatomicSpecies)
  simpa only [K.isAddSubhypergroup, true_and, ne_eq, ← SetLike.coe_set_eq,
    AddHvSubgroup.coe_top, coe_addHvSubgroupH1, coe_addHvSubgroupH2] using h

/-! ### Part 3: Hydrogen–Halogen Hypergroups and Printed `B = I` Table -/

/-- The four halogens `F`, `Cl`, `Br`, `I`. -/
inductive Halogen : Type
  /-- Fluorine `F`. -/
  | F
  /-- Chlorine `Cl`. -/
  | Cl
  /-- Bromine `Br`. -/
  | Br
  /-- Iodine `I`. -/
  | I
  deriving DecidableEq

/-- Canonical `Fintype` instance on `Halogen`. -/
instance Halogen.instFintype : Fintype Halogen where
  elems := {.F, .Cl, .Br, .I}
  complete x := by cases x <;> simp

/-- The cardinality of `Halogen` is `4`. -/
@[simp] theorem card_halogen : Fintype.card Halogen = 4 := by
  let e : Halogen ≃ Fin 4 :=
    { toFun := fun | .F => 0 | .Cl => 1 | .Br => 2 | .I => 3
      invFun := fun | ⟨0, _⟩ => .F | ⟨1, _⟩ => .Cl | ⟨2, _⟩ => .Br | ⟨3, _⟩ => .I
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun ⟨k, hk⟩ ↦ match k, hk with
        | 0, _ | 1, _ | 2, _ | 3, _ => rfl
        | _ + 4, hn => absurd hn (by omega) }
  exact (Fintype.card_congr e).trans (Fintype.card_fin 4)

/-- The five chemical species in the hydrogen–halogen reaction `H₂ + X₂ ↔ 2HX` for
`X : Halogen`: radicals `H^o`, `X^o` and molecules `H₂`, `X₂`, `HX`. -/
inductive HydrogenHalogenSpecies (X : Halogen) : Type
  /-- Hydrogen radical `H^o`. -/
  | radH
  /-- Halogen radical `X^o`. -/
  | radX
  /-- Molecular hydrogen `H₂`. -/
  | molH2
  /-- Diatomic halogen molecule `X₂`. -/
  | molX2
  /-- Hydrogen halide `HX`. -/
  | molHX
  deriving DecidableEq

/-- Canonical species bijection identifying `HydrogenHalogenSpecies X` (`H^o, X^o, H₂, X₂, HX`)
with `DiatomicSpecies` (`A^o, B^o, A₂, B₂, AB`). -/
def hydrogenHalogenToDiatomic (X : Halogen) : HydrogenHalogenSpecies X ≃ DiatomicSpecies where
  toFun | .radH => .radA | .radX => .radB | .molH2 => .molA2 | .molX2 => .molB2 | .molHX => .molAB
  invFun | .radA => .radH | .radB => .radX | .molA2 => .molH2 | .molB2 => .molX2 | .molAB => .molHX
  left_inv x := by cases x <;> rfl
  right_inv y := by cases y <;> rfl

@[simp] lemma hydrogenHalogenToDiatomic_radH (X : Halogen) :
    hydrogenHalogenToDiatomic X .radH = .radA := rfl
@[simp] lemma hydrogenHalogenToDiatomic_radX (X : Halogen) :
    hydrogenHalogenToDiatomic X .radX = .radB := rfl
@[simp] lemma hydrogenHalogenToDiatomic_molH2 (X : Halogen) :
    hydrogenHalogenToDiatomic X .molH2 = .molA2 := rfl
@[simp] lemma hydrogenHalogenToDiatomic_molX2 (X : Halogen) :
    hydrogenHalogenToDiatomic X .molX2 = .molB2 := rfl
@[simp] lemma hydrogenHalogenToDiatomic_molHX (X : Halogen) :
    hydrogenHalogenToDiatomic X .molHX = .molAB := rfl
@[simp] lemma hydrogenHalogenToDiatomic_symm_radA (X : Halogen) :
    (hydrogenHalogenToDiatomic X).symm .radA = .radH := rfl
@[simp] lemma hydrogenHalogenToDiatomic_symm_radB (X : Halogen) :
    (hydrogenHalogenToDiatomic X).symm .radB = .radX := rfl
@[simp] lemma hydrogenHalogenToDiatomic_symm_molA2 (X : Halogen) :
    (hydrogenHalogenToDiatomic X).symm .molA2 = .molH2 := rfl
@[simp] lemma hydrogenHalogenToDiatomic_symm_molB2 (X : Halogen) :
    (hydrogenHalogenToDiatomic X).symm .molB2 = .molX2 := rfl
@[simp] lemma hydrogenHalogenToDiatomic_symm_molAB (X : Halogen) :
    (hydrogenHalogenToDiatomic X).symm .molAB = .molHX := rfl

namespace HydrogenHalogenSpecies

/-- Default inhabited instance choosing `radH` on `HydrogenHalogenSpecies X`. -/
instance instInhabited (X : Halogen) : Inhabited (HydrogenHalogenSpecies X) := ⟨.radH⟩

/-- `HydrogenHalogenSpecies X` has at least two distinct elements (`radH ≠ radX`). -/
instance instNontrivial (X : Halogen) : Nontrivial (HydrogenHalogenSpecies X) :=
  ⟨⟨.radH, .radX, fun h ↦ by cases h⟩⟩

/-- Canonical `Fintype` instance on `HydrogenHalogenSpecies X`. -/
instance instFintype (X : Halogen) : Fintype (HydrogenHalogenSpecies X) :=
  Fintype.ofEquiv DiatomicSpecies (hydrogenHalogenToDiatomic X).symm

/-- The 25-entry binary reaction hyperaddition on `HydrogenHalogenSpecies X`, obtained by the
`A = H, B = X` specialization of Table 1. -/
def reactionHadd (X : Halogen) :
    HydrogenHalogenSpecies X → HydrogenHalogenSpecies X → Set (HydrogenHalogenSpecies X)
  | .radH, .radH   => {.radH, .molH2}
  | .radH, .radX   => {.radH, .radX, .molHX}
  | .radH, .molH2  => {.radH, .molH2}
  | .radH, .molX2  => {.radH, .molX2, .radX, .molHX}
  | .radH, .molHX  => {.radH, .molHX, .molH2, .radX}
  | .radX, .radH   => {.radH, .radX, .molHX}
  | .radX, .radX   => {.radX, .molX2}
  | .radX, .molH2  => {.radH, .radX, .molHX, .molH2}
  | .radX, .molX2  => {.radX, .molX2}
  | .radX, .molHX  => {.radH, .radX, .molHX, .molX2}
  | .molH2, .radH  => {.radH, .molH2}
  | .molH2, .radX  => {.radH, .radX, .molHX, .molH2}
  | .molH2, .molH2 => {.radH, .molH2}
  | .molH2, .molX2 => {.radH, .radX, .molH2, .molX2, .molHX}
  | .molH2, .molHX => {.radH, .radX, .molH2, .molHX}
  | .molX2, .radH  => {.radH, .radX, .molX2, .molHX}
  | .molX2, .radX  => {.radX, .molX2}
  | .molX2, .molH2 => {.radH, .radX, .molH2, .molX2, .molHX}
  | .molX2, .molX2 => {.radX, .molX2}
  | .molX2, .molHX => {.radH, .radX, .molX2, .molHX}
  | .molHX, .radH  => {.radH, .molHX, .molH2, .radX}
  | .molHX, .radX  => {.radH, .radX, .molHX, .molX2}
  | .molHX, .molH2 => {.radH, .radX, .molH2, .molHX}
  | .molHX, .molX2 => {.radH, .radX, .molX2, .molHX}
  | .molHX, .molHX => {.radH, .radX, .molH2, .molX2, .molHX}

/-- `HyperAdd` instance on `HydrogenHalogenSpecies X` given by `reactionHadd X`. -/
instance instHyperAdd (X : Halogen) : HyperAdd (HydrogenHalogenSpecies X) := ⟨reactionHadd X⟩

/-- Definitional unfolding of `HyperAdd.hadd` on `HydrogenHalogenSpecies X`. -/
lemma hadd_def (X : Halogen) (x y : HydrogenHalogenSpecies X) :
    HyperAdd.hadd x y = reactionHadd X x y := rfl

end HydrogenHalogenSpecies

/-- The cardinality of `HydrogenHalogenSpecies X` is `5` for every halogen `X`. -/
@[simp] theorem card_hydrogenHalogenSpecies (X : Halogen) :
    Fintype.card (HydrogenHalogenSpecies X) = 5 :=
  (Fintype.card_congr (hydrogenHalogenToDiatomic X)).trans card_diatomicSpecies

/-- Canonical hypergroupoid isomorphism `DiatomicSpecies ≃ HydrogenHalogenSpecies X`
compatible with `HyperAdd.hadd`. -/
def hydrogenHalogenEquiv (X : Halogen) :
    AddHypergroupoidEquiv DiatomicSpecies (HydrogenHalogenSpecies X) where
  toEquiv := (hydrogenHalogenToDiatomic X).symm
  image_hadd' x y := by
    cases x <;> cases y <;>
      simp [DiatomicSpecies.hadd_def, DiatomicSpecies.reactionHadd,
        HydrogenHalogenSpecies.hadd_def, HydrogenHalogenSpecies.reactionHadd]

/-- Forward evaluation of `hydrogenHalogenEquiv X`. -/
@[simp, grind =] theorem hydrogenHalogenEquiv_apply (X : Halogen) (x : DiatomicSpecies) :
    hydrogenHalogenEquiv X x = (hydrogenHalogenToDiatomic X).symm x := rfl

/-- Inverse evaluation of `hydrogenHalogenEquiv X`. -/
@[simp, grind =] theorem hydrogenHalogenEquiv_symm_apply (X : Halogen)
    (y : HydrogenHalogenSpecies X) :
    (hydrogenHalogenEquiv X).symm y = hydrogenHalogenToDiatomic X y := rfl

namespace HydrogenHalogenSpecies

/-- `HydrogenHalogenSpecies X` is an additive Marty hypergroup for every halogen `X`, with
`toHyperAdd` definitionally equal to `HydrogenHalogenSpecies.instHyperAdd X`. -/
instance instAddMartyHypergroup (X : Halogen) :
    AddMartyHypergroup (HydrogenHalogenSpecies X) :=
  let e := hydrogenHalogenEquiv X
  { hadd_nonempty := fun x' y' ↦ by
      obtain ⟨z, hz⟩ := AddMartyHypergroup.hadd_nonempty (e.symm x') (e.symm y')
      have himg := e.image_hadd (e.symm x') (e.symm y')
      simp only [e.apply_symm_apply] at himg
      exact ⟨e z, himg ▸ ⟨z, hz, rfl⟩⟩
    hadd_assoc := fun a' b' c' ↦ by
      have ha : e '' HyperAdd.hadd (e.symm a') (e.symm b') = HyperAdd.hadd a' b' := by simp
      have hbc : e '' HyperAdd.hadd (e.symm b') (e.symm c') = HyperAdd.hadd b' c' := by simp
      rw [← ha, ← hbc]
      conv_lhs =>
        rw [← e.apply_symm_apply c', ← e.image_haddRight, AddMartyHypergroup.hadd_assoc,
          e.image_haddLeft, e.apply_symm_apply a']
    reprod_left := fun a' ↦ by
      rw [← show e '' (Set.univ : Set DiatomicSpecies) = Set.univ by simp,
        ← e.apply_symm_apply a', ← e.image_haddLeft, AddMartyHypergroup.reprod_left]
    reprod_right := fun a' ↦ by
      rw [← show e '' (Set.univ : Set DiatomicSpecies) = Set.univ by simp,
        ← e.apply_symm_apply a', ← e.image_haddRight, AddMartyHypergroup.reprod_right] }

/-- `HydrogenHalogenSpecies X` is an additive Vougiouklis $H_v$-group for every halogen `X`. -/
instance instAddHvGroup (X : Halogen) : AddHvGroup (HydrogenHalogenSpecies X) :=
  AddMartyHypergroup.instAddHvGroup

end HydrogenHalogenSpecies

/-- For every halogen `X`, `(HydrogenHalogenSpecies X, +)` is a Vougiouklis $H_v$-group. -/
theorem isHvGroup_hydrogenHalogenSpecies (X : Halogen) :
    Hyperop.IsHvGroup (HyperAdd.hadd (H := HydrogenHalogenSpecies X)) :=
  AddHvGroup.isHvGroup

/-- For every halogen `X`, hyperaddition on `HydrogenHalogenSpecies X` is commutative. -/
theorem isComm_hydrogenHalogenSpecies (X : Halogen) :
    Hyperop.IsComm (HyperAdd.hadd (H := HydrogenHalogenSpecies X)) := fun x y ↦ by
  let e := hydrogenHalogenEquiv X
  rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← e.image_hadd, ← e.image_hadd,
    DiatomicSpecies.hadd_comm]

/-- The hydrogen proper subhypergroup `{H^o, H₂}` of `HydrogenHalogenSpecies X`. -/
def hydrogenSubH1 (X : Halogen) : Set (HydrogenHalogenSpecies X) := {.radH, .molH2}

/-- The halogen proper subhypergroup `{X^o, X₂}` of `HydrogenHalogenSpecies X`. -/
def hydrogenSubH2 (X : Halogen) : Set (HydrogenHalogenSpecies X) := {.radX, .molX2}

private lemma image_hydrogenHalogenEquiv_subH1 (X : Halogen) :
    hydrogenHalogenEquiv X '' subH1 = hydrogenSubH1 X := by
  ext y; cases y <;> simp [subH1, hydrogenSubH1]

private lemma image_hydrogenHalogenEquiv_subH2 (X : Halogen) :
    hydrogenHalogenEquiv X '' subH2 = hydrogenSubH2 X := by
  ext y; cases y <;> simp [subH2, hydrogenSubH2]

/-- Complete classification of additive subhypergroups of `HydrogenHalogenSpecies X`. -/
theorem isAddSubhypergroup_hydrogen_iff {X : Halogen} {K : Set (HydrogenHalogenSpecies X)} :
    IsAddSubhypergroup K ↔ K = hydrogenSubH1 X ∨ K = hydrogenSubH2 X ∨ K = Set.univ := by
  let e := hydrogenHalogenEquiv X
  have he : e '' (e.symm '' K) = K := e.image_symm_image K
  have hiff : IsAddSubhypergroup K ↔ IsAddSubhypergroup (e.symm '' K) := by
    conv_lhs => rw [← he]
    exact e.isAddSubhypergroup_image_iff (e.symm '' K)
  rw [hiff, isAddSubhypergroup_diatomic_iff]
  refine ⟨?_, ?_⟩
  · rintro (h1 | h2 | huniv)
    · exact .inl (by rw [← he, h1]; exact image_hydrogenHalogenEquiv_subH1 X)
    · exact .inr (.inl (by rw [← he, h2]; exact image_hydrogenHalogenEquiv_subH2 X))
    · exact .inr (.inr (by rw [← he, huniv]; simp))
  · rintro (rfl | rfl | rfl)
    · exact .inl (by rw [← image_hydrogenHalogenEquiv_subH1 X, e.symm_image_image])
    · exact .inr (.inl (by rw [← image_hydrogenHalogenEquiv_subH2 X, e.symm_image_image]))
    · exact .inr (.inr (by simp))

/-- Sharp proper-subhypergroup classification for `HydrogenHalogenSpecies X`: `K` is a proper
additive subhypergroup iff `K = hydrogenSubH1 X` or `K = hydrogenSubH2 X`. -/
theorem isAddSubhypergroup_hydrogen_and_ne_univ_iff {X : Halogen}
    {K : Set (HydrogenHalogenSpecies X)} :
    IsAddSubhypergroup K ∧ K ≠ Set.univ ↔ K = hydrogenSubH1 X ∨ K = hydrogenSubH2 X := by
  rw [isAddSubhypergroup_hydrogen_iff]
  have h1 : hydrogenSubH1 X ≠ Set.univ := fun h ↦ by
    have : HydrogenHalogenSpecies.radX ∈ hydrogenSubH1 X := h ▸ trivial
    simp [hydrogenSubH1] at this
  have h2 : hydrogenSubH2 X ≠ Set.univ := fun h ↦ by
    have : HydrogenHalogenSpecies.radH ∈ hydrogenSubH2 X := h ▸ trivial
    simp [hydrogenSubH2] at this
  refine ⟨fun ⟨h, hne⟩ ↦ by rcases h with rfl | rfl | rfl <;> tauto, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨.inl rfl, h1⟩
  · exact ⟨.inr (.inl rfl), h2⟩

/-- The 25-entry binary reaction operation recorded verbatim from the printed `B = I` table of
the paper. -/
def printedHydrogenIodineHadd :
    HydrogenHalogenSpecies .I → HydrogenHalogenSpecies .I → Set (HydrogenHalogenSpecies .I)
  | .radH, .radH   => {.radH, .molH2}
  | .radH, .radX   => {.radH, .radX, .molHX}
  | .radH, .molH2  => {.radH, .molH2}
  | .radH, .molX2  => {.radH, .molX2, .radX, .molHX}
  | .radH, .molHX  => {.radH, .molHX, .molH2, .radX}
  | .radX, .radH   => {.radH, .radX, .molHX}
  | .radX, .radX   => {.radX, .molX2}
  | .radX, .molH2  => {.radH, .radX, .molHX, .molH2}
  | .radX, .molX2  => {.radX, .molX2}
  | .radX, .molHX  => {.radH, .radX, .molHX, .molX2}
  | .molH2, .radH  => {.radH, .molH2}
  | .molH2, .radX  => {.radH, .radX, .molHX, .molX2}
  | .molH2, .molH2 => {.radH, .molH2}
  | .molH2, .molX2 => {.radH, .radX, .molH2, .molX2, .molHX}
  | .molH2, .molHX => {.radH, .radX, .molH2, .molHX}
  | .molX2, .radH  => {.radH, .radX, .molX2, .molHX}
  | .molX2, .radX  => {.radH, .molX2}
  | .molX2, .molH2 => {.radH, .radX, .molH2, .molX2, .molHX}
  | .molX2, .molX2 => {.radH, .molX2}
  | .molX2, .molHX => {.radH, .radX, .molX2, .molHX}
  | .molHX, .radH  => {.radH, .molHX, .molH2, .radX}
  | .molHX, .radX  => {.radH, .radX, .molHX, .molX2}
  | .molHX, .molH2 => {.radH, .radX, .molH2, .molHX}
  | .molHX, .molX2 => {.radH, .radX, .molH2, .molHX}
  | .molHX, .molHX => {.radH, .radX, .molH2, .molX2, .molHX}

@[simp] lemma printedHydrogenIodineHadd_molH2_radX :
    printedHydrogenIodineHadd .molH2 .radX = {.radH, .radX, .molHX, .molX2} := rfl
@[simp] lemma printedHydrogenIodineHadd_molX2_radX :
    printedHydrogenIodineHadd .molX2 .radX = {.radH, .molX2} := rfl
@[simp] lemma printedHydrogenIodineHadd_molX2_molX2 :
    printedHydrogenIodineHadd .molX2 .molX2 = {.radH, .molX2} := rfl
@[simp] lemma printedHydrogenIodineHadd_molHX_molX2 :
    printedHydrogenIodineHadd .molHX .molX2 = {.radH, .radX, .molH2, .molHX} := rfl

/-- Exact characterization of the 21 cells where `printedHydrogenIodineHadd` agrees with the
`B = I` specialization `HyperAdd.hadd` and the 4 cells where it differs:
`(.molH2, .radX)`, `(.molX2, .radX)`, `(.molX2, .molX2)`, and `(.molHX, .molX2)`. -/
theorem printedHydrogenIodineHadd_eq_hadd_iff (x y : HydrogenHalogenSpecies .I) :
    printedHydrogenIodineHadd x y = HyperAdd.hadd x y ↔
      (x, y) ≠ (.molH2, .radX) ∧ (x, y) ≠ (.molX2, .radX) ∧
        (x, y) ≠ (.molX2, .molX2) ∧ (x, y) ≠ (.molHX, .molX2) := by
  rw [HydrogenHalogenSpecies.hadd_def]
  cases x <;> cases y
  all_goals try exact ⟨fun _ ↦ by simp, fun _ ↦ rfl⟩
  · refine ⟨fun h ↦ absurd (h ▸ by simp [HydrogenHalogenSpecies.reactionHadd] :
      HydrogenHalogenSpecies.molH2 ∈ printedHydrogenIodineHadd .molH2 .radX) (by simp),
      fun h ↦ absurd rfl h.1⟩
  · refine ⟨fun h ↦ absurd (h ▸ by simp [HydrogenHalogenSpecies.reactionHadd] :
      HydrogenHalogenSpecies.radX ∈ printedHydrogenIodineHadd .molX2 .radX) (by simp),
      fun h ↦ absurd rfl h.2.1⟩
  · refine ⟨fun h ↦ absurd (h ▸ by simp [HydrogenHalogenSpecies.reactionHadd] :
      HydrogenHalogenSpecies.radX ∈ printedHydrogenIodineHadd .molX2 .molX2) (by simp),
      fun h ↦ absurd rfl h.2.2.1⟩
  · refine ⟨fun h ↦ absurd (h ▸ by simp [HydrogenHalogenSpecies.reactionHadd] :
      HydrogenHalogenSpecies.molX2 ∈ printedHydrogenIodineHadd .molHX .molX2) (by simp),
      fun h ↦ absurd rfl h.2.2.2⟩

/-- The union of the `I^o` column in `printedHydrogenIodineHadd` equals `{H^o, I^o, I₂, HI}`. -/
theorem hopRight_printedHydrogenIodineHadd_univ_radX :
    Hyperop.hopRight printedHydrogenIodineHadd Set.univ .radX =
      {.radH, .radX, .molX2, .molHX} := by
  ext z
  simp only [Hyperop.mem_hopRight_iff, Set.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha⟩
    cases a <;> cases z <;> simp_all [printedHydrogenIodineHadd]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨.radH, by simp [printedHydrogenIodineHadd]⟩
    · exact ⟨.radH, by simp [printedHydrogenIodineHadd]⟩
    · exact ⟨.radX, by simp [printedHydrogenIodineHadd]⟩
    · exact ⟨.radH, by simp [printedHydrogenIodineHadd]⟩

/-- The species `H₂` is absent from the `I^o`-column union `hopRight _ Set.univ .radX` of the
printed `B = I` table. -/
theorem molH2_notMem_hopRight_printedHydrogenIodineHadd :
    .molH2 ∉ Hyperop.hopRight printedHydrogenIodineHadd Set.univ .radX := by
  rw [hopRight_printedHydrogenIodineHadd_univ_radX]
  simp

/-- The printed `B = I` table fails right reproductivity at `I^o`. -/
theorem not_isReproductive_printedHydrogenIodineHadd :
    ¬Hyperop.IsReproductive printedHydrogenIodineHadd := fun hr ↦
  molH2_notMem_hopRight_printedHydrogenIodineHadd
    (Set.eq_univ_iff_forall.mp (Hyperop.isReproductive_iff.mp hr .radX).2 .molH2)

/-- The printed `B = I` table is not commutative, witnessed by `(I^o, H₂)` vs `(H₂, I^o)`. -/
theorem not_isComm_printedHydrogenIodineHadd :
    ¬Hyperop.IsComm printedHydrogenIodineHadd := by
  intro hc
  have hmem : HydrogenHalogenSpecies.molH2 ∈ printedHydrogenIodineHadd .molH2 .radX := by
    rw [← hc .radX .molH2]; simp [printedHydrogenIodineHadd]
  simp at hmem

/-- Under the printed `B = I` table, `{I^o, I₂}` fails to be a subhypergroup. -/
theorem not_isSubhypergroup_printedHydrogenIodineHadd :
    ¬Hyperop.IsSubhypergroup printedHydrogenIodineHadd {.radX, .molX2} := by
  intro hK
  have hsub := hK.hop_subset (a := .molX2) (b := .radX) (by simp) (by simp)
  have hmem : HydrogenHalogenSpecies.radH ∈
      ({.radX, .molX2} : Set (HydrogenHalogenSpecies .I)) := hsub (by simp)
  simp at hmem

/-- The printed `B = I` table is not an $H_v$-group because it fails reproductivity. -/
theorem not_isHvGroup_printedHydrogenIodineHadd :
    ¬Hyperop.IsHvGroup printedHydrogenIodineHadd := fun hv ↦
  not_isReproductive_printedHydrogenIodineHadd (Hyperop.isHvGroup_iff.mp hv).2.2

end Papers.arxiv_1008_2438

end
