module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akbar Dehghan Nezhad, Mehdi Nadjafikhah,
   Seyed Mohammad Moosavi Nejad, "The algebraic hyperstructure of elementary particles in
   physical theory", arXiv:1008.0772 (v1), https://arxiv.org/abs/1008.0772v1, DOI:
   https://doi.org/10.1007/s12648-012-0151-x. Original paper copyright (c) 2010 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.ClosedHvSubgroup
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Lepton Quantum Numbers and Interaction Hyperoperations (`arXiv:1008.0772v1`)

This module formalizes the 12-element lepton carrier `Lepton`, its electric charge `Q` and family
lepton numbers `(L_e, L_μ, L_τ)` from Table 1, the physical conservation-law hyperoperation
`leptonConservationOp` and displayed reactions of Section 4, the literal interaction table
`leptonTableOp` of Section 5 (Table 2), the canonical `Hypergroupoid Lepton` instance, and the
exact 143-of-144 agreement theorem.

## Main declarations
- `Papers.arxiv_1008_0772.Lepton`: the 12 Standard Model leptons and antileptons across three
  generations, equipped with `Fintype`, `DecidableEq`, and `Lepton.equivFin12 : Lepton ≃ Fin 12`.
- `Papers.arxiv_1008_0772.charge`, `Papers.arxiv_1008_0772.electronNumber`,
  `Papers.arxiv_1008_0772.muonNumber`, `Papers.arxiv_1008_0772.tauNumber`,
  `Papers.arxiv_1008_0772.antiparticle`,
  `Papers.arxiv_1008_0772.table1_quantumNumbers_spec`: Table 1 quantum numbers and antiparticle
  involution.
- `Papers.arxiv_1008_0772.leptonConservationOp`: set-valued binary hyperoperation generated
  by conservation of `(Q, L_e, L_μ, L_τ)` in two-lepton reactions, together with the explicit
  reaction formulas of Section 4 (`leptonConservationOp_e_nu_e`, `leptonConservationOp_mu_nu_mu`,
  `leptonConservationOp_e_nu_mu`, `leptonConservationOp_e_ePos`).
- `Papers.arxiv_1008_0772.leptonTableOp`,
  `Papers.arxiv_1008_0772.instHypergroupoidLepton`: the literal interaction table of Section 5
  and its canonical `Hypergroupoid Lepton` instance.
- `Papers.arxiv_1008_0772.leptonTableOp_eq_leptonConservationOp_of_ne`: proof that
  `leptonTableOp a b = leptonConservationOp a b` for all `(a, b) ≠ (.nubar_e, .ePos)`, while
  `leptonTableOp .nubar_e .ePos = {.ePos, .nubar_mu}` and
  `leptonConservationOp .nubar_e .ePos = {.ePos, .nubar_e}`.

## Source correspondence
- `arXiv:1008.0772v1`, Section 4, Subsection 4.1, Table 1, and displayed reaction
  laws.
- `arXiv:1008.0772v1`, Section 5, Table 2.

## Formalization Notes
- In Table 2 (row `\bar\nu_e`, column `e^+`), the printed entry is `{e^+, \bar\nu_\mu}` rather
  than the symmetric conservation-law entry `{e^+, \bar\nu_e}` appearing at `(e^+, \bar\nu_e)`.
-/

@[expose] public section

namespace Papers.arxiv_1008_0772

/-! ### Section 1: The 12-Lepton Carrier and `Fin 12` Equivalence -/

/-- The twelve Standard Model leptons and antileptons across three generations. -/
inductive Lepton : Type
  | e
  | nu_e
  | ePos
  | nubar_e
  | mu
  | nu_mu
  | muPos
  | nubar_mu
  | tau
  | nu_tau
  | tauPos
  | nubar_tau

namespace Lepton

/-- Canonical index `Lepton → Fin 12` enumerating the twelve leptons across three generations. -/
def toFin : Lepton → Fin 12
  | e => 0
  | nu_e => 1
  | ePos => 2
  | nubar_e => 3
  | mu => 4
  | nu_mu => 5
  | muPos => 6
  | nubar_mu => 7
  | tau => 8
  | nu_tau => 9
  | tauPos => 10
  | nubar_tau => 11

/-- Canonical inverse `Fin 12 → Lepton`. -/
def ofFin : Fin 12 → Lepton
  | ⟨0, _⟩ => e
  | ⟨1, _⟩ => nu_e
  | ⟨2, _⟩ => ePos
  | ⟨3, _⟩ => nubar_e
  | ⟨4, _⟩ => mu
  | ⟨5, _⟩ => nu_mu
  | ⟨6, _⟩ => muPos
  | ⟨7, _⟩ => nubar_mu
  | ⟨8, _⟩ => tau
  | ⟨9, _⟩ => nu_tau
  | ⟨10, _⟩ => tauPos
  | ⟨11, _⟩ => nubar_tau

/-- Left inverse `ofFin (toFin x) = x`. -/
@[simp] theorem ofFin_toFin (x : Lepton) : ofFin (toFin x) = x := by
  cases x <;> rfl

/-- Right inverse `toFin (ofFin i) = i`. -/
@[simp] theorem toFin_ofFin (i : Fin 12) : toFin (ofFin i) = i := by
  fin_cases i <;> rfl

/-- Injectivity of `Lepton.toFin` without `Eq.rec`. -/
theorem toFin_injective : Function.Injective toFin := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

/-- Tactic-free decidable equality on `Lepton` via `toFin`. -/
instance instDecidableEq : DecidableEq Lepton := fun a b ↦
  decidable_of_iff (a.toFin = b.toFin) ⟨fun h ↦ toFin_injective h, congrArg toFin⟩

/-- Boolean equality on `Lepton` via `toFin`. -/
instance instBEq : BEq Lepton where
  beq a b := a.toFin == b.toFin

/-- `LawfulBEq Lepton` instance. -/
instance instLawfulBEq : LawfulBEq Lepton where
  eq_of_beq h := toFin_injective (eq_of_beq h)
  rfl := beq_self_eq_true _

/-- Equivalence `Lepton ≃ Fin 12`. -/
def equivFin12 : Lepton ≃ Fin 12 where
  toFun := toFin
  invFun := ofFin
  left_inv := ofFin_toFin
  right_inv := toFin_ofFin

/-- Forward evaluation of `Lepton.equivFin12`. -/
@[simp] theorem equivFin12_apply (x : Lepton) : equivFin12 x = toFin x := rfl

/-- Inverse evaluation of `Lepton.equivFin12`. -/
@[simp] theorem equivFin12_symm_apply (i : Fin 12) : equivFin12.symm i = ofFin i := rfl

/-- Canonical `Fintype Lepton` instance of cardinality `12`. -/
instance instFintype : Fintype Lepton where
  elems := ⟨([.e, .nu_e, .ePos, .nubar_e, .mu, .nu_mu, .muPos, .nubar_mu,
    .tau, .nu_tau, .tauPos, .nubar_tau] : List Lepton), by decide⟩
  complete x := by cases x <;> decide

/-- `Lepton` is nonempty. -/
instance instNonempty : Nonempty Lepton := ⟨.e⟩

/-- `Fintype.card Lepton = 12`. -/
@[simp] theorem card_eq : Fintype.card Lepton = 12 := rfl

/-- Universal quantification over `Lepton` reduces to `Fin 12`. -/
theorem forall_iff_fin12 (P : Lepton → Prop) :
    (∀ x : Lepton, P x) ↔ ∀ i : Fin 12, P (ofFin i) :=
  ⟨fun h i ↦ h (ofFin i), fun h x ↦ ofFin_toFin x ▸ h (toFin x)⟩

/-- Existential quantification over `Lepton` reduces to `Fin 12`. -/
theorem exists_iff_fin12 (P : Lepton → Prop) :
    (∃ x : Lepton, P x) ↔ ∃ i : Fin 12, P (ofFin i) :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨toFin x, by simpa using hx⟩, fun ⟨i, hi⟩ ↦ ⟨ofFin i, hi⟩⟩

/-- Universal quantification over `Lepton × Lepton` reduces to `Fin 12 × Fin 12`. -/
theorem forall_pair_iff_fin144 (P : Lepton → Lepton → Prop) :
    (∀ a b : Lepton, P a b) ↔ ∀ i j : Fin 12, P (ofFin i) (ofFin j) :=
  ⟨fun h i j ↦ h (ofFin i) (ofFin j),
    fun h a b ↦ ofFin_toFin a ▸ ofFin_toFin b ▸ h (toFin a) (toFin b)⟩

end Lepton

/-- Canonical list of all twelve indices in `Fin 12`. -/
def fin12List : List (Fin 12) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

/-- Every index `i : Fin 12` belongs to `fin12List`. -/
@[simp] theorem mem_fin12List (i : Fin 12) : i ∈ fin12List := by
  fin_cases i <;> decide

/-- `fin12List` has no duplicates. -/
theorem fin12List_nodup : fin12List.Nodup := by decide

/-- Canonical list of all twelve leptons. -/
def allLeptons : List Lepton :=
  [.e, .nu_e, .ePos, .nubar_e, .mu, .nu_mu, .muPos, .nubar_mu, .tau, .nu_tau, .tauPos, .nubar_tau]

/-- Every lepton belongs to `allLeptons`. -/
@[simp] theorem mem_allLeptons (x : Lepton) : x ∈ allLeptons := by
  cases x <;> simp [allLeptons]

/-- `allLeptons` has no duplicates. -/
theorem allLeptons_nodup : allLeptons.Nodup := by decide

/-- Negatively charged and antineutrino sector `{e, μ, τ, ν̄_e, ν̄_μ, ν̄_τ}`. -/
def negSectorLeptons : List Lepton :=
  [.e, .mu, .tau, .nubar_e, .nubar_mu, .nubar_tau]

/-- Positively charged and neutrino sector `{e⁺, μ⁺, τ⁺, ν_e, ν_μ, ν_τ}`. -/
def posSectorLeptons : List Lepton :=
  [.ePos, .muPos, .tauPos, .nu_e, .nu_mu, .nu_tau]

/-! ### Section 2: Quantum Numbers and Conservation Hyperoperation -/

/-- Electric charge `Q` in units of the elementary charge. -/
def charge : Lepton → ℤ
  | .e => -1
  | .nu_e => 0
  | .ePos => 1
  | .nubar_e => 0
  | .mu => -1
  | .nu_mu => 0
  | .muPos => 1
  | .nubar_mu => 0
  | .tau => -1
  | .nu_tau => 0
  | .tauPos => 1
  | .nubar_tau => 0

/-- Electronic lepton number `L_e`. -/
def electronNumber : Lepton → ℤ
  | .e => 1
  | .nu_e => 1
  | .ePos => -1
  | .nubar_e => -1
  | _ => 0

/-- Muonic lepton number `L_μ`. -/
def muonNumber : Lepton → ℤ
  | .mu => 1
  | .nu_mu => 1
  | .muPos => -1
  | .nubar_mu => -1
  | _ => 0

/-- Tauonic lepton number `L_τ`. -/
def tauNumber : Lepton → ℤ
  | .tau => 1
  | .nu_tau => 1
  | .tauPos => -1
  | .nubar_tau => -1
  | _ => 0

/-- Antiparticle involution on `Lepton`. -/
def antiparticle : Lepton → Lepton
  | .e => .ePos
  | .nu_e => .nubar_e
  | .ePos => .e
  | .nubar_e => .nu_e
  | .mu => .muPos
  | .nu_mu => .nubar_mu
  | .muPos => .mu
  | .nubar_mu => .nu_mu
  | .tau => .tauPos
  | .nu_tau => .nubar_tau
  | .tauPos => .tau
  | .nubar_tau => .nu_tau

/-- Antiparticle conjugation is involutive. -/
@[simp] theorem antiparticle_antiparticle (x : Lepton) : antiparticle (antiparticle x) = x := by
  cases x <;> rfl

/-- Antiparticle conjugation negates electric charge. -/
@[simp] theorem charge_antiparticle (x : Lepton) : charge (antiparticle x) = -charge x := by
  cases x <;> rfl

/-- Antiparticle conjugation negates electronic lepton number. -/
@[simp] theorem electronNumber_antiparticle (x : Lepton) :
    electronNumber (antiparticle x) = -electronNumber x := by
  cases x <;> rfl

/-- Antiparticle conjugation negates muonic lepton number. -/
@[simp] theorem muonNumber_antiparticle (x : Lepton) :
    muonNumber (antiparticle x) = -muonNumber x := by
  cases x <;> rfl

/-- Antiparticle conjugation negates tauonic lepton number. -/
@[simp] theorem tauNumber_antiparticle (x : Lepton) :
    tauNumber (antiparticle x) = -tauNumber x := by
  cases x <;> rfl

/-- Verification of all quantum number assignments `(Q, L_e, L_μ, L_τ)` in Table 1
across the three lepton generations. -/
theorem table1_quantumNumbers_spec :
    (charge .e, electronNumber .e, muonNumber .e, tauNumber .e) = (-1, 1, 0, 0) ∧
    (charge .nu_e, electronNumber .nu_e, muonNumber .nu_e, tauNumber .nu_e) = (0, 1, 0, 0) ∧
    (charge .ePos, electronNumber .ePos, muonNumber .ePos, tauNumber .ePos) = (1, -1, 0, 0) ∧
    (charge .nubar_e, electronNumber .nubar_e, muonNumber .nubar_e, tauNumber .nubar_e) =
      (0, -1, 0, 0) ∧
    (charge .mu, electronNumber .mu, muonNumber .mu, tauNumber .mu) = (-1, 0, 1, 0) ∧
    (charge .nu_mu, electronNumber .nu_mu, muonNumber .nu_mu, tauNumber .nu_mu) = (0, 0, 1, 0) ∧
    (charge .muPos, electronNumber .muPos, muonNumber .muPos, tauNumber .muPos) =
      (1, 0, -1, 0) ∧
    (charge .nubar_mu, electronNumber .nubar_mu, muonNumber .nubar_mu, tauNumber .nubar_mu) =
      (0, 0, -1, 0) ∧
    (charge .tau, electronNumber .tau, muonNumber .tau, tauNumber .tau) = (-1, 0, 0, 1) ∧
    (charge .nu_tau, electronNumber .nu_tau, muonNumber .nu_tau, tauNumber .nu_tau) =
      (0, 0, 0, 1) ∧
    (charge .tauPos, electronNumber .tauPos, muonNumber .tauPos, tauNumber .tauPos) =
      (1, 0, 0, -1) ∧
    (charge .nubar_tau, electronNumber .nubar_tau, muonNumber .nubar_tau, tauNumber .nubar_tau) =
      (0, 0, 0, -1) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Boolean check that two-lepton transition `(a, b) → (c, d)` conserves electric charge `Q` and
all three lepton family numbers `L_e, L_μ, L_τ`. -/
def conservesQuantumNumbers (a b c d : Lepton) : Bool :=
  (charge c + charge d == charge a + charge b) &&
  (electronNumber c + electronNumber d == electronNumber a + electronNumber b) &&
  (muonNumber c + muonNumber d == muonNumber a + muonNumber b) &&
  (tauNumber c + tauNumber d == tauNumber a + tauNumber b)

/-- Propositional equivalence for `conservesQuantumNumbers`. -/
@[simp] theorem conservesQuantumNumbers_eq_true (a b c d : Lepton) :
    conservesQuantumNumbers a b c d = true ↔
      charge c + charge d = charge a + charge b ∧
      electronNumber c + electronNumber d = electronNumber a + electronNumber b ∧
      muonNumber c + muonNumber d = muonNumber a + muonNumber b ∧
      tauNumber c + tauNumber d = tauNumber a + tauNumber b := by
  simp [conservesQuantumNumbers, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- Boolean membership check for a lepton in a list. -/
def inListBool (z : Lepton) : List Lepton → Bool
  | [] => false
  | x :: xs => (x == z) || inListBool z xs

/-- Propositional equivalence for `inListBool`. -/
@[simp] theorem inListBool_eq_true (z : Lepton) :
    ∀ l : List Lepton, inListBool z l = true ↔ z ∈ l
  | [] => by simp [inListBool]
  | x :: xs => by
    simp only [inListBool, Bool.or_eq_true, beq_iff_eq, List.mem_cons, inListBool_eq_true z xs]
    tauto

/-- Boolean membership check for the physical conservation-law hyperoperation. -/
def inConsBool (a b z : Lepton) : Bool :=
  allLeptons.any fun c ↦
    allLeptons.any fun d ↦ conservesQuantumNumbers a b c d && ((z == c) || (z == d))

/-- Finset of all leptons appearing in two-lepton final states `(c, d)` conserving
`(Q, L_e, L_μ, L_τ)` with initial state `(a, b)`. -/
def leptonConservationFinset (a b : Lepton) : Finset Lepton :=
  Finset.univ.filter fun z ↦
    ∃ c : Lepton, ∃ d : Lepton, conservesQuantumNumbers a b c d = true ∧ (z = c ∨ z = d)

/-- Set-valued physical conservation-law hyperoperation on `Lepton`. -/
def leptonConservationOp (a b : Lepton) : Set Lepton :=
  (leptonConservationFinset a b : Set Lepton)

/-- Membership characterization for `leptonConservationOp`. -/
theorem mem_leptonConservationOp_iff {a b z : Lepton} :
    z ∈ leptonConservationOp a b ↔
      ∃ c d : Lepton,
        (charge c + charge d = charge a + charge b ∧
         electronNumber c + electronNumber d = electronNumber a + electronNumber b ∧
         muonNumber c + muonNumber d = muonNumber a + muonNumber b ∧
         tauNumber c + tauNumber d = tauNumber a + tauNumber b) ∧
        (z = c ∨ z = d) := by
  simp [leptonConservationOp, leptonConservationFinset]

/-- Reaction-partner characterization: `z ∈ leptonConservationOp a b` iff there exists a
co-produced lepton `d` such that `(a, b) → (z, d)` conserves `(Q, L_e, L_μ, L_τ)`. -/
theorem mem_leptonConservationOp_iff_exists_partner {a b z : Lepton} :
    z ∈ leptonConservationOp a b ↔
      ∃ d : Lepton,
        charge z + charge d = charge a + charge b ∧
        electronNumber z + electronNumber d = electronNumber a + electronNumber b ∧
        muonNumber z + muonNumber d = muonNumber a + muonNumber b ∧
        tauNumber z + tauNumber d = tauNumber a + tauNumber b := by
  rw [mem_leptonConservationOp_iff]
  constructor
  · rintro ⟨c, d, ⟨hQ, hLe, hLm, hLt⟩, rfl | rfl⟩
    · exact ⟨d, hQ, hLe, hLm, hLt⟩
    · exact ⟨c, by omega, by omega, by omega, by omega⟩
  · rintro ⟨d, hQ, hLe, hLm, hLt⟩
    exact ⟨z, d, ⟨hQ, hLe, hLm, hLt⟩, Or.inl rfl⟩

/-- Boolean membership characterization for `leptonConservationOp`. -/
@[simp] theorem mem_leptonConservationOp_iff_bool {a b z : Lepton} :
    z ∈ leptonConservationOp a b ↔ inConsBool a b z = true := by
  simp only [leptonConservationOp, leptonConservationFinset, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_univ, true_and, inConsBool, List.any_eq_true, mem_allLeptons, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq]

/-- Electron-electron-neutrino interaction: `e ⊗ ν_e = {e, ν_e}`. -/
theorem leptonConservationOp_e_nu_e :
    leptonConservationOp .e .nu_e = {.e, .nu_e} := by
  ext z
  simp only [mem_leptonConservationOp_iff_bool, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases z <;> decide

/-- Muon-muon-neutrino interaction: `μ ⊗ ν_μ = {μ, ν_μ}`. -/
theorem leptonConservationOp_mu_nu_mu :
    leptonConservationOp .mu .nu_mu = {.mu, .nu_mu} := by
  ext z
  simp only [mem_leptonConservationOp_iff_bool, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases z <;> decide

/-- Electron-muon-neutrino interaction: `e ⊗ ν_μ = {e, ν_μ, μ, ν_e}`. -/
theorem leptonConservationOp_e_nu_mu :
    leptonConservationOp .e .nu_mu = {.e, .nu_mu, .mu, .nu_e} := by
  ext z
  simp only [mem_leptonConservationOp_iff_bool, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases z <;> decide

/-- Electron-positron annihilation-production channel: `e ⊗ e^+ = Set.univ`. -/
theorem leptonConservationOp_e_ePos :
    leptonConservationOp .e .ePos = Set.univ := by
  ext z
  simp only [mem_leptonConservationOp_iff_bool, Set.mem_univ, iff_true]
  cases z <;> decide

/-! ### Section 3: Printed Interaction Hyperoperation and 143-of-144 Comparison -/

/-- Row 0 (`e`) of the printed lepton interaction table (Table 2). -/
protected def Lepton.tableRow0 : Lepton → List Lepton
  | .e => [.e]
  | .nu_e => [.e, .nu_e]
  | .ePos => allLeptons
  | .nubar_e => negSectorLeptons
  | .mu => [.e, .mu]
  | .nu_mu => [.e, .mu, .nu_e, .nu_mu]
  | .muPos => [.e, .muPos, .nubar_mu, .nu_e]
  | .nubar_mu => [.e, .nubar_mu]
  | .tau => [.e, .tau]
  | .nu_tau => [.e, .tau, .nu_e, .nu_tau]
  | .tauPos => [.e, .tauPos, .nubar_tau, .nu_e]
  | .nubar_tau => [.e, .nubar_tau]

/-- Row 1 (`ν_e`) of the printed lepton interaction table (Table 2). -/
protected def Lepton.tableRow1 : Lepton → List Lepton
  | .e => [.e, .nu_e]
  | .nu_e => [.nu_e]
  | .ePos => posSectorLeptons
  | .nubar_e => allLeptons
  | .mu => [.e, .mu, .nu_e, .nu_mu]
  | .nu_mu => [.nu_e, .nu_mu]
  | .muPos => [.muPos, .nu_e]
  | .nubar_mu => [.e, .muPos, .nubar_mu, .nu_e]
  | .tau => [.e, .tau, .nu_e, .nu_tau]
  | .nu_tau => [.nu_e, .nu_tau]
  | .tauPos => [.tauPos, .nu_e]
  | .nubar_tau => [.e, .tauPos, .nubar_tau, .nu_e]

/-- Row 2 (`e⁺`) of the printed lepton interaction table (Table 2). -/
protected def Lepton.tableRow2 : Lepton → List Lepton
  | .e => allLeptons
  | .nu_e => posSectorLeptons
  | .ePos => [.ePos]
  | .nubar_e => [.ePos, .nubar_e]
  | .mu => [.ePos, .mu, .nubar_e, .nu_mu]
  | .nu_mu => [.ePos, .nu_mu]
  | .muPos => [.ePos, .muPos]
  | .nubar_mu => [.ePos, .muPos, .nubar_e, .nubar_mu]
  | .tau => [.ePos, .tau, .nubar_e, .nu_tau]
  | .nu_tau => [.ePos, .nu_tau]
  | .tauPos => [.ePos, .tauPos]
  | .nubar_tau => [.ePos, .tauPos, .nubar_e, .nubar_tau]

/-- Row 3 (`ν̄_e`) of the printed lepton interaction table (Table 2). -/
protected def Lepton.tableRow3 : Lepton → List Lepton
  | .e => negSectorLeptons
  | .nu_e => allLeptons
  | .ePos => [.ePos, .nubar_mu]
  | .nubar_e => [.nubar_e]
  | .mu => [.mu, .nubar_e]
  | .nu_mu => [.ePos, .mu, .nubar_e, .nu_mu]
  | .muPos => [.ePos, .muPos, .nubar_e, .nubar_mu]
  | .nubar_mu => [.nubar_e, .nubar_mu]
  | .tau => [.tau, .nubar_e]
  | .nu_tau => [.ePos, .tau, .nubar_e, .nu_tau]
  | .tauPos => [.ePos, .tauPos, .nubar_e, .nubar_tau]
  | .nubar_tau => [.nubar_e, .nubar_tau]

/-- Row 4 (`μ`) of the printed lepton interaction table (Table 2). -/
protected def Lepton.tableRow4 : Lepton → List Lepton
  | .e => [.e, .mu]
  | .nu_e => [.e, .mu, .nu_e, .nu_mu]
  | .ePos => [.ePos, .mu, .nubar_e, .nu_mu]
  | .nubar_e => [.mu, .nubar_e]
  | .mu => [.mu]
  | .nu_mu => [.mu, .nu_mu]
  | .muPos => allLeptons
  | .nubar_mu => negSectorLeptons
  | .tau => [.mu, .tau]
  | .nu_tau => [.mu, .tau, .nu_mu, .nu_tau]
  | .tauPos => [.mu, .tauPos, .nubar_tau, .nu_mu]
  | .nubar_tau => [.mu, .nubar_tau]

/-- Row 5 (`ν_μ`) of the printed lepton interaction table (Table 2). -/
protected def Lepton.tableRow5 : Lepton → List Lepton
  | .e => [.e, .mu, .nu_e, .nu_mu]
  | .nu_e => [.nu_e, .nu_mu]
  | .ePos => [.ePos, .nu_mu]
  | .nubar_e => [.ePos, .mu, .nubar_e, .nu_mu]
  | .mu => [.mu, .nu_mu]
  | .nu_mu => [.nu_mu]
  | .muPos => posSectorLeptons
  | .nubar_mu => allLeptons
  | .tau => [.mu, .tau, .nu_mu, .nu_tau]
  | .nu_tau => [.nu_mu, .nu_tau]
  | .tauPos => [.tauPos, .nu_mu]
  | .nubar_tau => [.mu, .tauPos, .nubar_tau, .nu_mu]

/-- Row 6 (`μ⁺`) of the printed lepton interaction table (Table 2). -/
protected def Lepton.tableRow6 : Lepton → List Lepton
  | .e => [.e, .muPos, .nubar_mu, .nu_e]
  | .nu_e => [.muPos, .nu_e]
  | .ePos => [.ePos, .muPos]
  | .nubar_e => [.ePos, .muPos, .nubar_e, .nubar_mu]
  | .mu => allLeptons
  | .nu_mu => posSectorLeptons
  | .muPos => [.muPos]
  | .nubar_mu => [.muPos, .nubar_mu]
  | .tau => [.muPos, .tau, .nubar_mu, .nu_tau]
  | .nu_tau => [.muPos, .nu_tau]
  | .tauPos => [.muPos, .tauPos]
  | .nubar_tau => [.muPos, .tauPos, .nubar_mu, .nubar_tau]

/-- Row 7 (`ν̄_μ`) of the printed lepton interaction table (Table 2). -/
protected def Lepton.tableRow7 : Lepton → List Lepton
  | .e => [.e, .nubar_mu]
  | .nu_e => [.e, .muPos, .nubar_mu, .nu_e]
  | .ePos => [.ePos, .muPos, .nubar_e, .nubar_mu]
  | .nubar_e => [.nubar_e, .nubar_mu]
  | .mu => negSectorLeptons
  | .nu_mu => allLeptons
  | .muPos => [.nubar_mu, .muPos]
  | .nubar_mu => [.nubar_mu]
  | .tau => [.tau, .nubar_mu]
  | .nu_tau => [.muPos, .tau, .nubar_mu, .nu_tau]
  | .tauPos => [.muPos, .tauPos, .nubar_mu, .nubar_tau]
  | .nubar_tau => [.nubar_mu, .nubar_tau]

/-- Row 8 (`τ`) of the printed lepton interaction table (Table 2). -/
protected def Lepton.tableRow8 : Lepton → List Lepton
  | .e => [.e, .tau]
  | .nu_e => [.e, .tau, .nu_e, .nu_tau]
  | .ePos => [.ePos, .tau, .nubar_e, .nu_tau]
  | .nubar_e => [.tau, .nubar_e]
  | .mu => [.mu, .tau]
  | .nu_mu => [.mu, .tau, .nu_mu, .nu_tau]
  | .muPos => [.muPos, .tau, .nubar_mu, .nu_tau]
  | .nubar_mu => [.tau, .nubar_mu]
  | .tau => [.tau]
  | .nu_tau => [.tau, .nu_tau]
  | .tauPos => allLeptons
  | .nubar_tau => negSectorLeptons

/-- Row 9 (`ν_τ`) of the printed lepton interaction table (Table 2). -/
protected def Lepton.tableRow9 : Lepton → List Lepton
  | .e => [.e, .tau, .nu_e, .nu_tau]
  | .nu_e => [.nu_e, .nu_tau]
  | .ePos => [.ePos, .nu_tau]
  | .nubar_e => [.ePos, .tau, .nubar_e, .nu_tau]
  | .mu => [.mu, .tau, .nu_mu, .nu_tau]
  | .nu_mu => [.nu_mu, .nu_tau]
  | .muPos => [.muPos, .nu_tau]
  | .nubar_mu => [.muPos, .tau, .nubar_mu, .nu_tau]
  | .tau => [.tau, .nu_tau]
  | .nu_tau => [.nu_tau]
  | .tauPos => posSectorLeptons
  | .nubar_tau => allLeptons

/-- Row 10 (`τ⁺`) of the printed lepton interaction table (Table 2). -/
protected def Lepton.tableRow10 : Lepton → List Lepton
  | .e => [.e, .tauPos, .nubar_tau, .nu_e]
  | .nu_e => [.tauPos, .nu_e]
  | .ePos => [.ePos, .tauPos]
  | .nubar_e => [.ePos, .tauPos, .nubar_e, .nubar_tau]
  | .mu => [.mu, .tauPos, .nubar_tau, .nu_mu]
  | .nu_mu => [.tauPos, .nu_mu]
  | .muPos => [.muPos, .tauPos]
  | .nubar_mu => [.muPos, .tauPos, .nubar_mu, .nubar_tau]
  | .tau => allLeptons
  | .nu_tau => posSectorLeptons
  | .tauPos => [.tauPos]
  | .nubar_tau => [.tauPos, .nubar_tau]

/-- Row 11 (`ν̄_τ`) of the printed lepton interaction table (Table 2). -/
protected def Lepton.tableRow11 : Lepton → List Lepton
  | .e => [.e, .nubar_tau]
  | .nu_e => [.e, .tauPos, .nubar_tau, .nu_e]
  | .ePos => [.ePos, .tauPos, .nubar_e, .nubar_tau]
  | .nubar_e => [.nubar_e, .nubar_tau]
  | .mu => [.mu, .nubar_tau]
  | .nu_mu => [.mu, .tauPos, .nubar_tau, .nu_mu]
  | .muPos => [.muPos, .tauPos, .nubar_mu, .nubar_tau]
  | .nubar_mu => [.nubar_mu, .nubar_tau]
  | .tau => negSectorLeptons
  | .nu_tau => allLeptons
  | .tauPos => [.tauPos, .nubar_tau]
  | .nubar_tau => [.nubar_tau]

/-- Explicit list of particles in cell `(a, b)` of the printed lepton interaction table. -/
def leptonTableList : Lepton → Lepton → List Lepton
  | .e => Lepton.tableRow0
  | .nu_e => Lepton.tableRow1
  | .ePos => Lepton.tableRow2
  | .nubar_e => Lepton.tableRow3
  | .mu => Lepton.tableRow4
  | .nu_mu => Lepton.tableRow5
  | .muPos => Lepton.tableRow6
  | .nubar_mu => Lepton.tableRow7
  | .tau => Lepton.tableRow8
  | .nu_tau => Lepton.tableRow9
  | .tauPos => Lepton.tableRow10
  | .nubar_tau => Lepton.tableRow11

/-- Boolean membership check for `leptonTableList`. -/
def inTableBool (a b z : Lepton) : Bool :=
  inListBool z (leptonTableList a b)

/-- Finset of particles in cell `(a, b)` of the printed lepton interaction table. -/
def leptonTableFinset (a b : Lepton) : Finset Lepton :=
  (leptonTableList a b).toFinset

/-- Set-valued binary hyperoperation `a ⊗ b` given by the printed lepton interaction table. -/
def leptonTableOp (a b : Lepton) : Set Lepton :=
  (leptonTableFinset a b : Set Lepton)

/-- Membership characterization for `leptonTableOp`. -/
@[simp] theorem mem_leptonTableOp_iff {a b z : Lepton} :
    z ∈ leptonTableOp a b ↔ z ∈ leptonTableList a b := by
  simp [leptonTableOp, leptonTableFinset]

/-- Boolean membership characterization for `leptonTableOp`. -/
theorem mem_leptonTableOp_iff_bool {a b z : Lepton} :
    z ∈ leptonTableOp a b ↔ inTableBool a b z = true := by
  simp [inTableBool]

/-- Every cell `leptonTableOp a b` in the printed lepton interaction table is nonempty. -/
theorem leptonTableOp_nonempty (a b : Lepton) : (leptonTableOp a b).Nonempty := by
  have h : (allLeptons.any fun z ↦ inTableBool a b z) = true := by
    cases a <;> cases b <;> decide
  rw [List.any_eq_true] at h
  rcases h with ⟨z, _, hz⟩
  exact ⟨z, (mem_leptonTableOp_iff_bool).mpr hz⟩

/-- Equip `Lepton` with canonical `Hypergroupoid` using `leptonTableOp`. -/
instance instHypergroupoidLepton : Hypergroupoid Lepton where
  hop := leptonTableOp
  hop_nonempty := leptonTableOp_nonempty

/-- Unfolding `Hypergroupoid.hop` on `Lepton` to `leptonTableOp`. -/
@[simp] theorem hop_lepton_eq (a b : Lepton) :
    Hypergroupoid.hop a b = leptonTableOp a b := rfl

private lemma inTableBool_eq_inConsBool_of_ne (a b z : Lepton)
    (hab : (a, b) ≠ (.nubar_e, .ePos)) :
    inTableBool a b z = inConsBool a b z := by
  have h : ∀ a b : Lepton, (!(a == .nubar_e && b == .ePos)) = true →
      ∀ i : Fin 12, inTableBool a b (Lepton.ofFin i) = inConsBool a b (Lepton.ofFin i) := by
    intro a b
    cases a <;> cases b <;> decide
  have hne : (!(a == .nubar_e && b == .ePos)) = true := by
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    by_contra hcon
    push Not at hcon
    exact hab (Prod.ext hcon.1 hcon.2)
  simpa only [Lepton.ofFin_toFin] using h a b hne (Lepton.toFin z)

/-- The printed interaction table agrees with the physical conservation-law hyperoperation
`leptonConservationOp` on 143 of the 144 pairs `(a, b)`, differing solely at
`(a, b) = (.nubar_e, .ePos)`. -/
theorem leptonTableOp_eq_leptonConservationOp_of_ne {a b : Lepton}
    (hab : (a, b) ≠ (.nubar_e, .ePos)) :
    leptonTableOp a b = leptonConservationOp a b := by
  ext z
  rw [mem_leptonTableOp_iff_bool, mem_leptonConservationOp_iff_bool,
    inTableBool_eq_inConsBool_of_ne a b z hab]

/-- Value of the printed interaction hyperoperation at `(.nubar_e, .ePos)`: `{e⁺, ν̄_μ}`. -/
theorem leptonTableOp_nubar_e_ePos :
    leptonTableOp .nubar_e .ePos = {.ePos, .nubar_mu} := by
  ext z
  simp only [mem_leptonTableOp_iff_bool, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases z <;> decide

/-- Value of the symmetric conservation-law hyperoperation at `(.nubar_e, .ePos)`:
`{e⁺, ν̄_e}`, matching `(e⁺, ν̄_e)`. -/
theorem leptonConservationOp_nubar_e_ePos :
    leptonConservationOp .nubar_e .ePos = {.ePos, .nubar_e} := by
  ext z
  simp only [mem_leptonConservationOp_iff_bool, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases z <;> decide

/-- Value of both hyperoperations at `(.ePos, .nubar_e)`: `{e⁺, ν̄_e}`. -/
theorem leptonTableOp_ePos_nubar_e :
    leptonTableOp .ePos .nubar_e = {.ePos, .nubar_e} := by
  ext z
  simp only [mem_leptonTableOp_iff_bool, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases z <;> decide

end Papers.arxiv_1008_0772

end
