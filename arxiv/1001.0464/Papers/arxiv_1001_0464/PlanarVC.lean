module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kowalczyk, Jin-Yi Cai, "Holant
   Problems for Regular Graphs with Complex Edge Functions", arXiv:1001.0464v3,
   https://arxiv.org/abs/1001.0464v2. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_0464.GadgetsSubdivEval
public import Papers.arxiv_1001_0464.InterpolationCore
public import Papers.arxiv_1001_0464.PlanarVCGrid

import CslibFrontier.Computability.Complexity.CookLevin.Counting
import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.RotationCorrectness
import CslibFrontier.Computability.Complexity.Problems.PlanarPositiveOneInThreeSAT
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Problems.SharpThreeSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.PolyTime.Graph.OrthogonalRotation
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import CslibFrontier.Logics.Propositional.CNF.ExactOne.ModelCount
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `#P`-Hardness of Planar `#VertexCover` on 3-Regular Graphs (`Hol(0, 1)`)

Proves unconditionally under standard Lean axioms that planar 3-regular `Hol(0, 1)` (counting
vertex covers / independent sets on planar 3-regular multigraphs) is `#P`-hard in the complex BSS
oracle model (`hol3Plane_zero_one_sharpPHard`), and deduces `#P`-hardness of general 3-regular
`Hol(0, 1)` (`hol3_zero_one_sharpPHard`).
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
  Cslib.Complexity.Graph.RotationCertificate Cslib.Logic.PL Turing.MultiTapeTM
open scoped Matrix BigOperators

/-! ### Eigenvalue Ratio Condition for `M₁₀(0, 1) = !![1, 1; 1, 2]` -/

private theorem M10_zero_one_spectral :
    (unaryStepMat 0 1 stepU10).det ≠ 0 ∧
      ∃ α β : ℂ, (unaryStepMat 0 1 stepU10).charpoly.IsRoot α ∧
        (unaryStepMat 0 1 stepU10).charpoly.IsRoot β ∧
        ∀ k : ℕ, 1 ≤ k → (α / β) ^ k ≠ 1 := by
  rw [unaryStepMat_stepU10]
  have hM : M10 0 1 = !![(1 : ℂ), 1; 1, 2] := by
    ext i j
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · rw [M10_row_zero]
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;> norm_num
    · rw [M10_row_one]
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;> norm_num
  have hdet : (M10 0 1).det = 1 := by rw [hM]; norm_num [Matrix.det_fin_two]
  have htr : (M10 0 1).trace = 3 := by rw [hM]; norm_num [Matrix.trace_fin_two]
  refine ⟨by rw [hdet]; norm_num, ?_⟩
  let r : ℝ := Real.sqrt 5
  have hr_sq : r ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_lt : r < 3 := by
    have h : r ^ 2 < 3 ^ 2 := by rw [hr_sq]; norm_num
    nlinarith
  let αr : ℝ := (3 + r) / 2
  let βr : ℝ := (3 - r) / 2
  have hαr_pos : 0 < αr := by dsimp [αr]; linarith
  have hβr_pos : 0 < βr := by dsimp [βr]; linarith
  have hsum : (αr : ℂ) + (βr : ℂ) = 3 := by norm_cast; dsimp [αr, βr]; ring
  have hprod : (αr : ℂ) * (βr : ℂ) = 1 := by
    norm_cast; dsimp [αr, βr]
    have : (3 + r) / 2 * ((3 - r) / 2) = (9 - r ^ 2) / 4 := by ring
    rw [this, hr_sq]; norm_num
  have hcp : (M10 0 1).charpoly =
      (Polynomial.X - Polynomial.C (αr : ℂ)) * (Polynomial.X - Polynomial.C (βr : ℂ)) := by
    rw [charpoly_fin_two, htr, hdet, ← hsum, ← hprod]
    simp only [map_add, map_mul]; ring
  refine ⟨(αr : ℂ), (βr : ℂ), by simp [Polynomial.IsRoot, hcp],
    by simp [Polynomial.IsRoot, hcp], ?_⟩
  have hα0 : (αr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hαr_pos)
  have hβ0 : (βr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hβr_pos)
  have hnorm : ‖(αr : ℂ)‖ ≠ ‖(βr : ℂ)‖ := by
    rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hαr_pos.le,
      Real.norm_of_nonneg hβr_pos.le]
    dsimp [αr, βr]; linarith
  exact ratio_not_root_of_unity_of_norm_ne hα0 hβ0 hnorm

/-! ### Complete Base Planar Labeled Grid (`vcBaseGrid`, `vcBaseCert`) -/

/-- Labeled 3-regular planar grid associated to a positive exact-3 CNF `ψ` and rotation certificate
`c₀` of its incidence graph: spoke edges get tag `1`, triangle edges get tag `0`, and dummy padding
pins get tag `1`. -/
@[expose] def vcBaseGrid (ψ : CNF ℕ) (c₀ : RotationCertificate) : LabeledReg3Grid :=
  let G₀ := SAT.incidenceGraph ψ
  let nV := ψ.distinctVars.length
  let nC := ψ.length
  { graph := vcTriGraphPrefix G₀ c₀ nV nC nC
    edgeLabels := List.replicate (3 * nC) 1 ++ List.replicate (3 * nC) 0
    unaryPins := vcPinsPrefix G₀ nV }

/-- Matching genus-0 rotation certificate on `pinGraph (vcBaseGrid ψ c₀)`. -/
@[expose] def vcBaseCert (ψ : CNF ℕ) (c₀ : RotationCertificate) : RotationCertificate :=
  let G₀ := SAT.incidenceGraph ψ
  let nV := ψ.distinctVars.length
  let nC := ψ.length
  vcPinCertPrefix G₀ (vcTriCertPrefix c₀ nC nC) nC nV

/-- `vcBaseGrid` paired with `vcBaseCert` is a valid planar 3-regular labeled grid. -/
theorem isPlaneLabeledReg3Grid_vcBase {ψ : CNF ℕ} {c₀ : RotationCertificate}
    (h3 : ∀ c ∈ ψ, c.length = 3) (hcnt : ∀ x, ψ.vars.count x ≤ 3)
    (hc₀ : verifyGenusZero (SAT.incidenceGraph ψ) c₀ = true) :
    IsPlaneLabeledReg3Grid (vcBaseGrid ψ c₀, vcBaseCert ψ c₀) := by
  let G₀ := SAT.incidenceGraph ψ
  let nV := ψ.distinctVars.length
  let nC := ψ.length
  let GTri := vcTriGraphPrefix G₀ c₀ nV nC nC
  have hrot₀ : verifyRotation G₀ c₀ = true := ((verifyGenusZero_eq_true_iff G₀ c₀).mp hc₀).1
  obtain ⟨hElen, _⟩ := incidenceGraph_edges_len3 h3
  have hG₀_elen : G₀.edges.length = 3 * nC := hElen
  have hGTri_v : GTri.vertices =
      List.range nV ++ (List.range (3 * nC)).map (fun t => nV + nC + t) := by
    simp [GTri]
  have hGTri_elen : GTri.edges.length = 6 * nC := by
    simp only [GTri, vcTriGraphPrefix_edges, List.length_append, List.length_flatMap,
      vcSpokeBlock_length, List.length_cons, List.length_nil, List.length_drop, List.length_range,
      List.map_const', List.sum_replicate, smul_eq_mul, hG₀_elen]
    omega
  have hnod : GTri.vertices.Nodup := by
    rw [hGTri_v, List.nodup_append]
    refine ⟨List.nodup_range, (List.nodup_range.map fun a b h => by omega), fun a ha b hb hab => ?_⟩
    subst hab; have := List.mem_range.mp ha
    obtain ⟨t, _, heq⟩ := List.mem_map.mp hb; omega
  have hTri_gen := verifyGenusZero_vcTriPrefix h3 hc₀ nC le_rfl
  have hTri_decl : ∀ u ∈ GTri.incidenceVertices, u ∈ GTri.vertices := by
    intro u hu
    have hrot := ((verifyGenusZero_eq_true_iff GTri _).mp hTri_gen).1
    have h1 := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp
      ((Bool.and_eq_true ..).mp hrot).1).1).1
    obtain ⟨v, hv, hveq⟩ := List.any_eq_true.mp ((List.all_eq_true.mp h1) u hu)
    rwa [← of_decide_eq_true hveq]
  have hend : ∀ e ∈ GTri.edges, e.1 ∈ GTri.vertices ∧ e.2 ∈ GTri.vertices :=
    (endpointsDeclared_iff GTri).mp hTri_decl
  have hpinMem : ∀ p ∈ vcPinsPrefix G₀ nV, p.1 ∈ GTri.vertices := by
    intro p hp
    obtain ⟨u, hu, _, rfl⟩ := mem_vcPinsPrefix.mp hp
    rw [hGTri_v]; exact List.mem_append_left _ (List.mem_range.mpr hu)
  have hpinDeg : ∀ v ∈ GTri.vertices,
      pinDeg (vcBaseGrid ψ c₀) v = if v < nV then 3 - vertDeg G₀ v else 0 := by
    intro v _
    rw [pinDeg_eq_countP]
    exact countP_vcPinsPrefix G₀ nV v
  have hdegTri : ∀ v ∈ GTri.vertices,
      vertDeg GTri v = if v < nV then vertDeg G₀ v else 3 := by
    intro v hv
    have hspoke : ((List.range nC).flatMap (vcSpokeBlock G₀ c₀ nV nC)).map Prod.fst =
        G₀.edges.map Prod.fst := by
      apply List.ext_getElem
      · rw [List.length_map, List.length_map, vcSpokeList_length, hG₀_elen]
      · intro idx hidx _
        have hidx3 : idx < 3 * nC := by
          rw [List.length_map, vcSpokeList_length] at hidx; exact hidx
        rw [List.getElem_map, List.getElem_map, vcSpokeList_getElem_fst G₀ c₀ nV nC nC idx hidx3,
          List.getD_eq_getElem _ _ (by rw [hG₀_elen]; exact hidx3)]
    have hdrop0 : G₀.edges.drop (3 * nC) = [] := List.drop_eq_nil_of_le (by omega)
    have hsplit : ∀ l : List (ℕ × ℕ),
        (l.map fun e => (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)).sum =
        ((l.map Prod.fst).map fun u => if u = v then 1 else 0).sum +
        ((l.map Prod.snd).map fun u => if u = v then 1 else 0).sum := fun l => by
      induction l with | nil => simp | cons a t ih => simp [ih]; omega
    rw [vertDeg_eq_sum_edges, show GTri.edges = _ from vcTriGraphPrefix_edges G₀ c₀ nV nC nC]
    simp only [hdrop0, List.append_nil, List.map_append, List.sum_append]
    rw [hsplit, hspoke]
    by_cases hvLt : v < nV
    · rw [ite_eq_left hvLt]
      have hfst0 : ((G₀.edges.map Prod.fst).map fun u => if u = v then 1 else 0).sum =
          vertDeg G₀ v := by
        rw [vertDeg_eq_sum_edges, hsplit]
        have hsnd0 : ((G₀.edges.map Prod.snd).map fun u => if u = v then 1 else 0).sum = 0 := by
          apply List.sum_eq_zero; intro k hk
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hk; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
          have := (SAT.incidenceGraph_bipartite he).2.1; simp [show e.2 ≠ v by omega]
        omega
      have hsnd1 : ((((List.range nC).flatMap (vcSpokeBlock G₀ c₀ nV nC)).map Prod.snd).map
          fun u => if u = v then 1 else 0).sum = 0 := by
        apply List.sum_eq_zero; intro k hk
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hk; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
        obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp he
        rw [vcSpokeBlock_eq_cons] at hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl <;> dsimp only <;> split_ifs <;> omega
      have htri0 : (((List.range nC).flatMap fun j =>
          [(nV + nC + 3 * j, nV + nC + 3 * j + 1), (nV + nC + 3 * j + 1, nV + nC + 3 * j + 2),
           (nV + nC + 3 * j + 2, nV + nC + 3 * j)]).map
          fun e => (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)).sum = 0 := by
        apply List.sum_eq_zero; intro k hk; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
        simp only [List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at he
        obtain ⟨j, _, rfl | rfl | rfl⟩ := he <;>
          simp only [show nV + nC + 3 * j ≠ v by omega, show nV + nC + 3 * j + 1 ≠ v by omega,
            show nV + nC + 3 * j + 2 ≠ v by omega, ↓reduceIte, add_zero]
      rw [hfst0, hsnd1, htri0]; change vertDeg G₀ v + 0 + 0 = vertDeg G₀ v; omega
    · rw [ite_eq_right hvLt]; rw [hGTri_v] at hv
      rcases List.mem_append.mp hv with hv | hv
      · exact absurd (List.mem_range.mp hv) hvLt
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
        have htLt : t < 3 * nC := List.mem_range.mp ht
        have hfst0 : ((G₀.edges.map Prod.fst).map fun u =>
            if u = nV + nC + t then 1 else 0).sum = 0 := by
          apply List.sum_eq_zero; intro k hk
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hk; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
          have := (SAT.incidenceGraph_bipartite he).1; simp [show e.1 ≠ nV + nC + t by omega]
        have htri_ind : ∀ (a b : ℕ), b < 3 →
            (if a = a + b then 1 else 0) + (if a + 1 = a + b then 1 else 0) +
              (if a + 2 = a + b then 1 else 0) = 1 := fun a b hb => by
          rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;>
            simp only [show a ≠ a + 1 by omega, show a ≠ a + 2 by omega,
              show a + 1 ≠ a by omega, show a + 1 ≠ a + 2 by omega, show a + 2 ≠ a by omega,
              show a + 2 ≠ a + 1 by omega, ↓reduceIte, add_zero, zero_add]
        have hsnd_j : ∀ m ≤ nC,
            ((((List.range m).flatMap (vcSpokeBlock G₀ c₀ nV nC)).map Prod.snd).map
              fun u => if u = nV + nC + t then 1 else 0).sum =
            if t / 3 < m then 1 else 0 := fun m hm => by
          induction m with
          | zero => simp
          | succ m ihm =>
              have hmLt : m < nC := Nat.lt_of_succ_le hm
              simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton,
                List.map_append, List.sum_append, ihm hmLt.le, vcSpokeBlock_eq_cons]
              obtain ⟨_, _, _, hi1_bc, _, _⟩ := incidenceGraph_clause_cycle h3 hrot₀ hmLt
              by_cases htm : t / 3 = m
              · have hnot : ¬ t / 3 < m := by omega
                have hlt' : t / 3 < m + 1 := by omega
                have htb : nV + nC + t = (nV + nC + 3 * m) + t % 3 := by omega
                simp only [hnot, hlt', ↓reduceIte, zero_add, List.map_cons, List.map_nil,
                  List.sum_cons, List.sum_nil, add_zero]
                rcases hi1_bc with h1 | h1
                · simp only [h1, show 6 * m + 5 ≠ 6 * m + 3 by omega, ↓reduceIte, htb]
                  have := htri_ind (nV + nC + 3 * m) (t % 3) (Nat.mod_lt t (by decide)); omega
                · simp only [h1, show 6 * m + 3 ≠ 6 * m + 5 by omega, ↓reduceIte, htb]
                  have := htri_ind (nV + nC + 3 * m) (t % 3) (Nat.mod_lt t (by decide)); omega
              · have hiff : t / 3 < m + 1 ↔ t / 3 < m := by omega
                simp only [hiff, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                have h0 : nV + nC + 3 * m ≠ nV + nC + t := by omega
                have h1 : nV + nC + 3 * m + 1 ≠ nV + nC + t := by omega
                have h2 : nV + nC + 3 * m + 2 ≠ nV + nC + t := by omega
                simp only [h0, ↓reduceIte, zero_add]
                split_ifs <;> omega
        have htri_j : ∀ m,
            (((List.range m).flatMap fun j =>
              [(nV + nC + 3 * j, nV + nC + 3 * j + 1), (nV + nC + 3 * j + 1, nV + nC + 3 * j + 2),
               (nV + nC + 3 * j + 2, nV + nC + 3 * j)]).map
              fun e => (if e.1 = nV + nC + t then 1 else 0) +
                (if e.2 = nV + nC + t then 1 else 0)).sum =
            if t / 3 < m then 2 else 0 := fun m => by
          induction m with
          | zero => simp
          | succ m ihm =>
              simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton,
                List.map_append, List.sum_append, ihm, List.map_cons, List.map_nil,
                List.sum_cons, List.sum_nil, add_zero]
              by_cases htm : t / 3 = m
              · have htb : nV + nC + t = (nV + nC + 3 * m) + t % 3 := by omega
                simp only [show ¬ t / 3 < m by omega, show t / 3 < m + 1 by omega, ↓reduceIte,
                  zero_add, htb]
                have := htri_ind (nV + nC + 3 * m) (t % 3) (Nat.mod_lt t (by decide)); omega
              · have hiff : t / 3 < m + 1 ↔ t / 3 < m := by omega
                simp only [hiff, show nV + nC + 3 * m ≠ nV + nC + t by omega,
                  show nV + nC + 3 * m + 1 ≠ nV + nC + t by omega,
                  show nV + nC + 3 * m + 2 ≠ nV + nC + t by omega, ↓reduceIte, add_zero]
        rw [hfst0, hsnd_j nC le_rfl, htri_j nC]
        have hdiv : t / 3 < nC := by omega
        simp [hdiv]
  refine ⟨⟨hnod, ?_, hend, hpinMem, fun v hv => ?_⟩,
    verifyGenusZero_vcPinPrefix h3 hcnt hc₀ nV le_rfl⟩
  · change (List.replicate (3 * nC) 1 ++ List.replicate (3 * nC) 0).length = GTri.edges.length
    rw [hGTri_elen]; simp; omega
  · change vertDeg GTri v + pinDeg (vcBaseGrid ψ c₀) v = 3
    rw [hdegTri v hv, hpinDeg v hv]
    by_cases hvLt : v < nV
    · have hb : 1 ≤ vertDeg G₀ v ∧ vertDeg G₀ v ≤ 3 := incidenceGraph_var_deg_bounds hcnt hvLt
      simp only [hvLt, ↓reduceIte]; omega
    · simp [hvLt]

/-! ### Exact Model-Count Evaluation on `vcBaseGrid` -/

/-- Clause-triangle evaluation identity: a `[0, 1, 1]` triangle joined by three `!![-1/3, 1; 1, 0]`
spokes to Boolean spins `u₀, u₁, u₂` evaluates to `1` iff exactly one `uᵢ` is `true`, and `0`
otherwise. -/
private theorem clauseTriangle_eval (u₀ u₁ u₂ : Bool) :
    let w := edgeWeight (-1 / 3) 1 0
    (∑ t : Fin 3 → Bool,
      w u₀ (t 0) * w u₁ (t 1) * w u₂ (t 2) *
        edgeWeight 0 1 1 (t 0) (t 1) * edgeWeight 0 1 1 (t 1) (t 2) *
        edgeWeight 0 1 1 (t 2) (t 0)) =
      if [u₀, u₁, u₂].countP id = 1 then (1 : ℂ) else 0 := by
  intro w
  have hsum : ∀ f : (Fin 3 → Bool) → ℂ, (∑ t : Fin 3 → Bool, f t) =
      f ![false, false, false] + f ![false, false, true] + f ![false, true, false] +
      f ![false, true, true] + f ![true, false, false] + f ![true, false, true] +
      f ![true, true, false] + f ![true, true, true] := fun f => by
    let e3 : (Bool × Bool) × Bool ≃ (Fin 3 → Bool) :=
      { toFun := fun p => ![p.1.1, p.1.2, p.2], invFun := fun g => ((g 0, g 1), g 2),
        left_inv := fun _ => rfl, right_inv := fun g => by ext i; fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    change (((f ![true, true, true] + f ![true, true, false]) +
        (f ![true, false, true] + f ![true, false, false])) +
      ((f ![false, true, true] + f ![false, true, false]) +
        (f ![false, false, true] + f ![false, false, false]))) = _
    ring
  rw [hsum]
  cases u₀ <;> cases u₁ <;> cases u₂ <;> simp [w]
  norm_num

private theorem hol3LabeledRaw_vcBase_eq_oneModelCount {ψ : CNF ℕ} {c₀ : RotationCertificate}
    (h3 : ∀ c ∈ ψ, c.length = 3)
    (hpos : ∀ c ∈ ψ, ∀ l ∈ c, l.2 = true)
    (hrot₀ : verifyRotation (SAT.incidenceGraph ψ) c₀ = true) :
    let binSigsVC := Function.update (fun _ : ℕ => edgeSig 0 1) 1
      (symSigOfMat !![(-1 : ℂ) / 3, 1; 1, 0])
    let unarySigsVC : ℕ → SymSig 1 := fun _ => ![1, 1]
    hol3LabeledRaw binSigsVC unarySigsVC (vcBaseGrid ψ c₀) = (ψ.oneModelCount : ℂ) := by
  intro binSigsVC unarySigsVC
  let G₀ := SAT.incidenceGraph ψ
  let nV := ψ.distinctVars.length
  let nC := ψ.length
  let GTri := vcTriGraphPrefix G₀ c₀ nV nC nC
  obtain ⟨hElen, hEget⟩ := incidenceGraph_edges_len3 h3
  have hG₀_elen : G₀.edges.length = 3 * nC := hElen
  have hGTri_v : GTri.vertices =
      List.range nV ++ (List.range (3 * nC)).map (fun t => nV + nC + t) := by
    simp [GTri]
  have hVlen : GTri.vertices.length = nV + 3 * nC := by rw [hGTri_v]; simp
  have hnod : GTri.vertices.Nodup := by
    rw [hGTri_v, List.nodup_append]
    refine ⟨List.nodup_range, (List.nodup_range.map fun a b h => by omega), fun a ha b hb hab => ?_⟩
    subst hab; have := List.mem_range.mp ha; obtain ⟨t, _, heq⟩ := List.mem_map.mp hb; omega
  have hGTri_elen : GTri.edges.length = 6 * nC := by
    simp [GTri, vcTriGraphPrefix_edges, vcSpokeBlock_length, List.length_flatMap,
      List.sum_replicate, smul_eq_mul, hG₀_elen]; omega
  let eT : (Fin nC → Fin 3 → Bool) ≃ (Fin (3 * nC) → Bool) :=
    { toFun := fun f i => f ⟨i.val / 3, by omega⟩ ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
      invFun := fun g j r => g ⟨3 * j.val + r.val, by omega⟩
      left_inv := fun f => by
        ext j r
        have h1 : (3 * j.val + r.val) / 3 = j.val := by omega
        have h2 : (3 * j.val + r.val) % 3 = r.val := by omega
        simp [h1, h2]
      right_inv := fun g => by
        funext i; dsimp only; congr 1; apply Fin.ext; exact Nat.div_add_mod i.val 3 }
  let splitV : (Fin nV → Bool) × (Fin nC → Fin 3 → Bool) ≃ (Fin GTri.vertices.length → Bool) :=
    ((Equiv.refl _).prodCongr eT).trans <|
      (Equiv.sumArrowEquivProdArrow (Fin nV) (Fin (3 * nC)) Bool).symm.trans
        (Equiv.arrowCongr (finSumFinEquiv.trans (finCongr hVlen.symm)) (Equiv.refl Bool))
  have hAtV : ∀ σV σT (v : ℕ) (hv : v < nV),
      assignAt GTri (splitV (σV, σT)) v = σV ⟨v, hv⟩ := by
    intro σV σT v hv
    have hidx : v < GTri.vertices.length := by rw [hVlen]; omega
    have hv' : GTri.vertices[v]'hidx = v := by
      have hgd : GTri.vertices.getD v 0 = v := by
        rw [hGTri_v, List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_append_left (by simp only [List.length_range]; exact hv)]
        simp
      rw [← List.getD_eq_getElem _ 0 hidx, hgd]
    have hass := assignAt_getElem GTri hnod (splitV (σV, σT)) ⟨v, hidx⟩
    rw [hv'] at hass; rw [hass]
    simp only [splitV, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      Equiv.arrowCongr_apply, Equiv.symm_trans_apply, Equiv.sumArrowEquivProdArrow,
      Equiv.coe_fn_symm_mk, Function.comp_apply]
    have h1 : (finCongr hVlen.symm).symm ⟨v, hidx⟩ = Fin.castAdd (3 * nC) ⟨v, hv⟩ :=
      Fin.ext rfl
    rw [h1, finSumFinEquiv_symm_apply_castAdd]; rfl
  have hAtT : ∀ σV σT (j : Fin nC) (r : Fin 3),
      assignAt GTri (splitV (σV, σT)) (nV + nC + 3 * j.val + r.val) = σT j r := by
    intro σV σT j r
    have hidx : nV + (3 * j.val + r.val) < GTri.vertices.length := by rw [hVlen]; omega
    have hv' : GTri.vertices[nV + (3 * j.val + r.val)]'hidx = nV + nC + 3 * j.val + r.val := by
      have hgd : GTri.vertices.getD (nV + (3 * j.val + r.val)) 0 = nV + nC + 3 * j.val + r.val := by
        rw [hGTri_v, List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_append_right (by simp)]
        simp only [List.length_range, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_range]
        omega
      rw [← List.getD_eq_getElem _ 0 hidx, hgd]
    have hass := assignAt_getElem GTri hnod (splitV (σV, σT)) ⟨nV + (3 * j.val + r.val), hidx⟩
    rw [hv'] at hass; rw [hass]
    simp only [splitV, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      Equiv.arrowCongr_apply, Equiv.symm_trans_apply, Equiv.sumArrowEquivProdArrow,
      Equiv.coe_fn_symm_mk, Function.comp_apply]
    have h1 : (finCongr hVlen.symm).symm ⟨nV + (3 * j.val + r.val), hidx⟩ =
        Fin.natAdd nV ⟨3 * j.val + r.val, by omega⟩ := Fin.ext rfl
    rw [h1, finSumFinEquiv_symm_apply_natAdd]
    change eT σT ⟨3 * j.val + r.val, by omega⟩ = σT j r
    simp only [eT, Equiv.coe_fn_mk]
    have hdiv : (3 * j.val + r.val) / 3 = j.val := by omega
    have hmod : (3 * j.val + r.val) % 3 = r.val := by omega
    simp [hdiv, hmod]
  have hpin1 : ∀ σ : Fin GTri.vertices.length → Bool,
      (∏ k : Fin (vcPinsPrefix G₀ nV).length,
        let u := unarySigsVC (vcPinsPrefix G₀ nV)[k.val].2
        unaryWeight (u 0) (u 1) (assignAt GTri σ (vcPinsPrefix G₀ nV)[k.val].1)) = 1 := fun σ =>
    Finset.prod_eq_one fun k _ => by dsimp only [unarySigsVC]; exact unaryWeight_one_one _
  have hdropPin : hol3LabeledRaw binSigsVC unarySigsVC (vcBaseGrid ψ c₀) =
      ∑ σ : Fin GTri.vertices.length → Bool,
        ∏ e : Fin GTri.edges.length,
          let f := binSigsVC ((List.replicate (3 * nC) 1 ++ List.replicate (3 * nC) 0).getD e.val 0)
          edgeWeight (f 0) (f 1) (f 2)
            (assignAt GTri σ GTri.edges[e.val].1) (assignAt GTri σ GTri.edges[e.val].2) := by
    rw [hol3LabeledRaw_eq_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hp : (∏ k : Fin (vcBaseGrid ψ c₀).unaryPins.length,
        let u := unarySigsVC (vcBaseGrid ψ c₀).unaryPins[k.val].2
        unaryWeight (u 0) (u 1)
          (assignAt (vcBaseGrid ψ c₀).graph σ (vcBaseGrid ψ c₀).unaryPins[k.val].1)) = 1 :=
      hpin1 σ
    rw [hp, mul_one]; rfl
  rw [hdropPin, ← Equiv.sum_comp splitV, Fintype.sum_prod_type]
  have hbin1 : ∀ x y : Bool,
      edgeWeight (binSigsVC 1 0) (binSigsVC 1 1) (binSigsVC 1 2) x y =
        edgeWeight (-1 / 3) 1 0 x y := fun x y => by
    simp [binSigsVC]
  have hbin0 : ∀ x y : Bool,
      edgeWeight (binSigsVC 0 0) (binSigsVC 0 1) (binSigsVC 0 2) x y =
        edgeWeight 0 1 1 x y := fun x y => by simp [binSigsVC]
  have hinner : ∀ σV : Fin nV → Bool,
      (∑ σT : Fin nC → Fin 3 → Bool,
        ∏ e : Fin GTri.edges.length,
          let f := binSigsVC ((List.replicate (3 * nC) 1 ++ List.replicate (3 * nC) 0).getD e.val 0)
          edgeWeight (f 0) (f 1) (f 2)
            (assignAt GTri (splitV (σV, σT)) GTri.edges[e.val].1)
            (assignAt GTri (splitV (σV, σT)) GTri.edges[e.val].2)) =
      if ψ.evalOne (fun x => if h : ψ.distinctVars.idxOf x < nV then σV ⟨_, h⟩ else false) = true
      then (1 : ℂ) else 0 := by
    intro σV
    let assignV : ℕ → Bool := fun x => if h : ψ.distinctVars.idxOf x < nV then σV ⟨_, h⟩ else false
    have hprod_factor : ∀ σT : Fin nC → Fin 3 → Bool,
        (∏ e : Fin GTri.edges.length,
          let f := binSigsVC ((List.replicate (3 * nC) 1 ++ List.replicate (3 * nC) 0).getD e.val 0)
          edgeWeight (f 0) (f 1) (f 2)
            (assignAt GTri (splitV (σV, σT)) GTri.edges[e.val].1)
            (assignAt GTri (splitV (σV, σT)) GTri.edges[e.val].2)) =
        ∏ j : Fin nC,
          let i1 := c₀.successor.getD (6 * j.val + 1) 0
          let u (r : Fin 3) :=
            assignV (ψ[j.val][r.val]'(by rw [h3 _ (List.getElem_mem j.isLt)]; exact r.isLt)).1
          let w := edgeWeight (-1 / 3) 1 0
          (if i1 = 6 * j.val + 3 then w (u 0) (σT j 0) * w (u 1) (σT j 1) * w (u 2) (σT j 2)
           else w (u 0) (σT j 0) * w (u 2) (σT j 1) * w (u 1) (σT j 2)) *
          edgeWeight 0 1 1 (σT j 0) (σT j 1) *
          edgeWeight 0 1 1 (σT j 1) (σT j 2) *
          edgeWeight 0 1 1 (σT j 2) (σT j 0) := by
      intro σT
      have hdrop0 : G₀.edges.drop (3 * nC) = [] := List.drop_eq_nil_of_le (by omega)
      let eSplit : Fin (3 * nC) ⊕ Fin (3 * nC) ≃ Fin GTri.edges.length :=
        finSumFinEquiv.trans (finCongr (by rw [hGTri_elen]; omega))
      rw [← Equiv.prod_comp eSplit, Fintype.prod_sum_type]
      let eJR : Fin nC × Fin 3 ≃ Fin (3 * nC) :=
        { toFun := fun p => ⟨3 * p.1.val + p.2.val, by omega⟩
          invFun := fun i => (⟨i.val / 3, by omega⟩, ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩)
          left_inv := fun p => by
            ext
            · simp [show (3 * p.1.val + p.2.val) / 3 = p.1.val by omega]
            · simp [show (3 * p.1.val + p.2.val) % 3 = p.2.val by omega]
          right_inv := fun i => Fin.ext (Nat.div_add_mod i.val 3) }
      have hL : (∏ e : Fin (3 * nC),
          let idx := (eSplit (Sum.inl e)).val
          let f := binSigsVC ((List.replicate (3 * nC) 1 ++ List.replicate (3 * nC) 0).getD idx 0)
          edgeWeight (f 0) (f 1) (f 2)
            (assignAt GTri (splitV (σV, σT)) GTri.edges[idx].1)
            (assignAt GTri (splitV (σV, σT)) GTri.edges[idx].2)) =
          ∏ j : Fin nC,
            let i1 := c₀.successor.getD (6 * j.val + 1) 0
            let u (r : Fin 3) :=
              assignV (ψ[j.val][r.val]'(by rw [h3 _ (List.getElem_mem j.isLt)]; exact r.isLt)).1
            let w := edgeWeight (-1 / 3) 1 0
            if i1 = 6 * j.val + 3 then w (u 0) (σT j 0) * w (u 1) (σT j 1) * w (u 2) (σT j 2)
            else w (u 0) (σT j 0) * w (u 2) (σT j 1) * w (u 1) (σT j 2) := by
        rw [← Equiv.prod_comp eJR, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Fin.prod_univ_three]
        obtain ⟨_, _, _, hi1_bc, _, _⟩ := incidenceGraph_clause_cycle h3 hrot₀ j.isLt
        have hgetSpoke : ∀ r : Fin 3,
            let idx := 3 * j.val + r.val
            let i0 := 6 * j.val + 1; let i1 := c₀.successor.getD i0 0
            GTri.edges.getD idx (0, 0) =
              ((G₀.edges.getD idx (0, 0)).1,
               if 6 * j.val + 2 * r.val + 1 = i0 then nV + nC + 3 * j.val
               else if 6 * j.val + 2 * r.val + 1 = i1 then nV + nC + 3 * j.val + 1
               else nV + nC + 3 * j.val + 2) := fun r => by
          have hflat : ∀ m (j' : ℕ) (hj' : j' < m) (r' : Fin 3),
              ((List.range m).flatMap (vcSpokeBlock G₀ c₀ nV nC))[3 * j' + r'.val]'(by
                rw [vcSpokeList_length]; omega) =
              ((G₀.edges.getD (3 * j' + r'.val) (0, 0)).1,
               if 6 * j' + 2 * r'.val + 1 = 6 * j' + 1 then nV + nC + 3 * j'
               else if 6 * j' + 2 * r'.val + 1 = c₀.successor.getD (6 * j' + 1) 0 then
                 nV + nC + 3 * j' + 1
               else nV + nC + 3 * j' + 2) := by
            intro m; induction m with
            | zero => intro j' hj'; omega
            | succ m ihm =>
                intro j' hj' r'
                simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
                have hl := vcSpokeList_length G₀ c₀ nV nC m
                by_cases hjlt : j' < m
                · rw [List.getElem_append_left (by rw [hl]; omega)]; exact ihm j' hjlt r'
                · have hjeq : j' = m := by omega
                  subst hjeq
                  rw [List.getElem_append_right (by rw [hl]; omega)]
                  have hsub : 3 * j' + r'.val - ((List.range j').flatMap
                      (vcSpokeBlock G₀ c₀ nV nC)).length = r'.val := by rw [hl]; omega
                  simp only [hsub, vcSpokeBlock_eq_cons]
                  rcases (by fin_cases r' <;> simp : r' = 0 ∨ r' = 1 ∨ r' = 2) with rfl | rfl | rfl
                  · simp
                  · simp [show 6 * j' + 2 * 1 + 1 = 6 * j' + 3 by omega]
                  · simp [show 6 * j' + 2 * 2 + 1 = 6 * j' + 5 by omega]
          have hGTri_e : GTri.edges = (List.range nC).flatMap (vcSpokeBlock G₀ c₀ nV nC) ++
              (List.range nC).flatMap (fun j => [(nV + nC + 3 * j, nV + nC + 3 * j + 1),
                (nV + nC + 3 * j + 1, nV + nC + 3 * j + 2),
                (nV + nC + 3 * j + 2, nV + nC + 3 * j)]) := by
            rw [show GTri.edges = _ from vcTriGraphPrefix_edges G₀ c₀ nV nC nC,
              hdrop0, List.append_nil]
          dsimp only
          rw [List.getD_eq_getElem _ _ (by rw [hGTri_elen]; omega)]
          simp only [hGTri_e]
          rw [List.getElem_append_left (by rw [vcSpokeList_length]; omega)]
          exact hflat nC j.val j.isLt r
        have htag : ∀ r : Fin 3,
            (List.replicate (3 * nC) 1 ++ List.replicate (3 * nC) 0).getD
              (3 * j.val + r.val) 0 = 1 := fun r => by
          rw [List.getD_eq_getElem _ _ (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_replicate]
        have hu_eq : ∀ r : Fin 3,
            assignAt GTri (splitV (σV, σT)) (G₀.edges.getD (3 * j.val + r.val) (0, 0)).1 =
              assignV (ψ[j.val][r.val]'(by
                rw [h3 _ (List.getElem_mem j.isLt)]; exact r.isLt)).1 := by
          intro r
          rw [hEget j.val j.isLt r.val r.isLt]
          have hr' : r.val < ψ[j.val].length := by rw [h3 _ (List.getElem_mem j.isLt)]; exact r.isLt
          have hmem : (ψ[j.val][r.val]'hr').1 ∈ ψ.distinctVars := by
            rw [CNF.mem_distinctVars]
            have ho : (⟨j.val, r.val, ψ[j.val][r.val]'hr'⟩ : Occurrence ℕ) ∈ occurrences ψ :=
              mem_occurrences.mpr ⟨j.isLt, hr', rfl⟩
            exact variable_mem_of_mem_occurrences ho
          have hlt : ψ.distinctVars.idxOf (ψ[j.val][r.val]'hr').1 < nV :=
            List.idxOf_lt_length_of_mem hmem
          dsimp only [assignV]
          rw [hAtV σV σT _ hlt, dite_eq_left hlt]
        have hsp0 := hgetSpoke 0; have hsp1 := hgetSpoke 1; have hsp2 := hgetSpoke 2
        have htg0 := htag 0; have htg1 := htag 1; have htg2 := htag 2
        have hu0 := hu_eq 0; have hu1 := hu_eq 1; have hu2 := hu_eq 2
        have ht0 := hAtT σV σT j 0; have ht1 := hAtT σV σT j 1; have ht2 := hAtT σV σT j 2
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero] at ht0 ht1 ht2 hsp0 hsp1
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero] at hsp2 htg0 htg1 htg2
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero] at hu0 hu1 hu2
        have hidx0 : (eSplit (Sum.inl (eJR (j, 0)))).val = 3 * j.val := by
          simp [eSplit, eJR]
        have hidx1 : (eSplit (Sum.inl (eJR (j, 1)))).val = 3 * j.val + 1 := by
          simp [eSplit, eJR]
        have hidx2 : (eSplit (Sum.inl (eJR (j, 2)))).val = 3 * j.val + 2 := by
          simp [eSplit, eJR]
        dsimp only
        rw [← List.getD_eq_getElem GTri.edges (0, 0) (eSplit (Sum.inl (eJR (j, 0)))).isLt,
          ← List.getD_eq_getElem GTri.edges (0, 0) (eSplit (Sum.inl (eJR (j, 1)))).isLt,
          ← List.getD_eq_getElem GTri.edges (0, 0) (eSplit (Sum.inl (eJR (j, 2)))).isLt,
          hidx0, hidx1, hidx2, htg0, htg1, htg2, hbin1, hbin1, hbin1, hsp0, hsp1, hsp2]
        dsimp only
        rw [hu0, hu1, hu2]
        rcases hi1_bc with h1 | h1
        · simp only [h1, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
            show 6 * j.val + 2 * 1 + 1 ≠ 6 * j.val + 1 by omega,
            show 6 * j.val + 2 * 1 + 1 = 6 * j.val + 3 by omega,
            show 6 * j.val + 2 * 2 + 1 ≠ 6 * j.val + 1 by omega,
            show 6 * j.val + 2 * 2 + 1 ≠ 6 * j.val + 3 by omega, ht0, ht1, ht2]
        · simp only [h1, show 6 * j.val + 5 ≠ 6 * j.val + 3 by omega, ↓reduceIte,
            Fin.val_zero, Fin.val_one, Fin.val_two,
            show 6 * j.val + 2 * 1 + 1 ≠ 6 * j.val + 1 by omega,
            show 6 * j.val + 2 * 1 + 1 ≠ 6 * j.val + 5 by omega,
            show 6 * j.val + 2 * 2 + 1 ≠ 6 * j.val + 1 by omega,
            show 6 * j.val + 2 * 2 + 1 = 6 * j.val + 5 by omega, ht0, ht1, ht2]
          ring
      have hR : (∏ e : Fin (3 * nC),
          let idx := (eSplit (Sum.inr e)).val
          let f := binSigsVC ((List.replicate (3 * nC) 1 ++ List.replicate (3 * nC) 0).getD idx 0)
          edgeWeight (f 0) (f 1) (f 2)
            (assignAt GTri (splitV (σV, σT)) GTri.edges[idx].1)
            (assignAt GTri (splitV (σV, σT)) GTri.edges[idx].2)) =
          ∏ j : Fin nC,
            edgeWeight 0 1 1 (σT j 0) (σT j 1) *
            edgeWeight 0 1 1 (σT j 1) (σT j 2) *
            edgeWeight 0 1 1 (σT j 2) (σT j 0) := by
        rw [← Equiv.prod_comp eJR, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Fin.prod_univ_three]
        have hgetTri : ∀ r : Fin 3,
            GTri.edges.getD (3 * nC + (3 * j.val + r.val)) (0, 0) =
              match r.val with
              | 0 => (nV + nC + 3 * j.val, nV + nC + 3 * j.val + 1)
              | 1 => (nV + nC + 3 * j.val + 1, nV + nC + 3 * j.val + 2)
              | _ => (nV + nC + 3 * j.val + 2, nV + nC + 3 * j.val) := fun r => by
          have hGTri_e : GTri.edges = (List.range nC).flatMap (vcSpokeBlock G₀ c₀ nV nC) ++
              (List.range nC).flatMap (fun j => [(nV + nC + 3 * j, nV + nC + 3 * j + 1),
                (nV + nC + 3 * j + 1, nV + nC + 3 * j + 2),
                (nV + nC + 3 * j + 2, nV + nC + 3 * j)]) := by
            rw [show GTri.edges = _ from vcTriGraphPrefix_edges G₀ c₀ nV nC nC,
              hdrop0, List.append_nil]
          have hflat : ∀ m (j' : ℕ) (hj' : j' < m) (r' : Fin 3),
              ((List.range m).flatMap fun jj =>
                [(nV + nC + 3 * jj, nV + nC + 3 * jj + 1),
                 (nV + nC + 3 * jj + 1, nV + nC + 3 * jj + 2),
                 (nV + nC + 3 * jj + 2, nV + nC + 3 * jj)])[3 * j' + r'.val]'(by
                simp [List.length_flatMap, List.sum_replicate, smul_eq_mul, mul_comm]; omega) =
              match r'.val with
              | 0 => (nV + nC + 3 * j', nV + nC + 3 * j' + 1)
              | 1 => (nV + nC + 3 * j' + 1, nV + nC + 3 * j' + 2)
              | _ => (nV + nC + 3 * j' + 2, nV + nC + 3 * j') := by
            intro m; induction m with
            | zero => intro j' hj'; omega
            | succ m ihm =>
                intro j' hj' r'
                simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
                have hl' : ((List.range m).flatMap fun jj =>
                    [(nV + nC + 3 * jj, nV + nC + 3 * jj + 1),
                     (nV + nC + 3 * jj + 1, nV + nC + 3 * jj + 2),
                     (nV + nC + 3 * jj + 2, nV + nC + 3 * jj)]).length = 3 * m := by
                  simp [List.length_flatMap, List.sum_replicate, smul_eq_mul, mul_comm]
                by_cases hjlt : j' < m
                · rw [List.getElem_append_left (by omega)]; exact ihm j' hjlt r'
                · have hjeq : j' = m := by omega
                  subst hjeq; rw [List.getElem_append_right (by omega)]
                  fin_cases r' <;> simp [hl']
          rw [List.getD_eq_getElem _ _ (by rw [hGTri_elen]; omega)]
          simp only [hGTri_e]
          rw [List.getElem_append_right (by rw [vcSpokeList_length]; omega)]
          have hsub : 3 * nC + (3 * j.val + r.val) -
              ((List.range nC).flatMap (vcSpokeBlock G₀ c₀ nV nC)).length =
              3 * j.val + r.val := by
            rw [vcSpokeList_length]; omega
          simp only [hsub]; exact hflat nC j.val j.isLt r
        have htag : ∀ r : Fin 3,
            (List.replicate (3 * nC) 1 ++ List.replicate (3 * nC) 0).getD
              (3 * nC + (3 * j.val + r.val)) 0 = 0 := fun r => by
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simp)]
          simp
        have htr0 := hgetTri 0; have htr1 := hgetTri 1; have htr2 := hgetTri 2
        have htg0 := htag 0; have htg1 := htag 1; have htg2 := htag 2
        have ht0 := hAtT σV σT j 0; have ht1 := hAtT σV σT j 1; have ht2 := hAtT σV σT j 2
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero] at ht0 ht1 ht2 htr0 htr1
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero] at htr2 htg0 htg1 htg2
        have hidx0 : (eSplit (Sum.inr (eJR (j, 0)))).val = 3 * nC + 3 * j.val := by
          simp [eSplit, eJR, finSumFinEquiv_apply_right]; omega
        have hidx1 : (eSplit (Sum.inr (eJR (j, 1)))).val = 3 * nC + (3 * j.val + 1) := by
          simp [eSplit, eJR, finSumFinEquiv_apply_right]; omega
        have hidx2 : (eSplit (Sum.inr (eJR (j, 2)))).val = 3 * nC + (3 * j.val + 2) := by
          simp [eSplit, eJR, finSumFinEquiv_apply_right]; omega
        dsimp only
        rw [← List.getD_eq_getElem GTri.edges (0, 0) (eSplit (Sum.inr (eJR (j, 0)))).isLt,
          ← List.getD_eq_getElem GTri.edges (0, 0) (eSplit (Sum.inr (eJR (j, 1)))).isLt,
          ← List.getD_eq_getElem GTri.edges (0, 0) (eSplit (Sum.inr (eJR (j, 2)))).isLt,
          hidx0, hidx1, hidx2, htg0, htg1, htg2, hbin0, hbin0, hbin0, htr0, htr1, htr2]
        dsimp only
        rw [ht0, ht1, ht2]
      rw [hL, hR, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => by ring
    simp_rw [hprod_factor]
    rw [← Fintype.prod_sum (fun (j : Fin nC) (t : Fin 3 → Bool) =>
      let i1 := c₀.successor.getD (6 * j.val + 1) 0
      let u (r : Fin 3) :=
        assignV (ψ[j.val][r.val]'(by rw [h3 _ (List.getElem_mem j.isLt)]; exact r.isLt)).1
      let w := edgeWeight (-1 / 3) 1 0
      (if i1 = 6 * j.val + 3 then w (u 0) (t 0) * w (u 1) (t 1) * w (u 2) (t 2)
       else w (u 0) (t 0) * w (u 2) (t 1) * w (u 1) (t 2)) *
      edgeWeight 0 1 1 (t 0) (t 1) *
      edgeWeight 0 1 1 (t 1) (t 2) *
      edgeWeight 0 1 1 (t 2) (t 0))]
    have hcl : ∀ j : Fin nC,
        (∑ t : Fin 3 → Bool,
          let i1 := c₀.successor.getD (6 * j.val + 1) 0
          let u (r : Fin 3) :=
            assignV (ψ[j.val][r.val]'(by rw [h3 _ (List.getElem_mem j.isLt)]; exact r.isLt)).1
          let w := edgeWeight (-1 / 3) 1 0
          (if i1 = 6 * j.val + 3 then w (u 0) (t 0) * w (u 1) (t 1) * w (u 2) (t 2)
           else w (u 0) (t 0) * w (u 2) (t 1) * w (u 1) (t 2)) *
          edgeWeight 0 1 1 (t 0) (t 1) *
          edgeWeight 0 1 1 (t 1) (t 2) *
          edgeWeight 0 1 1 (t 2) (t 0)) =
        if ψ[j.val].evalOne assignV = true then (1 : ℂ) else 0 := by
      intro j
      set c := ψ[j.val]
      have hc3 : c.length = 3 := h3 c (List.getElem_mem j.isLt)
      have hc_eq : c = [c[0]'(by omega), c[1]'(by omega), c[2]'(by omega)] := by
        apply List.ext_getElem (by simp [hc3])
        intro idx hidx _
        have h3' : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
        rcases h3' with rfl | rfl | rfl <;> rfl
      have hpos_r : ∀ r : ℕ, (hr : r < 3) → (c[r]'(by omega)).2 = true := fun r hr =>
        hpos c (List.getElem_mem j.isLt) _ (List.getElem_mem _)
      have heval_c : c.evalOne assignV = true ↔
          [assignV (c[0]'(by omega)).1, assignV (c[1]'(by omega)).1,
           assignV (c[2]'(by omega)).1].countP id = 1 := by
        rw [Clause.evalOne_eq_true_iff]
        conv_lhs => rw [hc_eq]
        simp only [List.countP_cons, List.countP_nil, id_eq, Literal.eval,
          hpos_r 0 (by omega), hpos_r 1 (by omega), hpos_r 2 (by omega), beq_true]
      by_cases h1 : c₀.successor.getD (6 * j.val + 1) 0 = 6 * j.val + 3
      · simp only [h1, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two]
        rw [clauseTriangle_eval]
        exact if_congr heval_c.symm rfl rfl
      · simp only [h1, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two]
        rw [clauseTriangle_eval]
        have hperm : [assignV (c[0]'(by omega)).1, assignV (c[2]'(by omega)).1,
            assignV (c[1]'(by omega)).1].countP id =
            [assignV (c[0]'(by omega)).1, assignV (c[1]'(by omega)).1,
            assignV (c[2]'(by omega)).1].countP id := by
          simp only [List.countP_cons, List.countP_nil, id_eq]; omega
        change (if [assignV (c[0]'(by omega)).1, assignV (c[2]'(by omega)).1,
            assignV (c[1]'(by omega)).1].countP id = 1 then (1 : ℂ) else 0) =
          if c.evalOne assignV = true then 1 else 0
        rw [hperm]; exact if_congr heval_c.symm rfl rfl
    simp_rw [hcl]
    by_cases hev : ψ.evalOne assignV = true
    · rw [ite_eq_left hev]
      apply Finset.prod_eq_one; intro j _
      rw [ite_eq_left ((CNF.evalOne_eq_true_iff assignV ψ).mp hev _ (List.getElem_mem j.isLt))]
    · rw [ite_eq_right hev]
      have hne : ¬ ∀ c ∈ ψ, c.evalOne assignV = true :=
        mt (CNF.evalOne_eq_true_iff assignV ψ).mpr hev
      push Not at hne
      obtain ⟨c, hc, hcf⟩ := hne
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨j, hj⟩) (ite_eq_right hcf)
  simp_rw [hinner]
  rw [Finset.sum_boole]
  congr 1; symm
  refine CNF.oneModelCount_eq_card_filter
    (f := fun σ (v : Fin nV) => σ (ψ.distinctVars[v.val]))
    (P := fun σV : Fin nV → Bool =>
      ψ.evalOne (fun x => if h : ψ.distinctVars.idxOf x < nV then σV ⟨_, h⟩ else false) = true)
    ?_ ?_
  · intro σ τ _ _
    constructor
    · intro h v hv
      have hmem : v ∈ ψ.distinctVars := CNF.mem_distinctVars.mpr hv
      have hlt : ψ.distinctVars.idxOf v < nV := List.idxOf_lt_length_of_mem hmem
      have hv_eq := congrFun h ⟨ψ.distinctVars.idxOf v, hlt⟩
      simpa [List.getElem_idxOf hlt] using hv_eq
    · intro h; funext v; exact h _ (CNF.mem_distinctVars.mp (List.getElem_mem v.isLt))
  · intro σV
    let assignV : ℕ → Bool := fun x => if h : ψ.distinctVars.idxOf x < nV then σV ⟨_, h⟩ else false
    constructor
    · intro h
      refine ⟨assignV, h, funext fun v => ?_⟩
      dsimp only [assignV]
      have hidx : ψ.distinctVars.idxOf ψ.distinctVars[v.val] = v.val :=
        List.Nodup.idxOf_getElem (CNF.nodup_distinctVars ψ) v.val v.isLt
      simp [hidx, v.isLt]
    · rintro ⟨σ, hσ, rfl⟩
      rw [← hσ]
      refine CNF.evalOne_congr fun v hv => ?_
      have hmem : v ∈ ψ.distinctVars := CNF.mem_distinctVars.mpr hv
      have hlt : ψ.distinctVars.idxOf v < nV := List.idxOf_lt_length_of_mem hmem
      simp [hlt, List.getElem_idxOf hlt]

/-! ### Polynomial-Time Compilation and `#P`-Hardness of `hol3Plane 0 1` -/

/-- Total polynomial-time reduction compiling any CNF `φ : CNF ℕ` to a planar labeled 3-regular
grid whose edge labels are all `0`, whose unary pins have tags in `[3, 2, 1]`, and whose Holant
under `binSigs0` / `u3` equals `(SharpSAT φ : ℂ)`. -/
private def vcBasePair (p : CNF ℕ × OrthogonalDrawing) :
    LabeledReg3Grid × RotationCertificate :=
  let G₀ := SAT.incidenceGraph p.1
  let c₀ := OrthogonalDrawing.rotationCertificate G₀ p.2
  (vcBaseGrid p.1 c₀, vcBaseCert p.1 c₀)

private def vcGridPlane (φ : CNF ℕ) : LabeledReg3Grid × RotationCertificate :=
  let x := toDrawnPlanarPositiveOneInExactThreeSATThree (toSharpThreeSAT φ)
  applyGadget2Plane (vcBasePair (x.formula, x.drawing)) 1 2 2 3

private theorem computableInPolyTime_vcTriGraphPrefix :
    ComputableInPolyTime
      (fun p : (Graph × RotationCertificate) × (ℕ × ℕ) =>
        vcTriGraphPrefix p.1.1 p.1.2 p.2.1 p.2.2 p.2.2)
      (encPair encGraphRotationCertificate (encPair encUnary encUnary)) encGraph := by
  let encIn := encPair encGraphRotationCertificate (encPair encUnary encUnary)
  have hG : ComputableInPolyTime (fun p : (Graph × RotationCertificate) × (ℕ × ℕ) => p.1.1)
      encIn encGraph := by fun_prop
  have hC : ComputableInPolyTime (fun p : (Graph × RotationCertificate) × (ℕ × ℕ) => p.1.2)
      encIn encRotationCertificate := by fun_prop
  have hNVu : ComputableInPolyTime (fun p : (Graph × RotationCertificate) × (ℕ × ℕ) => p.2.1)
      encIn encUnary := by fun_prop
  have hNCu : ComputableInPolyTime (fun p : (Graph × RotationCertificate) × (ℕ × ℕ) => p.2.2)
      encIn encUnary := by fun_prop
  have hNV := ComputableInPolyTime.unary_to_binary.comp hNVu
  have hNC := ComputableInPolyTime.unary_to_binary.comp hNCu
  have hEs := encGraph_edges_polyTime hG
  have hSucc := computableInPolyTime_successor.comp hC
  have hRangeNV : ComputableInPolyTime
      (fun p : (Graph × RotationCertificate) × (ℕ × ℕ) => List.range p.2.1)
      encIn (encList encNat) := by
    convert (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.unary_range' hNVu) using 1
    funext _; simp
  have h3NCu := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod hNCu)
  have hTriVs : ComputableInPolyTime
      (fun p : (Graph × RotationCertificate) × (ℕ × ℕ) =>
        (List.range (3 * p.2.2)).map fun t => p.2.1 + p.2.2 + t)
      encIn (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' h3NCu) ?_
    let encT := encPair encIn encUnary
    have hP : ComputableInPolyTime (fun q : ((Graph × RotationCertificate) × (ℕ × ℕ)) × ℕ => q.1)
        encT encIn := ComputableInPolyTime.fst _ _
    have hT : ComputableInPolyTime (fun q : ((Graph × RotationCertificate) × (ℕ × ℕ)) × ℕ => q.2)
        encT encNat := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    have hp1 := ComputableInPolyTime.binary_add.comp ((hNV.comp hP).prod (hNC.comp hP))
    exact ComputableInPolyTime.binary_add.comp (hp1.prod hT)
  have hDrop : ComputableInPolyTime
      (fun p : (Graph × RotationCertificate) × (ℕ × ℕ) => p.1.1.edges.drop (3 * p.2.2))
      encIn (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.listDropWithInput hEs h3NCu
  have hExpEs : ComputableInPolyTime
      (fun p : (Graph × RotationCertificate) × (ℕ × ℕ) =>
        (List.range p.2.2).flatMap fun j =>
          let i0 := 6 * j + 1
          let i1 := p.1.2.successor.getD i0 0
          let v0 := p.2.1 + p.2.2 + 3 * j
          let v1 := p.2.1 + p.2.2 + 3 * j + 1
          let v2 := p.2.1 + p.2.2 + 3 * j + 2
          [0, 1, 2].map fun r =>
            let e := p.1.1.edges.getD (3 * j + r) (0, 0)
            let d := 6 * j + 2 * r + 1
            (e.1, if d = i0 then v0 else if d = i1 then v1 else v2))
      encIn (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hNCu) ?_
    let encJ := encPair encIn encUnary
    have hP : ComputableInPolyTime (fun q : ((Graph × RotationCertificate) × (ℕ × ℕ)) × ℕ => q.1)
        encJ encIn := ComputableInPolyTime.fst _ _
    have hJ : ComputableInPolyTime (fun q : ((Graph × RotationCertificate) × (ℕ × ℕ)) × ℕ => q.2)
        encJ encNat := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    have h6J := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 6).prod hJ)
    have h3J := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 3).prod hJ)
    have hi0 := ComputableInPolyTime.binary_add.comp (h6J.prod (ComputableInPolyTime.const 1))
    have hi1 := listGetD_binary_encList (0 : ℕ) (hSucc.comp hP) hi0
    have hv0 := ComputableInPolyTime.binary_add.comp
      ((ComputableInPolyTime.binary_add.comp ((hNV.comp hP).prod (hNC.comp hP))).prod h3J)
    have hv1 := ComputableInPolyTime.binary_add.comp (hv0.prod (ComputableInPolyTime.const 1))
    have hv2 := ComputableInPolyTime.binary_add.comp (hv0.prod (ComputableInPolyTime.const 2))
    refine ComputableInPolyTime.mapConst [0, 1, 2] fun r _ => ?_
    have heIdx := ComputableInPolyTime.binary_add.comp (h3J.prod (ComputableInPolyTime.const r))
    have he := listGetD_binary_encList ((0 : ℕ), (0 : ℕ)) (hEs.comp hP) heIdx
    have hd := ComputableInPolyTime.binary_add.comp
      ((ComputableInPolyTime.binary_add.comp (h6J.prod (ComputableInPolyTime.const (2 * r)))).prod
        (ComputableInPolyTime.const 1))
    have hc0 := ComputableInPolyTime.decide_eq' hd hi0
    have hc1 := ComputableInPolyTime.decide_eq' hd hi1
    convert ((ComputableInPolyTime.fst encNat encNat).comp he).prod
      (ComputableInPolyTime.ite' hc0 hv0 (ComputableInPolyTime.ite' hc1 hv1 hv2)) using 1
    funext q; simp
  have hTriEs : ComputableInPolyTime
      (fun p : (Graph × RotationCertificate) × (ℕ × ℕ) =>
        (List.range p.2.2).flatMap fun j =>
          let v0 := p.2.1 + p.2.2 + 3 * j
          let v1 := p.2.1 + p.2.2 + 3 * j + 1
          let v2 := p.2.1 + p.2.2 + 3 * j + 2
          [(v0, v1), (v1, v2), (v2, v0)])
      encIn (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hNCu) ?_
    let encJ := encPair encIn encUnary
    have hP : ComputableInPolyTime (fun q : ((Graph × RotationCertificate) × (ℕ × ℕ)) × ℕ => q.1)
        encJ encIn := ComputableInPolyTime.fst _ _
    have hJ : ComputableInPolyTime (fun q : ((Graph × RotationCertificate) × (ℕ × ℕ)) × ℕ => q.2)
        encJ encNat := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    have h3J := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 3).prod hJ)
    have hv0 := ComputableInPolyTime.binary_add.comp
      ((ComputableInPolyTime.binary_add.comp ((hNV.comp hP).prod (hNC.comp hP))).prod h3J)
    have hv1 := ComputableInPolyTime.binary_add.comp (hv0.prod (ComputableInPolyTime.const 1))
    have hv2 := ComputableInPolyTime.binary_add.comp (hv0.prod (ComputableInPolyTime.const 2))
    exact ComputableInPolyTime.cons' (hv0.prod hv1)
      (ComputableInPolyTime.cons' (hv1.prod hv2)
        (ComputableInPolyTime.cons' (hv2.prod hv0) (ComputableInPolyTime.const [])))
  have hVs := ComputableInPolyTime.listAppend' hRangeNV hTriVs
  have hAllEs := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' hExpEs hDrop) hTriEs
  convert encGraph_mk_polyTime hVs hAllEs using 1
  funext p
  cases h : vcTriGraphPrefix p.1.1 p.1.2 p.2.1 p.2.2 p.2.2
  have hv := vcTriGraphPrefix_vertices p.1.1 p.1.2 p.2.1 p.2.2 p.2.2
  have he := vcTriGraphPrefix_edges p.1.1 p.1.2 p.2.1 p.2.2 p.2.2
  rw [h] at hv he; dsimp only at hv he
  simp only [Nat.sub_self, List.range_zero, List.map_nil, List.append_nil] at hv
  rw [hv, he]; rfl

private theorem computableInPolyTime_vcTriCertPrefix :
    ComputableInPolyTime (fun p : RotationCertificate × ℕ => vcTriCertPrefix p.1 p.2 p.2)
      (encPair encRotationCertificate encUnary) encRotationCertificate := by
  let encIn := encPair encRotationCertificate encUnary
  have hC : ComputableInPolyTime (fun p : RotationCertificate × ℕ => p.1)
      encIn encRotationCertificate := ComputableInPolyTime.fst _ _
  have hNCu : ComputableInPolyTime (fun p : RotationCertificate × ℕ => p.2)
      encIn encUnary := ComputableInPolyTime.snd _ _
  have hNC := ComputableInPolyTime.unary_to_binary.comp hNCu
  have hSucc := computableInPolyTime_successor.comp hC
  have h6NCu := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 6).prod hNCu)
  have h6NC := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 6).prod hNC)
  have hDrop := ComputableInPolyTime.listDropWithInput hSucc h6NCu
  have hExp : ComputableInPolyTime
      (fun p : RotationCertificate × ℕ =>
        (List.range p.2).flatMap fun j =>
          let i0 := 6 * j + 1
          let i1 := p.1.successor.getD i0 0
          let m2 := 6 * p.2 + 6 * j
          [0, 1, 2].flatMap fun r =>
            let d0 := 6 * j + 2 * r
            let d1 := d0 + 1
            [p.1.successor.getD d0 0,
             if d1 = i0 then m2 else if d1 = i1 then m2 + 2 else m2 + 4])
      encIn (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hNCu) ?_
    let encJ := encPair encIn encUnary
    have hP : ComputableInPolyTime (fun q : (RotationCertificate × ℕ) × ℕ => q.1)
        encJ encIn := ComputableInPolyTime.fst _ _
    have hJ : ComputableInPolyTime (fun q : (RotationCertificate × ℕ) × ℕ => q.2)
        encJ encNat := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    have h6J := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 6).prod hJ)
    have hi0 := ComputableInPolyTime.binary_add.comp (h6J.prod (ComputableInPolyTime.const 1))
    have hi1 := listGetD_binary_encList (0 : ℕ) (hSucc.comp hP) hi0
    have hm2 := ComputableInPolyTime.binary_add.comp ((h6NC.comp hP).prod h6J)
    have hm2p2 := ComputableInPolyTime.binary_add.comp (hm2.prod (ComputableInPolyTime.const 2))
    have hm2p4 := ComputableInPolyTime.binary_add.comp (hm2.prod (ComputableInPolyTime.const 4))
    refine ComputableInPolyTime.flatMapConst [0, 1, 2] fun r _ => ?_
    have hd0 := ComputableInPolyTime.binary_add.comp (h6J.prod (ComputableInPolyTime.const (2 * r)))
    have hd1 := ComputableInPolyTime.binary_add.comp (hd0.prod (ComputableInPolyTime.const 1))
    have hs0 := listGetD_binary_encList (0 : ℕ) (hSucc.comp hP) hd0
    have hs1 := ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hd1 hi0) hm2
      (ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hd1 hi1) hm2p2 hm2p4)
    convert ComputableInPolyTime.cons' hs0
      (ComputableInPolyTime.cons' hs1 (ComputableInPolyTime.const [])) using 1
    funext q; simp
  have hTri : ComputableInPolyTime
      (fun p : RotationCertificate × ℕ =>
        (List.range p.2).flatMap fun j =>
          let i0 := 6 * j + 1
          let i1 := p.1.successor.getD i0 0
          let i2 := p.1.successor.getD i1 0
          let m2 := 6 * p.2 + 6 * j
          [m2 + 5, i1, m2 + 1, i2, m2 + 3, i0])
      encIn (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hNCu) ?_
    let encJ := encPair encIn encUnary
    have hP : ComputableInPolyTime (fun q : (RotationCertificate × ℕ) × ℕ => q.1)
        encJ encIn := ComputableInPolyTime.fst _ _
    have hJ : ComputableInPolyTime (fun q : (RotationCertificate × ℕ) × ℕ => q.2)
        encJ encNat := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    have h6J := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 6).prod hJ)
    have hi0 := ComputableInPolyTime.binary_add.comp (h6J.prod (ComputableInPolyTime.const 1))
    have hi1 := listGetD_binary_encList (0 : ℕ) (hSucc.comp hP) hi0
    have hi2 := listGetD_binary_encList (0 : ℕ) (hSucc.comp hP) hi1
    have hm2 := ComputableInPolyTime.binary_add.comp ((h6NC.comp hP).prod h6J)
    have hp1 := ComputableInPolyTime.binary_add.comp (hm2.prod (ComputableInPolyTime.const 1))
    have hp3 := ComputableInPolyTime.binary_add.comp (hm2.prod (ComputableInPolyTime.const 3))
    have hp5 := ComputableInPolyTime.binary_add.comp (hm2.prod (ComputableInPolyTime.const 5))
    exact ComputableInPolyTime.cons' hp5
      (ComputableInPolyTime.cons' hi1
        (ComputableInPolyTime.cons' hp1
          (ComputableInPolyTime.cons' hi2
            (ComputableInPolyTime.cons' hp3
              (ComputableInPolyTime.cons' hi0 (ComputableInPolyTime.const []))))))
  exact encRotationCertificate_mk_polyTime
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hExp hDrop) hTri)

private theorem computableInPolyTime_vcPinsPrefix :
    ComputableInPolyTime (fun p : Graph × ℕ => vcPinsPrefix p.1 p.2)
      (encPair encGraph encUnary) (encList (encPair encNat encNat)) := by
  have hEq : ∀ (G : Graph) (k : ℕ), vcPinsPrefix G k =
      (List.range k).flatMap fun u => List.replicate (3 - vertDeg G u) (u, 1) := fun G k => by
    induction k with
    | zero => simp
    | succ k ih => rw [vcPinsPrefix_succ, ih, List.range_succ, List.flatMap_append,
        List.flatMap_singleton]
  have hFun : (fun p : Graph × ℕ => vcPinsPrefix p.1 p.2) =
      fun p => (List.range p.2).flatMap fun u => List.replicate (3 - vertDeg p.1 u) (u, 1) :=
    funext fun p => hEq p.1 p.2
  rw [hFun]
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.unary_range' (ComputableInPolyTime.snd encGraph encUnary)) ?_
  have hG : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.1)
      (encPair (encPair encGraph encUnary) encUnary) encGraph := by fun_prop
  have hUb : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.2)
      (encPair (encPair encGraph encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
  have hDeg := computableInPolyTime_vertDeg.comp (hG.prod hUb)
  have hNeed := ComputableInPolyTime.unary_sub' (ComputableInPolyTime.const 3) hDeg
  exact ComputableInPolyTime.replicate hNeed (hUb.prod (ComputableInPolyTime.const 1))

private theorem computableInPolyTime_vcPinCertPrefix :
    ComputableInPolyTime
      (fun p : (Graph × RotationCertificate) × (ℕ × ℕ) => vcPinCertPrefix p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair encGraphRotationCertificate (encPair encUnary encUnary)) encRotationCertificate := by
  let encIn := encPair encGraphRotationCertificate (encPair encUnary encUnary)
  have hG : ComputableInPolyTime (fun p : (Graph × RotationCertificate) × (ℕ × ℕ) => p.1.1)
      encIn encGraph := by fun_prop
  have hC : ComputableInPolyTime (fun p : (Graph × RotationCertificate) × (ℕ × ℕ) => p.1.2)
      encIn encRotationCertificate := by fun_prop
  have hNCu : ComputableInPolyTime (fun p : (Graph × RotationCertificate) × (ℕ × ℕ) => p.2.1)
      encIn encUnary := by fun_prop
  have hKu : ComputableInPolyTime (fun p : (Graph × RotationCertificate) × (ℕ × ℕ) => p.2.2)
      encIn encUnary := by fun_prop
  have hNC := ComputableInPolyTime.unary_to_binary.comp hNCu
  have hK := ComputableInPolyTime.unary_to_binary.comp hKu
  have hEs := encGraph_edges_polyTime hG
  have hSucc := computableInPolyTime_successor.comp hC
  have h3NCu := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod hNCu)
  have h6NCu := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 6).prod hNCu)
  have h6NC := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 6).prod hNC)
  have hBaseEdge : ComputableInPolyTime
      (fun q : Graph × ℕ => q.1.edges.findIdx fun e => decide (e.1 = q.2))
      (encPair encGraph encNat) encNat := by
    let encF := encPair (encPair encGraph encNat) (encPair encNat encNat)
    have hE1 : ComputableInPolyTime (fun r : (Graph × ℕ) × (ℕ × ℕ) => r.2.1) encF encNat := by
      fun_prop
    have hU : ComputableInPolyTime (fun r : (Graph × ℕ) × (ℕ × ℕ) => r.1.2) encF encNat := by
      fun_prop
    have hPred : ComputableInPolyTime
        (fun p : (Graph × ℕ) × (ℕ × ℕ) => decide (p.2.1 = p.1.2))
        (encPair (encPair encGraph encNat) (encPair encNat encNat)) encBool :=
      ComputableInPolyTime.decide_eq' hE1 hU
    have hfi := ComputableInPolyTime.findIdxWithInput
      (pred := fun (q : Graph × ℕ) (e : ℕ × ℕ) => decide (e.1 = q.2))
      (encGraph_edges_polyTime (ComputableInPolyTime.fst encGraph encNat)) hPred
    exact ComputableInPolyTime.unary_to_binary.comp hfi
  have hStart : ComputableInPolyTime
      (fun q : Graph × ℕ => (vcPinsPrefix q.1 q.2).length)
      (encPair encGraph encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length (encPair encNat encNat)).comp computableInPolyTime_vcPinsPrefix)
  have hPref : ComputableInPolyTime
      (fun p : (Graph × RotationCertificate) × (ℕ × ℕ) =>
        (List.range (3 * p.2.1)).flatMap fun eIdx =>
          let u := (p.1.1.edges.getD eIdx (0, 0)).1
          let d := 2 * eIdx
          let baseEdge := p.1.1.edges.findIdx fun e => decide (e.1 = u)
          let need := 3 - vertDeg p.1.1 u
          let start := (vcPinsPrefix p.1.1 u).length
          let newEven :=
            if u < p.2.2 ∧ eIdx = baseEdge ∧ 0 < need then
              2 * (6 * p.2.1 + start + (need - 1))
            else p.1.2.successor.getD d 0
          [newEven, p.1.2.successor.getD (d + 1) 0])
      encIn (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' h3NCu) ?_
    let encE := encPair encIn encUnary
    have hP : ComputableInPolyTime (fun q : ((Graph × RotationCertificate) × (ℕ × ℕ)) × ℕ => q.1)
        encE encIn := ComputableInPolyTime.fst _ _
    have hEIdx : ComputableInPolyTime (fun q : ((Graph × RotationCertificate) × (ℕ × ℕ)) × ℕ => q.2)
        encE encNat := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    have hEdge := listGetD_binary_encList ((0 : ℕ), (0 : ℕ)) (hEs.comp hP) hEIdx
    have hU := (ComputableInPolyTime.fst encNat encNat).comp hEdge
    have hD := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hEIdx)
    have hDp1 := ComputableInPolyTime.binary_add.comp (hD.prod (ComputableInPolyTime.const 1))
    have hBE := hBaseEdge.comp ((hG.comp hP).prod hU)
    have hDeg := computableInPolyTime_vertDeg.comp ((hG.comp hP).prod hU)
    have hNeedU := ComputableInPolyTime.unary_sub' (ComputableInPolyTime.const 3) hDeg
    have hNeed := ComputableInPolyTime.unary_to_binary.comp hNeedU
    have hUclamp := computableInPolyTime_min_unary (hKu.comp hP) hU
    have hStartClamped := hStart.comp ((hG.comp hP).prod hUclamp)
    have hC1 := ComputableInPolyTime.binary_lt' hU (hK.comp hP)
    have hC2 := ComputableInPolyTime.decide_eq' hEIdx hBE
    have hC3 := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) hNeed
    have hCond := ComputableInPolyTime.bool_and.comp
      (hC1.prod (ComputableInPolyTime.bool_and.comp (hC2.prod hC3)))
    have hThen := ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.const 2).prod
        (ComputableInPolyTime.binary_add.comp
          ((ComputableInPolyTime.binary_add.comp ((h6NC.comp hP).prod hStartClamped)).prod
            (ComputableInPolyTime.binary_sub.comp (hNeed.prod (ComputableInPolyTime.const 1))))))
    have hElse := listGetD_binary_encList (0 : ℕ) (hSucc.comp hP) hD
    have hOdd := listGetD_binary_encList (0 : ℕ) (hSucc.comp hP) hDp1
    have hEven : ComputableInPolyTime
        (fun q : ((Graph × RotationCertificate) × (ℕ × ℕ)) × ℕ =>
          let u := (q.1.1.1.edges.getD q.2 (0, 0)).1
          if u < q.1.2.2 ∧ q.2 = (q.1.1.1.edges.findIdx fun e => decide (e.1 = u)) ∧
              0 < 3 - vertDeg q.1.1.1 u then
            2 * (6 * q.1.2.1 + (vcPinsPrefix q.1.1.1 u).length + (3 - vertDeg q.1.1.1 u - 1))
          else q.1.1.2.successor.getD (2 * q.2) 0) encE encNat := by
      convert ComputableInPolyTime.ite' hCond hThen hElse using 1
      funext q
      dsimp only [Function.comp_apply]
      by_cases hc : (q.1.1.1.edges.getD q.2 (0, 0)).1 < q.1.2.2 ∧
          q.2 = (q.1.1.1.edges.findIdx fun e => decide (e.1 = (q.1.1.1.edges.getD q.2 (0, 0)).1)) ∧
          0 < 3 - vertDeg q.1.1.1 (q.1.1.1.edges.getD q.2 (0, 0)).1
      · have hbt : (decide ((q.1.1.1.edges.getD q.2 (0, 0)).1 < q.1.2.2) &&
            (decide (q.2 = (q.1.1.1.edges.findIdx fun e =>
              decide (e.1 = (q.1.1.1.edges.getD q.2 (0, 0)).1))) &&
             decide (0 < 3 - vertDeg q.1.1.1 (q.1.1.1.edges.getD q.2 (0, 0)).1))) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hc
        rw [ite_eq_left hc, ite_eq_left hbt, Nat.min_eq_left hc.1.le]
      · have hbf : (decide ((q.1.1.1.edges.getD q.2 (0, 0)).1 < q.1.2.2) &&
            (decide (q.2 = (q.1.1.1.edges.findIdx fun e =>
              decide (e.1 = (q.1.1.1.edges.getD q.2 (0, 0)).1))) &&
             decide (0 < 3 - vertDeg q.1.1.1 (q.1.1.1.edges.getD q.2 (0, 0)).1))) ≠ true := by
          intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hc h
        rw [ite_eq_right hc, ite_eq_right hbf]
    exact ComputableInPolyTime.cons' hEven
      (ComputableInPolyTime.cons' hOdd (ComputableInPolyTime.const []))
  have hDrop := ComputableInPolyTime.listDropWithInput hSucc h6NCu
  have hPinSucc : ComputableInPolyTime
      (fun p : (Graph × RotationCertificate) × (ℕ × ℕ) =>
        (List.range p.2.2).flatMap fun u =>
          let old := p.1.2.successor.getD (2 * (p.1.1.edges.findIdx fun e => decide (e.1 = u))) 0
          let p0 := 2 * (6 * p.2.1 + (vcPinsPrefix p.1.1 u).length)
          match 3 - vertDeg p.1.1 u with
          | 0 => [] | 1 => [old, p0 + 1] | _ => [old, p0 + 1, p0, p0 + 3])
      encIn (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hKu) ?_
    let encU := encPair encIn encUnary
    have hP : ComputableInPolyTime (fun q : ((Graph × RotationCertificate) × (ℕ × ℕ)) × ℕ => q.1)
        encU encIn := ComputableInPolyTime.fst _ _
    have hUu : ComputableInPolyTime (fun q : ((Graph × RotationCertificate) × (ℕ × ℕ)) × ℕ => q.2)
        encU encUnary := ComputableInPolyTime.snd _ _
    have hUb := ComputableInPolyTime.unary_to_binary.comp hUu
    have hBE := hBaseEdge.comp ((hG.comp hP).prod hUb)
    have h2BE := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hBE)
    have hOld := listGetD_binary_encList (0 : ℕ) (hSucc.comp hP) h2BE
    have hSt := hStart.comp ((hG.comp hP).prod hUu)
    have hP0 := ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.const 2).prod
        (ComputableInPolyTime.binary_add.comp ((h6NC.comp hP).prod hSt)))
    have hP01 := ComputableInPolyTime.binary_add.comp (hP0.prod (ComputableInPolyTime.const 1))
    have hP03 := ComputableInPolyTime.binary_add.comp (hP0.prod (ComputableInPolyTime.const 3))
    have hDeg := computableInPolyTime_vertDeg.comp ((hG.comp hP).prod hUb)
    have hNeedU := ComputableInPolyTime.unary_sub' (ComputableInPolyTime.const 3) hDeg
    have hNeed := ComputableInPolyTime.unary_to_binary.comp hNeedU
    have hc0 := ComputableInPolyTime.decide_eq' hNeed (ComputableInPolyTime.const 0)
    have hc1 := ComputableInPolyTime.decide_eq' hNeed (ComputableInPolyTime.const 1)
    have hL1 := ComputableInPolyTime.cons' hOld
      (ComputableInPolyTime.cons' hP01 (ComputableInPolyTime.const []))
    have hL2 := ComputableInPolyTime.cons' hOld
      (ComputableInPolyTime.cons' hP01
        (ComputableInPolyTime.cons' hP0
          (ComputableInPolyTime.cons' hP03 (ComputableInPolyTime.const []))))
    convert ComputableInPolyTime.ite' hc0 (ComputableInPolyTime.const [])
      (ComputableInPolyTime.ite' hc1 hL1 hL2) using 1
    funext q
    rcases h : 3 - vertDeg q.1.1.1 q.2 with _ | _ | n <;>
      simp only [Function.comp_apply, decide_eq_true_eq, h, ↓reduceIte, Nat.reduceEqDiff,
        Nat.add_eq_zero_iff, one_ne_zero, and_false]
  exact encRotationCertificate_mk_polyTime
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hPref hDrop) hPinSucc)

private theorem computableInPolyTime_vcBasePair :
    ComputableInPolyTime vcBasePair
      (encPair encCNF Graph.encOrthogonalDrawing) encPlaneLabeledReg3Grid := by
  have hΨ : ComputableInPolyTime (fun p : CNF ℕ × OrthogonalDrawing => p.1)
      (encPair encCNF Graph.encOrthogonalDrawing) encCNF := ComputableInPolyTime.fst _ _
  have hD : ComputableInPolyTime (fun p : CNF ℕ × OrthogonalDrawing => p.2)
      (encPair encCNF Graph.encOrthogonalDrawing) Graph.encOrthogonalDrawing :=
    ComputableInPolyTime.snd _ _
  have hG0 := (SAT.computableInPolyTime_incidenceGraph encNat).comp hΨ
  have hC0 := OrthogonalDrawing.computableInPolyTime_rotationCertificate.comp (hG0.prod hD)
  have hNVu := (ComputableInPolyTime.length encNat).comp
    (SAT.computableInPolyTime_distinctVars.comp hΨ)
  have hLenRaw := ComputableInPolyTime.length (encList (encPair encNat encBool))
    (encL := encList (encList (encPair encNat encBool)))
  have hLenCNF : ComputableInPolyTime (List.length (α := Clause ℕ)) encCNF encUnary := hLenRaw
  have hNCu := hLenCNF.comp hΨ
  have hGTri := computableInPolyTime_vcTriGraphPrefix.comp ((hG0.prod hC0).prod (hNVu.prod hNCu))
  have hCTri := computableInPolyTime_vcTriCertPrefix.comp (hC0.prod hNCu)
  have h3NCu := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod hNCu)
  have hLabels := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.replicate h3NCu
      (ComputableInPolyTime.const (encIn := encPair encCNF Graph.encOrthogonalDrawing)
        (encOut := encNat) (1 : ℕ)))
    (ComputableInPolyTime.replicate h3NCu
      (ComputableInPolyTime.const (encIn := encPair encCNF Graph.encOrthogonalDrawing)
        (encOut := encNat) (0 : ℕ)))
  have hPins := computableInPolyTime_vcPinsPrefix.comp (hG0.prod hNVu)
  have hBaseG := encLabeledReg3Grid_mk_polyTime hGTri hLabels hPins
  have hBaseC := computableInPolyTime_vcPinCertPrefix.comp ((hG0.prod hCTri).prod (hNCu.prod hNVu))
  exact hBaseG.prod hBaseC

private theorem computableInPolyTime_vcGridPlane :
    ComputableInPolyTime vcGridPlane encCNF encPlaneLabeledReg3Grid := by
  have hφ3 := computableInPolyTime_toSharpThreeSAT
  have hX := computableInPolyTime_toDrawnPlanarPositiveOneInExactThreeSATThree.comp hφ3
  have hΨ := encDrawnPlanarPositiveOneInExactThreeSATThree_formula_polyTime hX
  have hD := encDrawnPlanarPositiveOneInExactThreeSATThree_drawing_polyTime hX
  have hcomp := (computableInPolyTime_applyGadget2Plane 1 2 2 3).comp
    (computableInPolyTime_vcBasePair.comp (hΨ.prod hD))
  convert hcomp using 1; rfl

private theorem guardTags_vcBase_applyGadget2 (ψ : CNF ℕ) (c₀ : RotationCertificate) :
    guardTags [3, 2, 1] (applyGadget2 (vcBaseGrid ψ c₀) 1 2 2 3) = true := by
  have hsubE : ∀ {H : LabeledReg3Grid} {tgt o1 o2 pt x : ℕ},
      x ∈ (subdivideEdgeTag H tgt o1 o2 pt).edgeLabels →
      x = o1 ∨ x = o2 ∨ (x ∈ H.edgeLabels ∧ x ≠ tgt) := fun {H tgt o1 o2 pt x} hx => by
    simp only [subdivideEdgeTag_edgeLabels, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨t, ht, rfl⟩ | hrep
    · by_cases h : t = tgt
      · exact Or.inl (by simp [h])
      · exact Or.inr (Or.inr ⟨by simpa [h] using ht, by simp [h]⟩)
    · exact Or.inr (Or.inl (List.eq_of_mem_replicate hrep))
  have hsubP : ∀ {H : LabeledReg3Grid} {tgt o1 o2 pt : ℕ} {q : ℕ × ℕ},
      q ∈ (subdivideEdgeTag H tgt o1 o2 pt).unaryPins →
      q ∈ H.unaryPins ∨ q.2 = pt := fun {H tgt o1 o2 pt q} hq => by
    simp only [subdivideEdgeTag_unaryPins, List.mem_append, List.mem_map] at hq
    rcases hq with h | ⟨_, _, rfl⟩
    · exact Or.inl h
    · exact Or.inr rfl
  rw [guardTags_eq_true_iff]
  constructor
  · intro l hl
    rcases hsubE hl with rfl | rfl | ⟨hl1, hne2⟩
    · rfl
    · rfl
    · rcases hsubE hl1 with rfl | rfl | ⟨hl0, hne1⟩
      · exact absurd rfl hne2
      · exact absurd rfl hne2
      · rcases List.mem_append.mp hl0 with h | h
        · exact absurd (List.eq_of_mem_replicate h) hne1
        · exact List.eq_of_mem_replicate h
  · intro p hp
    rcases hsubP hp with hp1 | h3
    · rcases hsubP hp1 with hp0 | h2
      · simp only [vcBaseGrid, mem_vcPinsPrefix] at hp0
        obtain ⟨_, _, _, rfl⟩ := hp0; simp
      · simp [h2]
    · simp [h3]

private theorem hol3LabeledPlaneTags_vcBase_eq {ψ : CNF ℕ} {c₀ : RotationCertificate}
    (h3 : ∀ c ∈ ψ, c.length = 3) (hpos : ∀ c ∈ ψ, ∀ l ∈ c, l.2 = true)
    (hcnt : ∀ x, ψ.vars.count x ≤ 3)
    (hc₀ : verifyGenusZero (SAT.incidenceGraph ψ) c₀ = true) :
    let binSigs0 : ℕ → SymSig 2 := fun _ => edgeSig 0 1
    let u0 : ℕ → SymSig 1 := fun _ => ![0, 0]
    let u1 := Function.update u0 1 ![1, 1]
    let u2 := Function.update u1 2 ![3 / 7, -16 / 21]
    let u3 := Function.update u2 3 ![-7 / 4, 1]
    hol3LabeledPlaneTags [3, 2, 1] binSigs0 u3
        (applyGadget2Plane (vcBaseGrid ψ c₀, vcBaseCert ψ c₀) 1 2 2 3) =
      (ψ.oneModelCount : ℂ) := by
  intro binSigs0 u0 u1 u2 u3
  have hrot₀ : verifyRotation (SAT.incidenceGraph ψ) c₀ = true :=
    ((verifyGenusZero_eq_true_iff _ _).mp hc₀).1
  have hPlaneBase := isPlaneLabeledReg3Grid_vcBase h3 hcnt hc₀
  have hPlane2 := isPlaneLabeledReg3Grid_applyGadget2Plane 1 2 2 3 hPlaneBase
  have hGuard : guardTags [3, 2, 1]
      (applyGadget2Plane (vcBaseGrid ψ c₀, vcBaseCert ψ c₀) 1 2 2 3).1 = true :=
    guardTags_vcBase_applyGadget2 ψ c₀
  rw [hol3LabeledPlaneTags_of_true hGuard, hol3LabeledPlane_of_plane hPlane2]
  change hol3LabeledRaw binSigs0 u3 (applyGadget2 (vcBaseGrid ψ c₀) 1 2 2 3) = _
  have hFresh2 : ∀ l ∈ (vcBaseGrid ψ c₀).edgeLabels, l ≠ 2 := fun l hl => by
    rcases List.mem_append.mp hl with h | h
    · rw [List.eq_of_mem_replicate h]; decide
    · rw [List.eq_of_mem_replicate h]; decide
  rw [hol3LabeledRaw_applyGadget2 0 1 (-7 / 4) 1 (3 / 7) (-16 / 21) binSigs0 u3 2 3 rfl
    (by simp [u3, u2]) (by simp [u3]) 1 2 hPlaneBase.1 hFresh2, gadget2_vc_reduction]
  have hu_eq : hol3LabeledRaw (Function.update binSigs0 1 (symSigOfMat !![-1 / 3, 1; 1, 0])) u3
      (vcBaseGrid ψ c₀) =
      hol3LabeledRaw (Function.update binSigs0 1 (symSigOfMat !![-1 / 3, 1; 1, 0]))
        (fun _ => ![1, 1]) (vcBaseGrid ψ c₀) := by
    rw [hol3LabeledRaw_eq_sum, hol3LabeledRaw_eq_sum]
    refine Finset.sum_congr rfl fun σ _ => congrArg (_ * ·) (Finset.prod_congr rfl fun k _ => ?_)
    have htag1 : (vcBaseGrid ψ c₀).unaryPins[k.val].2 = 1 := by
      have hmem : (vcBaseGrid ψ c₀).unaryPins[k.val] ∈
          (List.range ψ.distinctVars.length).flatMap (fun u =>
            List.replicate (3 - vertDeg (SAT.incidenceGraph ψ) u) (u, 1)) :=
        List.getElem_mem k.isLt
      simp only [List.mem_flatMap, List.mem_range] at hmem
      obtain ⟨_, _, hrep⟩ := hmem
      exact congrArg Prod.snd (List.eq_of_mem_replicate hrep)
    simp [htag1, u3, u2, u1]
  rw [hu_eq, hol3LabeledRaw_vcBase_eq_oneModelCount h3 hpos hrot₀]

/-- **Planar `#VertexCover` (`Hol(0, 1)`) is `#P`-hard** on planar embedded 3-regular multigraphs
(`Kowalczyk.tex:204-206`, `Kowalczyk.tex:639`), proved unconditionally on standard Lean axioms. -/
theorem hol3Plane_zero_one_sharpPHard :
    BSSSharpPHard encGraphRotationCertificate (hol3Plane 0 1) := by
  let binSigs0 : ℕ → SymSig 2 := fun _ => edgeSig 0 1
  let u0 : ℕ → SymSig 1 := fun _ => ![0, 0]
  let u1 := Function.update u0 1 ![1, 1]
  let u2 := Function.update u1 2 ![3 / 7, -16 / 21]
  let u3 := Function.update u2 3 ![-7 / 4, 1]
  have h1 : BSSOracleReducible ℂ encCNF encPlaneLabeledReg3Grid
      (fun φ => (SharpSAT φ : ℂ)) (hol3LabeledPlaneTags [3, 2, 1] binSigs0 u3) := by
    refine (BSSOracleReducible.refl encPlaneLabeledReg3Grid
      (hol3LabeledPlaneTags [3, 2, 1] binSigs0 u3)).preprocess computableInPolyTime_vcGridPlane
      |>.congr_left fun φ => ?_
    let φ₃ := toSharpThreeSAT φ
    let x := toDrawnPlanarPositiveOneInExactThreeSATThree φ₃
    let ψ := x.formula
    let G₀ := SAT.incidenceGraph ψ
    let c₀ := OrthogonalDrawing.rotationCertificate G₀ x.drawing
    have hExact := exactClauses_toPlanarPositiveOneInExactThreeSATThree φ₃
    have h3 : ∀ c ∈ ψ, c.length = 3 := fun c hc => (hExact c hc).1
    have hpos : ∀ c ∈ ψ, ∀ l ∈ c, l.2 = true :=
      (OneSAT.positiveCheck_iff ψ).mp (positive_toPlanarPositiveOneInExactThreeSATThree φ₃)
    have hcnt := count_vars_toPlanarPositiveOneInExactThreeSATThree_le φ₃
    have hc₀ : verifyGenusZero G₀ c₀ = true :=
      OrthogonalDrawing.verifyGenusZero_rotationCertificate
        (isPlanarOrthogonalDrawing_toDrawnPlanarPositiveOneInExactThreeSATThree φ₃)
    dsimp only [Function.comp_apply, vcGridPlane, vcBasePair]
    rw [hol3LabeledPlaneTags_vcBase_eq h3 hpos hcnt hc₀]
    have hmc : ψ.oneModelCount = SharpSAT φ := by
      change (toPlanarPositiveOneInExactThreeSATThree φ₃).oneModelCount = SharpSAT φ
      rw [oneModelCount_toPlanarPositiveOneInExactThreeSATThree φ₃
        (fun c hc => length_le_three_of_mem_toSharpThreeSAT hc), modelCount_toSharpThreeSAT]
      rfl
    rw [hmc]
  obtain ⟨hdet, α, β, hα, hβ, hrat⟩ := M10_zero_one_spectral
  have h3 := theorem_mainUnary_planar_tags 0 1 (by norm_num) (by norm_num) isValidUnaryStep_stepU10
    binSigs0 u2 3 [2, 1] (-7 / 4) 1 rfl hdet hα hβ hrat
  have h2 := theorem_mainUnary_planar_tags 0 1 (by norm_num) (by norm_num) isValidUnaryStep_stepU10
    binSigs0 u1 2 [1] (3 / 7) (-16 / 21) rfl hdet hα hβ hrat
  have h1' := theorem_mainUnary_planar_tags 0 1 (by norm_num) (by norm_num) isValidUnaryStep_stepU10
    binSigs0 u0 1 [] 1 1 rfl hdet hα hβ hrat
  have h0 := hol3LabeledPlaneTags_nil_to_hol3Plane 0 1 binSigs0 u0 rfl
  exact (BSSSharpPHard.of_sharpPHard CookLevin.SharpSAT_sharpPHard).trans
    (h1.trans (h3.trans (h2.trans (h1'.trans h0))))

/-- **General `#VertexCover` (`Hol(0, 1)`) is `#P`-hard** on general 3-regular multigraphs,
immediate corollary of `hol3Plane_zero_one_sharpPHard` by dropping the rotation certificate. -/
theorem hol3_zero_one_sharpPHard :
    BSSSharpPHard encGraph (hol3 0 1) := by
  have hdrop : BSSOracleReducible ℂ encGraphRotationCertificate encGraph
      (hol3Plane 0 1) (hol3 0 1) := by
    refine BSSOracleReducible.of_scaled_const_prod_query [] isPlaneReg3Bool (fun _ => [])
      Prod.fst computableInPolyTime_isPlaneReg3Bool (ComputableInPolyTime.const [])
      (ComputableInPolyTime.fst encGraph encRotationCertificate) (fun _ _ _ h => nomatch h)
      fun p => ?_
    dsimp only [List.foldl_nil, one_mul]
    by_cases hp : IsPlaneReg3 p
    · have hb : isPlaneReg3Bool p = true := (isPlaneReg3Bool_eq_true_iff p).mpr hp
      rw [hol3Plane_of_isPlaneReg3 hp, hol3_of_isReg3Graph hp.1, ite_eq_left hb, one_mul]
    · have hb : isPlaneReg3Bool p = false :=
        Bool.eq_false_iff.mpr fun h => hp ((isPlaneReg3Bool_eq_true_iff p).mp h)
      rw [hol3Plane_of_not_isPlaneReg3 hp, ite_eq_right (by simp [hb])]
  exact hol3Plane_zero_one_sharpPHard.trans hdrop

end Papers.arxiv_1001_0464
