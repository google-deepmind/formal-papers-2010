module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kowalczyk, Jin-Yi Cai, "Holant
   Problems for Regular Graphs with Complex Edge Functions", arXiv:1001.0464v2,
   https://arxiv.org/abs/1001.0464v2. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_0464.BSSInterp
public import Papers.arxiv_1001_0464.BSSSelect
public import Papers.arxiv_1001_0464.GadgetsBinarySteps
public import Papers.arxiv_1001_0464.GadgetsSubstEval
public import Papers.arxiv_1001_0464.GadgetsUnary

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Unary and Binary Polynomial Interpolation Reductions

Wires the BSS homogeneous Lagrange interpolation machines (`BSSInterp`, `BSSSelect`) to the
planar unary and binary gadget substitution engines (`GadgetsSubstEval`, `GadgetsUnary`,
`GadgetsBinarySteps`), proving both general and planar versions of:

* `lemma_unaryConstruction` / `lemma_unaryConstruction_planar` (`Kowalczyk.tex:829-836`):
  interpolating any unary signature `[x, y]` from a nonsingular `2 × 2` unary recursive gadget
  with non-root-of-unity eigenvalue ratio and a non-eigenvector unary starter.
* `theorem_mainUnary` / `theorem_mainUnary_planar` (`Kowalczyk.tex:844-877`):
  eliminating the starter requirement via `{F s, F M₄ s, F M₆ s}` whenever `a b ≠ 1` and
  `a³ ≠ b³`.
* `lemma_mainLemma` / `lemma_mainLemma_planar` (`Kowalczyk.tex:535-620`):
  interpolating any unary signature `[x, y]` from a nonsingular `3 × 3` binary recursive gadget,
  starter, and three rank-2 finishers with trivial row-space intersection.
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
  Cslib.Complexity.Graph.RotationCertificate Turing.MultiTapeTM
open scoped Matrix BigOperators

/-! ### Polynomial-Time Validity Guards & Clamped Unary Conversion -/

/-- Canonical invalid labeled grid (`vertDeg 0 + pinDeg 0 = 0 ≠ 3`), used as a zero-valued dummy
query whenever an input grid is invalid. -/
@[expose] def invalidLabeledReg3Grid : LabeledReg3Grid :=
  { graph := ⟨[0], []⟩, edgeLabels := [], unaryPins := [] }

theorem not_isValidLabeledReg3Grid_invalid :
    ¬ IsValidLabeledReg3Grid invalidLabeledReg3Grid := by
  intro h
  have h0 := h.2.2.2.2 0 (by simp [invalidLabeledReg3Grid])
  simp [invalidLabeledReg3Grid] at h0

theorem not_isPlaneLabeledReg3Grid_invalid :
    ¬ IsPlaneLabeledReg3Grid (invalidLabeledReg3Grid, ⟨[]⟩) :=
  fun h => not_isValidLabeledReg3Grid_invalid h.1

/-- Executable Boolean decision procedure for `IsValidLabeledReg3Grid`. -/
@[expose] def isValidLabeledReg3GridBool (G : LabeledReg3Grid) : Bool :=
  (G.graph.vertices.all fun v => decide (G.graph.vertices.count v = 1)) &&
    decide (G.edgeLabels.length = G.graph.edges.length) &&
    (G.graph.edges.all fun e =>
      (G.graph.vertices.any fun u => decide (u = e.1)) &&
        (G.graph.vertices.any fun u => decide (u = e.2))) &&
    (G.unaryPins.all fun p => G.graph.vertices.any fun u => decide (u = p.1)) &&
    (G.graph.vertices.all fun v => decide (vertDeg G.graph v + pinDeg G v = 3))

theorem isValidLabeledReg3GridBool_eq_true_iff (G : LabeledReg3Grid) :
    isValidLabeledReg3GridBool G = true ↔ IsValidLabeledReg3Grid G := by
  simp only [isValidLabeledReg3GridBool, Bool.and_eq_true,
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq, exists_eq_right, and_assoc]
  constructor
  · rintro ⟨hnod, hlen, hend, hpin, hdeg⟩
    refine IsValidLabeledReg3Grid.intro (List.nodup_iff_count_le_one.mpr fun a => ?_)
      hlen hend hpin hdeg
    by_cases ha : a ∈ G.graph.vertices
    · exact le_of_eq (hnod a ha)
    · simp [List.count_eq_zero.mpr ha]
  · rintro ⟨hnod, hlen, hend, hpin, hdeg⟩
    refine ⟨fun v hv => ?_, hlen, hend, hpin, hdeg⟩
    have h1 := List.nodup_iff_count_le_one.mp hnod v
    have h2 := List.count_pos_iff.mpr hv
    omega

theorem computableInPolyTime_pinDeg :
    ComputableInPolyTime (fun p : LabeledReg3Grid × ℕ => pinDeg p.1 p.2)
      (encPair encLabeledReg3Grid encNat) encUnary := by
  have hEq : (fun p : LabeledReg3Grid × ℕ => pinDeg p.1 p.2) =
      fun p => p.1.unaryPins.countP fun q => decide (q.1 = p.2) :=
    funext fun p => pinDeg_eq_countP p.1 p.2
  rw [hEq]
  have hP : ComputableInPolyTime (fun p : LabeledReg3Grid × ℕ => p.1.unaryPins)
      (encPair encLabeledReg3Grid encNat) (encList (encPair encNat encNat)) := by fun_prop
  refine ComputableInPolyTime.countPWithInput hP ?_
  fun_prop

theorem computableInPolyTime_isValidLabeledReg3GridBool :
    ComputableInPolyTime isValidLabeledReg3GridBool encLabeledReg3Grid encBool := by
  unfold isValidLabeledReg3GridBool
  have hGr : ComputableInPolyTime (fun G : LabeledReg3Grid => G.graph)
      encLabeledReg3Grid encGraph := by fun_prop
  have hVs := encGraph_vertices_polyTime hGr
  have hEs := encGraph_edges_polyTime hGr
  have hEls : ComputableInPolyTime (fun G : LabeledReg3Grid => G.edgeLabels)
      encLabeledReg3Grid (encList encNat) := by fun_prop
  have hPins : ComputableInPolyTime (fun G : LabeledReg3Grid => G.unaryPins)
      encLabeledReg3Grid (encList (encPair encNat encNat)) := by fun_prop
  have hCount : ComputableInPolyTime (fun p : LabeledReg3Grid × ℕ => p.1.graph.vertices.count p.2)
      (encPair encLabeledReg3Grid encNat) encUnary :=
    ComputableInPolyTime.countWithInput (hVs.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
  have hNodup : ComputableInPolyTime
      (fun G : LabeledReg3Grid =>
        G.graph.vertices.all fun v => decide (G.graph.vertices.count v = 1))
      encLabeledReg3Grid encBool :=
    ComputableInPolyTime.allWithInput hVs
      (ComputableInPolyTime.decide_eq' hCount (ComputableInPolyTime.const 1))
  have hLen : ComputableInPolyTime
      (fun G : LabeledReg3Grid => decide (G.edgeLabels.length = G.graph.edges.length))
      encLabeledReg3Grid encBool :=
    ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.length encNat).comp hEls)
      ((ComputableInPolyTime.length (encPair encNat encNat)).comp hEs)
  have hEnd : ComputableInPolyTime
      (fun G : LabeledReg3Grid => G.graph.edges.all fun e =>
        (G.graph.vertices.any fun u => decide (u = e.1)) &&
          (G.graph.vertices.any fun u => decide (u = e.2)))
      encLabeledReg3Grid encBool := by
    refine ComputableInPolyTime.allWithInput hEs ?_
    have hV : ComputableInPolyTime (fun p : LabeledReg3Grid × (ℕ × ℕ) => p.1.graph.vertices)
        (encPair encLabeledReg3Grid (encPair encNat encNat)) (encList encNat) :=
      hVs.comp (ComputableInPolyTime.fst _ _)
    have ha : ComputableInPolyTime
        (fun p : LabeledReg3Grid × (ℕ × ℕ) => p.1.graph.vertices.any fun u => decide (u = p.2.1))
        (encPair encLabeledReg3Grid (encPair encNat encNat)) encBool :=
      ComputableInPolyTime.anyWithInput hV (by fun_prop)
    have hb : ComputableInPolyTime
        (fun p : LabeledReg3Grid × (ℕ × ℕ) => p.1.graph.vertices.any fun u => decide (u = p.2.2))
        (encPair encLabeledReg3Grid (encPair encNat encNat)) encBool :=
      ComputableInPolyTime.anyWithInput hV (by fun_prop)
    exact ComputableInPolyTime.bool_and.comp (ha.prod hb)
  have hPinMem : ComputableInPolyTime
      (fun G : LabeledReg3Grid =>
        G.unaryPins.all fun p => G.graph.vertices.any fun u => decide (u = p.1))
      encLabeledReg3Grid encBool := by
    refine ComputableInPolyTime.allWithInput hPins ?_
    have hV : ComputableInPolyTime (fun p : LabeledReg3Grid × (ℕ × ℕ) => p.1.graph.vertices)
        (encPair encLabeledReg3Grid (encPair encNat encNat)) (encList encNat) :=
      hVs.comp (ComputableInPolyTime.fst _ _)
    exact ComputableInPolyTime.anyWithInput hV (by fun_prop)
  have hDeg : ComputableInPolyTime
      (fun G : LabeledReg3Grid =>
        G.graph.vertices.all fun v => decide (vertDeg G.graph v + pinDeg G v = 3))
      encLabeledReg3Grid encBool := by
    refine ComputableInPolyTime.allWithInput hVs ?_
    have hv := computableInPolyTime_vertDeg.comp
      ((hGr.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.unary_add.comp (hv.prod computableInPolyTime_pinDeg))
      (ComputableInPolyTime.const 3)
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp (hNodup.prod hLen)).prod hEnd)).prod hPinMem)).prod
      hDeg)

theorem computableInPolyTime_pinGraph :
    ComputableInPolyTime pinGraph encLabeledReg3Grid encGraph := by
  have hEq : pinGraph = fun G =>
      { vertices := G.graph.vertices ++ (List.range G.unaryPins.length).map (pinVert G)
        edges := G.graph.edges ++
          (G.unaryPins.zipIdx.map fun pk => (pk.1.1, pinVert G pk.2)) } := by
    funext G; cases h : pinGraph G
    have hv := pinGraph_vertices G; have he := pinGraph_edges G
    rw [h] at hv he; dsimp only at hv he; rw [hv, he]
  rw [hEq]
  have hGr : ComputableInPolyTime (fun G : LabeledReg3Grid => G.graph)
      encLabeledReg3Grid encGraph := by fun_prop
  have hVs := encGraph_vertices_polyTime hGr
  have hEs := encGraph_edges_polyTime hGr
  have hPins : ComputableInPolyTime (fun G : LabeledReg3Grid => G.unaryPins)
      encLabeledReg3Grid (encList (encPair encNat encNat)) := by fun_prop
  have hMax1 : ComputableInPolyTime (fun G : LabeledReg3Grid => G.graph.vertices.foldl max 0 + 1)
      encLabeledReg3Grid encNat :=
    ComputableInPolyTime.binary_add.comp
      ((computableInPolyTime_listMax.comp hVs).prod (ComputableInPolyTime.const 1))
  have hPinLen : ComputableInPolyTime (fun G : LabeledReg3Grid => G.unaryPins.length)
      encLabeledReg3Grid encUnary :=
    (ComputableInPolyTime.length (encPair encNat encNat)).comp hPins
  have hNewVs : ComputableInPolyTime
      (fun G : LabeledReg3Grid => (List.range G.unaryPins.length).map (pinVert G))
      encLabeledReg3Grid (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hPinLen) ?_
    exact ComputableInPolyTime.binary_add.comp
      ((hMax1.comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)))
  have hNewEs : ComputableInPolyTime
      (fun G : LabeledReg3Grid => G.unaryPins.zipIdx.map fun pk => (pk.1.1, pinVert G pk.2))
      encLabeledReg3Grid (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput
      ((ComputableInPolyTime.zipIdx (encPair encNat encNat)).comp hPins) ?_
    have hV1 : ComputableInPolyTime
        (fun q : LabeledReg3Grid × ((ℕ × ℕ) × ℕ) => q.2.1.1)
        (encPair encLabeledReg3Grid (encPair (encPair encNat encNat) encUnary)) encNat := by
      fun_prop
    have hV2 : ComputableInPolyTime
        (fun q : LabeledReg3Grid × ((ℕ × ℕ) × ℕ) => pinVert q.1 q.2.2)
        (encPair encLabeledReg3Grid (encPair (encPair encNat encNat) encUnary)) encNat :=
      ComputableInPolyTime.binary_add.comp
        ((hMax1.comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.unary_to_binary.comp
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))
    exact hV1.prod hV2
  exact encGraph_mk_polyTime
    (ComputableInPolyTime.listAppend' hVs hNewVs)
    (ComputableInPolyTime.listAppend' hEs hNewEs)

/-- Executable Boolean decision procedure for `IsPlaneLabeledReg3Grid`. -/
@[expose] def isPlaneLabeledReg3GridBool (p : LabeledReg3Grid × RotationCertificate) : Bool :=
  isValidLabeledReg3GridBool p.1 && RotationCertificate.verifyGenusZero (pinGraph p.1) p.2

theorem isPlaneLabeledReg3GridBool_eq_true_iff (p : LabeledReg3Grid × RotationCertificate) :
    isPlaneLabeledReg3GridBool p = true ↔ IsPlaneLabeledReg3Grid p := by
  simp only [isPlaneLabeledReg3GridBool, Bool.and_eq_true, isValidLabeledReg3GridBool_eq_true_iff]
  exact ⟨fun ⟨h1, h2⟩ => IsPlaneLabeledReg3Grid.intro h1 h2, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

theorem computableInPolyTime_isPlaneLabeledReg3GridBool :
    ComputableInPolyTime isPlaneLabeledReg3GridBool encPlaneLabeledReg3Grid encBool := by
  unfold isPlaneLabeledReg3GridBool
  have h1 := computableInPolyTime_isValidLabeledReg3GridBool.comp
    (ComputableInPolyTime.fst encLabeledReg3Grid encRotationCertificate)
  have h2 := computableInPolyTime_verifyGenusZero_comp
    (computableInPolyTime_pinGraph.comp
      (ComputableInPolyTime.fst encLabeledReg3Grid encRotationCertificate))
    (ComputableInPolyTime.snd encLabeledReg3Grid encRotationCertificate)
  exact ComputableInPolyTime.bool_and.comp (h1.prod h2)

/-- Clamping a binary natural number `k a` to a unary bound `N a` produces `min (k a) (N a)` in
unary in polynomial time, via `(List.range (N a)).countP (fun j => decide (j < k a))`. -/
theorem computableInPolyTime_min_unary {α : Type} {encA : α ↪ List Bool}
    {N : α → ℕ} {k : α → ℕ}
    (hN : ComputableInPolyTime N encA encUnary)
    (hk : ComputableInPolyTime k encA encNat) :
    ComputableInPolyTime (fun a => min (k a) (N a)) encA encUnary := by
  have hcp : ComputableInPolyTime
      (fun a => (List.range (N a)).countP fun j => decide (j < k a)) encA encUnary := by
    refine ComputableInPolyTime.countPWithInput (ComputableInPolyTime.unary_range' hN) ?_
    exact ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encA encUnary))
      (hk.comp (ComputableInPolyTime.fst encA encUnary))
  convert hcp using 1
  funext a
  have hlen : ∀ m : ℕ,
      (List.range m).countP (fun j => decide (j < k a)) = min (k a) m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.countP_append, List.countP_singleton, ih]
        by_cases h : m < k a <;> simp [h] <;> omega
  exact (hlen (N a)).symm

/-- Counting unary pins of tag `targetTag` in unary is polynomial-time. -/
theorem computableInPolyTime_pinTagCount (targetTag : ℕ) :
    ComputableInPolyTime
      (fun G : LabeledReg3Grid => G.unaryPins.countP fun p => decide (p.2 = targetTag))
      encLabeledReg3Grid encUnary := by
  have hPins : ComputableInPolyTime (fun G : LabeledReg3Grid => G.unaryPins)
      encLabeledReg3Grid (encList (encPair encNat encNat)) := by fun_prop
  refine ComputableInPolyTime.countPWithInput hPins ?_
  exact ComputableInPolyTime.decide_eq' (by fun_prop) (ComputableInPolyTime.const targetTag)

/-! ### Pairwise Linear Independence of `2 × 2` Matrix Powers -/

/-- If a nonsingular `2 × 2` complex matrix `M` has eigenvalues `α, β` whose ratio is not a root
of unity, and `s ≠ 0` is not a column eigenvector of `M`, then the vectors `M ^ k *ᵥ s`
(`k = 0, 1, 2, …`) are pairwise linearly independent (`Kowalczyk.tex:829-836`). -/
theorem pairwiseLinIndep_pow_fin2 {M : Matrix (Fin 2) (Fin 2) ℂ} {s : Fin 2 → ℂ}
    (hdet : M.det ≠ 0) {α β : ℂ}
    (hα : M.charpoly.IsRoot α) (hβ : M.charpoly.IsRoot β)
    (hratio : ∀ k : ℕ, 1 ≤ k → (α / β) ^ k ≠ 1)
    (_hs0 : s ≠ 0) (hnotEig : ∀ c : ℂ, M *ᵥ s ≠ c • s) :
    ∀ k l : ℕ, k ≠ l →
      (M ^ k *ᵥ s) 0 * (M ^ l *ᵥ s) 1 - (M ^ k *ᵥ s) 1 * (M ^ l *ᵥ s) 0 ≠ 0 := by
  have hroot_ne0 : ∀ r : ℂ, M.charpoly.IsRoot r → r ≠ 0 := fun r hr h0 => by
    subst h0
    rw [Polynomial.IsRoot.def, charpoly_fin_two] at hr
    exact hdet (by simpa using hr)
  have hα0 : α ≠ 0 := hroot_ne0 α hα
  have hβ0 : β ≠ 0 := hroot_ne0 β hβ
  have hαβ : α ≠ β := fun h => hratio 1 le_rfl (by simp [h, div_self hβ0])
  have hexEig : ∀ r : ℂ, M.charpoly.IsRoot r → ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ M *ᵥ v = r • v := by
    intro r hr
    have hdetr : (r • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M).det = 0 := by
      rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hr
      have hsc : Matrix.scalar (Fin 2) r = r • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
      rwa [hsc] at hr
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetr
    refine ⟨v, hv0, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv
    exact (sub_eq_zero.mp hv).symm
  obtain ⟨v₁, hv₁0, hv₁⟩ := hexEig α hα
  obtain ⟨v₂, hv₂0, hv₂⟩ := hexEig β hβ
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![v₁ 0, v₂ 0; v₁ 1, v₂ 1]
  have hPdet : P.det ≠ 0 := by
    intro h0
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hlin : w 0 • v₁ + w 1 • v₂ = 0 := by
      have hw0 := congrFun hw 0
      have hw1 := congrFun hw 1
      simp only [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at hw0 hw1
      ext i
      fin_cases i
      · change w 0 * v₁ 0 + w 1 * v₂ 0 = 0; linear_combination hw0
      · change w 0 * v₁ 1 + w 1 * v₂ 1 = 0; linear_combination hw1
    have hMlin : M *ᵥ (w 0 • v₁ + w 1 • v₂) = 0 := by rw [hlin, Matrix.mulVec_zero]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hv₁, hv₂] at hMlin
    have h1 : (w 0 * (α - β)) • v₁ = 0 := by
      ext i
      have ha := congrFun hlin i
      have hb := congrFun hMlin i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at ha hb ⊢
      linear_combination hb - β * ha
    have hw00 : w 0 = 0 := by
      rcases smul_eq_zero.mp h1 with h | h
      · exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hαβ)
      · exact (hv₁0 h).elim
    rw [hw00, zero_smul, zero_add] at hlin
    have hw10 : w 1 = 0 := (smul_eq_zero.mp hlin).resolve_right hv₂0
    apply hw0; ext i; fin_cases i <;> assumption
  let c : Fin 2 → ℂ := P⁻¹ *ᵥ s
  have hPc : P *ᵥ c = s := by
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hPdet),
      Matrix.one_mulVec]
  have hs_decomp : s = c 0 • v₁ + c 1 • v₂ := by
    ext i; rw [← hPc]; fin_cases i <;>
      simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  have hc0 : c 0 ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_add] at hs_decomp
    exact hnotEig β (by rw [hs_decomp, Matrix.mulVec_smul, hv₂, smul_comm])
  have hc1 : c 1 ≠ 0 := by
    intro h1
    rw [h1, zero_smul, add_zero] at hs_decomp
    exact hnotEig α (by rw [hs_decomp, Matrix.mulVec_smul, hv₁, smul_comm])
  have hpow : ∀ n : ℕ, M ^ n *ᵥ s = (c 0 * α ^ n) • v₁ + (c 1 * β ^ n) • v₂ := fun n => by
    induction n with
    | zero => simpa using hs_decomp
    | succ n ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add, Matrix.mulVec_smul,
          Matrix.mulVec_smul, hv₁, hv₂, smul_smul, smul_smul]
        congr 2 <;> ring
  intro k l hkl
  have hdet_eq : (M ^ k *ᵥ s) 0 * (M ^ l *ᵥ s) 1 - (M ^ k *ᵥ s) 1 * (M ^ l *ᵥ s) 0 =
      P.det * c 0 * c 1 * (α ^ k * β ^ l - α ^ l * β ^ k) := by
    rw [hpow k, hpow l]
    simp only [P, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hdet_eq]
  have hdiff : α ^ k * β ^ l - α ^ l * β ^ k ≠ 0 := by
    intro h0
    have heq : α ^ k * β ^ l = α ^ l * β ^ k := sub_eq_zero.mp h0
    rcases lt_or_gt_of_ne hkl with hlt | hgt
    · have hpow1 : (α / β) ^ (l - k) = 1 := by
        rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hβ0)]
        have h1 : α ^ k * β ^ k * α ^ (l - k) = α ^ k * β ^ k * β ^ (l - k) := by
          calc α ^ k * β ^ k * α ^ (l - k) = α ^ (k + (l - k)) * β ^ k := by rw [pow_add]; ring
            _ = α ^ l * β ^ k := by rw [Nat.add_sub_cancel' hlt.le]
            _ = α ^ k * β ^ l := heq.symm
            _ = α ^ k * β ^ (k + (l - k)) := by rw [Nat.add_sub_cancel' hlt.le]
            _ = α ^ k * β ^ k * β ^ (l - k) := by rw [pow_add]; ring
        exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero k hα0) (pow_ne_zero k hβ0)) h1
      exact hratio (l - k) (by omega) hpow1
    · have hpow1 : (α / β) ^ (k - l) = 1 := by
        rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hβ0)]
        have h1 : α ^ l * β ^ l * α ^ (k - l) = α ^ l * β ^ l * β ^ (k - l) := by
          calc α ^ l * β ^ l * α ^ (k - l) = α ^ (l + (k - l)) * β ^ l := by rw [pow_add]; ring
            _ = α ^ k * β ^ l := by rw [Nat.add_sub_cancel' hgt.le]
            _ = α ^ l * β ^ k := heq
            _ = α ^ l * β ^ (l + (k - l)) := by rw [Nat.add_sub_cancel' hgt.le]
            _ = α ^ l * β ^ l * β ^ (k - l) := by rw [pow_add]; ring
        exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero l hα0) (pow_ne_zero l hβ0)) h1
      exact hratio (k - l) (by omega) hpow1
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hPdet hc0) hc1) hdiff

/-! ### Lemma `unaryConstruction` (General and Planar) -/

private theorem hol3LabeledRaw_substUnaryTag_iter (a b : ℂ) {S : RawUnaryStep} {U : RawUnaryGadget}
    (hS : IsValidUnaryStep S) (hU : IsValidUnaryGadget U)
    (binSigs : ℕ → SymSig 2) (unarySigs : ℕ → SymSig 1) (h0 : binSigs 0 = edgeSig a b)
    (targetTag : ℕ) {G : LabeledReg3Grid} (hG : IsValidLabeledReg3Grid G) (k : ℕ) :
    hol3LabeledRaw binSigs unarySigs (substUnaryTag G targetTag (iterUnaryStep S U k)) =
      hol3LabeledRaw binSigs
        (Function.update unarySigs targetTag
          ![((unaryStepMat a b S) ^ k *ᵥ unaryDanglingSig a b U) 0,
            ((unaryStepMat a b S) ^ k *ᵥ unaryDanglingSig a b U) 1]) G := by
  rw [hol3LabeledRaw_substUnaryTag a b binSigs unarySigs h0 targetTag hG
    (isValidUnaryGadget_iterUnaryStep hS hU k),
    unaryDanglingSig_iterUnaryStep a b hS hU k]
  congr 1; congr 1
  ext i; fin_cases i <;> rfl

/-- **Lemma `unaryConstruction`** (`Kowalczyk.tex:829-836`, general 3-regular grids):
Given a valid unary recursive step `S` with nonsingular matrix `M` whose eigenvalue ratio is not
a root of unity, and a valid unary starter `U` whose signature `s ≠ 0` is not a column eigenvector
of `M`, any unary signature `[x, y]` on `targetTag` reduces in BSS polynomial time to the grid
without `targetTag`'s weight updated (replacing `targetTag` pins by `iterUnaryStep S U k`). -/
theorem lemma_unaryConstruction (a b : ℂ) {S : RawUnaryStep} {U : RawUnaryGadget}
    (hS : IsValidUnaryStep S) (hU : IsValidUnaryGadget U)
    (binSigs : ℕ → SymSig 2) (unarySigs : ℕ → SymSig 1) (targetTag : ℕ) (x y : ℂ)
    (h0 : binSigs 0 = edgeSig a b)
    (hdet : (unaryStepMat a b S).det ≠ 0) {α β : ℂ}
    (hα : (unaryStepMat a b S).charpoly.IsRoot α)
    (hβ : (unaryStepMat a b S).charpoly.IsRoot β)
    (hratio : ∀ k : ℕ, 1 ≤ k → (α / β) ^ k ≠ 1)
    (hs0 : unaryDanglingSig a b U ≠ 0)
    (hnotEig : ∀ c : ℂ, unaryStepMat a b S *ᵥ unaryDanglingSig a b U ≠ c • unaryDanglingSig a b U) :
    BSSOracleReducible ℂ encLabeledReg3Grid encLabeledReg3Grid
      (hol3Labeled binSigs (Function.update unarySigs targetTag ![x, y]))
      (hol3Labeled binSigs unarySigs) := by
  let n : LabeledReg3Grid → ℕ := fun G => G.unaryPins.countP fun p => decide (p.2 = targetTag)
  let query : LabeledReg3Grid × ℕ → LabeledReg3Grid := fun p =>
    if isValidLabeledReg3GridBool p.1 then
      substUnaryTag p.1 targetTag (iterUnaryStep S U (min p.2 (n p.1)))
    else invalidLabeledReg3Grid
  have hn : ComputableInPolyTime n encLabeledReg3Grid encUnary :=
    computableInPolyTime_pinTagCount targetTag
  have hquery : ComputableInPolyTime query
      (encPair encLabeledReg3Grid encNat) encLabeledReg3Grid := by
    have hcond := computableInPolyTime_isValidLabeledReg3GridBool.comp
      (ComputableInPolyTime.fst encLabeledReg3Grid encNat)
    have hmin := computableInPolyTime_min_unary
      (hn.comp (ComputableInPolyTime.fst encLabeledReg3Grid encNat))
      (ComputableInPolyTime.snd encLabeledReg3Grid encNat)
    have hiter := (computableInPolyTime_iterUnaryStep hS hU).comp hmin
    have hsub := (computableInPolyTime_substUnaryTag targetTag).comp
      ((ComputableInPolyTime.fst encLabeledReg3Grid encNat).prod hiter)
    exact ComputableInPolyTime.ite' hcond hsub (ComputableInPolyTime.const invalidLabeledReg3Grid)
  refine BSSOracleReducible.of_homLagrange_2x2 (unaryStepMat a b S) (unaryDanglingSig a b U) x y
    n query hn hquery
    (fun G k l hkl => pairwiseLinIndep_pow_fin2 hdet hα hβ hratio hs0 hnotEig
      k.val l.val (Fin.val_ne_of_ne hkl))
    (fun G => ?_)
  by_cases hG : IsValidLabeledReg3Grid G
  · obtain ⟨z, hz⟩ := hol3LabeledRaw_poly_unaryTag binSigs unarySigs G targetTag
    refine ⟨z, ?_, fun k => ?_⟩
    · rw [hol3Labeled_of_valid hG]; exact hz x y
    · have hkLe : k.val ≤ n G := Nat.le_of_lt_succ k.isLt
      have hG' := isValidLabeledReg3Grid_substUnaryTag targetTag hG
        (isValidUnaryGadget_iterUnaryStep hS hU k.val)
      have hbool : isValidLabeledReg3GridBool G = true :=
        (isValidLabeledReg3GridBool_eq_true_iff G).mpr hG
      simp only [query, hbool, ↓reduceIte, Nat.min_eq_left hkLe]
      rw [hol3Labeled_of_valid hG',
        hol3LabeledRaw_substUnaryTag_iter a b hS hU binSigs unarySigs h0 targetTag hG k.val]
      exact hz _ _
  · refine ⟨fun _ => 0, ?_, fun k => ?_⟩
    · rw [hol3Labeled_of_not_valid hG]; simp
    · have hbool : isValidLabeledReg3GridBool G = false :=
        Bool.eq_false_iff.mpr fun h => hG ((isValidLabeledReg3GridBool_eq_true_iff G).mp h)
      simp only [query, hbool, Bool.false_eq_true, ↓reduceIte]
      rw [hol3Labeled_of_not_valid not_isValidLabeledReg3Grid_invalid]; simp

/-- **Planar Lemma `unaryConstruction`** (`Kowalczyk.tex:829-836`, planar embedded 3-regular
grids). -/
theorem lemma_unaryConstruction_planar (a b : ℂ) {S : RawUnaryStep} {U : RawUnaryGadget}
    (hS : IsValidUnaryStep S) (hU : IsValidUnaryGadget U)
    (binSigs : ℕ → SymSig 2) (unarySigs : ℕ → SymSig 1) (targetTag : ℕ) (x y : ℂ)
    (h0 : binSigs 0 = edgeSig a b)
    (hdet : (unaryStepMat a b S).det ≠ 0) {α β : ℂ}
    (hα : (unaryStepMat a b S).charpoly.IsRoot α)
    (hβ : (unaryStepMat a b S).charpoly.IsRoot β)
    (hratio : ∀ k : ℕ, 1 ≤ k → (α / β) ^ k ≠ 1)
    (hs0 : unaryDanglingSig a b U ≠ 0)
    (hnotEig : ∀ c : ℂ, unaryStepMat a b S *ᵥ unaryDanglingSig a b U ≠ c • unaryDanglingSig a b U) :
    BSSOracleReducible ℂ encPlaneLabeledReg3Grid encPlaneLabeledReg3Grid
      (hol3LabeledPlane binSigs (Function.update unarySigs targetTag ![x, y]))
      (hol3LabeledPlane binSigs unarySigs) := by
  let n : LabeledReg3Grid × RotationCertificate → ℕ :=
    fun p => p.1.unaryPins.countP fun q => decide (q.2 = targetTag)
  let query : (LabeledReg3Grid × RotationCertificate) × ℕ →
      LabeledReg3Grid × RotationCertificate := fun q =>
    if isPlaneLabeledReg3GridBool q.1 then
      substUnaryTagPlane q.1 targetTag (iterUnaryStep S U (min q.2 (n q.1)))
    else (invalidLabeledReg3Grid, ⟨[]⟩)
  have hn : ComputableInPolyTime n encPlaneLabeledReg3Grid encUnary :=
    (computableInPolyTime_pinTagCount targetTag).comp
      (ComputableInPolyTime.fst encLabeledReg3Grid encRotationCertificate)
  have hquery : ComputableInPolyTime query (encPair encPlaneLabeledReg3Grid encNat)
      encPlaneLabeledReg3Grid := by
    have hcond := computableInPolyTime_isPlaneLabeledReg3GridBool.comp
      (ComputableInPolyTime.fst encPlaneLabeledReg3Grid encNat)
    have hmin := computableInPolyTime_min_unary
      (hn.comp (ComputableInPolyTime.fst encPlaneLabeledReg3Grid encNat))
      (ComputableInPolyTime.snd encPlaneLabeledReg3Grid encNat)
    have hiter := (computableInPolyTime_iterUnaryStep hS hU).comp hmin
    have hsub := (computableInPolyTime_substUnaryTagPlane targetTag).comp
      ((ComputableInPolyTime.fst encPlaneLabeledReg3Grid encNat).prod hiter)
    exact ComputableInPolyTime.ite' hcond hsub
      (ComputableInPolyTime.const (invalidLabeledReg3Grid, (⟨[]⟩ : RotationCertificate)))
  refine BSSOracleReducible.of_homLagrange_2x2 (unaryStepMat a b S) (unaryDanglingSig a b U) x y
    n query hn hquery
    (fun _ k l hkl => pairwiseLinIndep_pow_fin2 hdet hα hβ hratio hs0 hnotEig
      k.val l.val (Fin.val_ne_of_ne hkl))
    (fun p => ?_)
  by_cases hp : IsPlaneLabeledReg3Grid p
  · obtain ⟨z, hz⟩ := hol3LabeledRaw_poly_unaryTag binSigs unarySigs p.1 targetTag
    refine ⟨z, ?_, fun k => ?_⟩
    · rw [hol3LabeledPlane_of_plane hp]; exact hz x y
    · have hkLe : k.val ≤ n p := Nat.le_of_lt_succ k.isLt
      have hp' := isPlaneLabeledReg3Grid_substUnaryTagPlane targetTag hp
        (isValidUnaryGadget_iterUnaryStep hS hU k.val)
      have hbool : isPlaneLabeledReg3GridBool p = true :=
        (isPlaneLabeledReg3GridBool_eq_true_iff p).mpr hp
      simp only [query, hbool, ↓reduceIte, Nat.min_eq_left hkLe]
      rw [hol3LabeledPlane_of_plane hp', substUnaryTagPlane_fst,
        hol3LabeledRaw_substUnaryTag_iter a b hS hU binSigs unarySigs h0 targetTag hp.1 k.val]
      exact hz _ _
  · refine ⟨fun _ => 0, ?_, fun k => ?_⟩
    · rw [hol3LabeledPlane_of_not_plane hp]; simp
    · have hbool : isPlaneLabeledReg3GridBool p = false :=
        Bool.eq_false_iff.mpr fun h => hp ((isPlaneLabeledReg3GridBool_eq_true_iff p).mp h)
      simp only [query, hbool, Bool.false_eq_true, ↓reduceIte]
      rw [hol3LabeledPlane_of_not_plane not_isPlaneLabeledReg3Grid_invalid]; simp

/-! ### Theorem `mainUnary` (General and Planar): Eliminating the Starter Requirement -/

private theorem exists_valid_unaryStarter_nonEig (a b : ℂ) (hab1 : a * b ≠ 1)
    (hcube : a ^ 3 ≠ b ^ 3)
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hdet : M.det ≠ 0) {α β : ℂ}
    (hα : M.charpoly.IsRoot α) (hβ : M.charpoly.IsRoot β)
    (hratio : ∀ k : ℕ, 1 ≤ k → (α / β) ^ k ≠ 1) :
    ∃ U : RawUnaryGadget, IsValidUnaryGadget U ∧ unaryDanglingSig a b U ≠ 0 ∧
      ∀ c : ℂ, M *ᵥ unaryDanglingSig a b U ≠ c • unaryDanglingSig a b U := by
  have hβ0 : β ≠ 0 := fun h => by
    subst h; rw [Polynomial.IsRoot.def, charpoly_fin_two] at hβ; exact hdet (by simpa using hβ)
  have hαβ : α ≠ β := fun h => hratio 1 le_rfl (by simp [h, div_self hβ0])
  obtain ⟨h21, h31, h23⟩ := unary_starters_pairwiseLinIndep hab1 hcube
  have h12 : PairwiseLinIndep (finisherMat a b *ᵥ starterVec a b)
      (finisherMat a b *ᵥ (M4 a b *ᵥ starterVec a b)) := by
    rw [pairwiseLinIndep_fin2_iff] at h21 ⊢
    intro h; exact h21 (by linear_combination -h)
  have h13 : PairwiseLinIndep (finisherMat a b *ᵥ starterVec a b)
      (finisherMat a b *ᵥ (M6 a b *ᵥ starterVec a b)) := by
    rw [pairwiseLinIndep_fin2_iff] at h31 ⊢
    intro h; exact h31 (by linear_combination -h)
  rcases exists_non_eigenvector_of_three_pairwiseLinIndep hα hβ hαβ h12 h13 h23 with
    ⟨hs, hne⟩ | ⟨hs, hne⟩ | ⟨hs, hne⟩
  · exact ⟨starterFs, isValidUnaryGadget_starterFs, by rwa [unaryDanglingSig_starterFs],
      by rwa [unaryDanglingSig_starterFs]⟩
  · exact ⟨starterFM4s, isValidUnaryGadget_starterFM4s, by rwa [unaryDanglingSig_starterFM4s],
      by rwa [unaryDanglingSig_starterFM4s]⟩
  · exact ⟨starterFM6s, isValidUnaryGadget_starterFM6s, by rwa [unaryDanglingSig_starterFM6s],
      by rwa [unaryDanglingSig_starterFM6s]⟩

/-- **Theorem `mainUnary`** (`Kowalczyk.tex:844-877`, general 3-regular grids):
If `a b ≠ 1`, `a³ ≠ b³`, and `S` is a valid unary recursive step with nonsingular matrix `M` whose
eigenvalue ratio is not a root of unity, then one of the three universal planar starters
`starterFs`, `starterFM4s`, `starterFM6s` interpolates any unary signature `[x, y]`. -/
theorem theorem_mainUnary (a b : ℂ) (hab1 : a * b ≠ 1) (hcube : a ^ 3 ≠ b ^ 3)
    {S : RawUnaryStep} (hS : IsValidUnaryStep S)
    (binSigs : ℕ → SymSig 2) (unarySigs : ℕ → SymSig 1) (targetTag : ℕ) (x y : ℂ)
    (h0 : binSigs 0 = edgeSig a b)
    (hdet : (unaryStepMat a b S).det ≠ 0) {α β : ℂ}
    (hα : (unaryStepMat a b S).charpoly.IsRoot α)
    (hβ : (unaryStepMat a b S).charpoly.IsRoot β)
    (hratio : ∀ k : ℕ, 1 ≤ k → (α / β) ^ k ≠ 1) :
    BSSOracleReducible ℂ encLabeledReg3Grid encLabeledReg3Grid
      (hol3Labeled binSigs (Function.update unarySigs targetTag ![x, y]))
      (hol3Labeled binSigs unarySigs) := by
  obtain ⟨U, hU, hs0, hne⟩ := exists_valid_unaryStarter_nonEig a b hab1 hcube hdet hα hβ hratio
  exact lemma_unaryConstruction a b hS hU binSigs unarySigs targetTag x y h0 hdet hα hβ hratio
    hs0 hne

/-- **Planar Theorem `mainUnary`** (`Kowalczyk.tex:844-877`, planar embedded 3-regular grids). -/
theorem theorem_mainUnary_planar (a b : ℂ) (hab1 : a * b ≠ 1) (hcube : a ^ 3 ≠ b ^ 3)
    {S : RawUnaryStep} (hS : IsValidUnaryStep S)
    (binSigs : ℕ → SymSig 2) (unarySigs : ℕ → SymSig 1) (targetTag : ℕ) (x y : ℂ)
    (h0 : binSigs 0 = edgeSig a b)
    (hdet : (unaryStepMat a b S).det ≠ 0) {α β : ℂ}
    (hα : (unaryStepMat a b S).charpoly.IsRoot α)
    (hβ : (unaryStepMat a b S).charpoly.IsRoot β)
    (hratio : ∀ k : ℕ, 1 ≤ k → (α / β) ^ k ≠ 1) :
    BSSOracleReducible ℂ encPlaneLabeledReg3Grid encPlaneLabeledReg3Grid
      (hol3LabeledPlane binSigs (Function.update unarySigs targetTag ![x, y]))
      (hol3LabeledPlane binSigs unarySigs) := by
  obtain ⟨U, hU, hs0, hne⟩ := exists_valid_unaryStarter_nonEig a b hab1 hcube hdet hα hβ hratio
  exact lemma_unaryConstruction_planar a b hS hU binSigs unarySigs targetTag x y h0 hdet hα hβ
    hratio hs0 hne

/-! ### Lemma `mainLemma` (General and Planar): Binary Three-Finisher Interpolation -/

private def finOfNat3 (r : ℕ) : Fin 3 :=
  if r = 0 then 0 else if r = 1 then 1 else 2

private theorem finOfNat3_val (r : Fin 3) : finOfNat3 r.val = r := by
  fin_cases r <;> rfl

private theorem computableInPolyTime_binFinisherGadget_dispatch {S : RawBinaryStep}
    (hS : IsValidBinaryStep S) (useM5 : Bool) :
    ComputableInPolyTime (fun p : ℕ × ℕ => binFinisherGadget S useM5 (finOfNat3 p.1) p.2)
      (encPair encNat encUnary) encRawUnaryGadget := by
  have h0 := (computableInPolyTime_binFinisherGadget hS useM5 0).comp
    (ComputableInPolyTime.snd encNat encUnary)
  have h1 := (computableInPolyTime_binFinisherGadget hS useM5 1).comp
    (ComputableInPolyTime.snd encNat encUnary)
  have h2 := (computableInPolyTime_binFinisherGadget hS useM5 2).comp
    (ComputableInPolyTime.snd encNat encUnary)
  have hc0 := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.fst encNat encUnary) (ComputableInPolyTime.const 0)
  have hc1 := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.fst encNat encUnary) (ComputableInPolyTime.const 1)
  convert ComputableInPolyTime.ite' hc0 h0 (ComputableInPolyTime.ite' hc1 h1 h2) using 1
  funext ⟨r, k⟩
  by_cases hr0 : r = 0
  · simp [finOfNat3, hr0]
  · by_cases hr1 : r = 1 <;> simp [finOfNat3, hr0, hr1]

private theorem hol3LabeledRaw_substUnaryTag_binFinisher (a b : ℂ) {S : RawBinaryStep}
    (hS : IsValidBinaryStep S) (hSym : IsSymBinaryStep a b S) (useM5 : Bool)
    (binSigs : ℕ → SymSig 2) (unarySigs : ℕ → SymSig 1) (h0 : binSigs 0 = edgeSig a b)
    (targetTag : ℕ) {G : LabeledReg3Grid} (hG : IsValidLabeledReg3Grid G) (r : Fin 3) (k : ℕ) :
    let F : Matrix (Fin 2) (Fin 3) ℂ := match r.val with
      | 0 => finisherMat a b
      | 1 => finisherMat a b * M4 a b
      | _ => finisherMat a b * (if useM5 then M5 a b else M4 a b * M4 a b)
    hol3LabeledRaw binSigs unarySigs
      (substUnaryTag G targetTag (binFinisherGadget S useM5 r k)) =
      hol3LabeledRaw binSigs
        (Function.update unarySigs targetTag
          ![(F *ᵥ ((binaryStepMat a b S) ^ k *ᵥ starterVec a b)) 0,
            (F *ᵥ ((binaryStepMat a b S) ^ k *ᵥ starterVec a b)) 1]) G := by
  intro F
  rw [hol3LabeledRaw_substUnaryTag a b binSigs unarySigs h0 targetTag hG
    (isValidUnaryGadget_binFinisherGadget hS useM5 r k),
    unaryDanglingSig_binFinisherGadget a b hS hSym useM5 r k]
  congr 1; congr 1
  ext i; fin_cases i <;> rfl

/-- **Lemma `mainLemma`** (`Kowalczyk.tex:535-620`, general 3-regular grids):
Given a valid symmetric planar binary step `S` with nonsingular recurrence matrix `M`, the
starter `s = [a, 1, b]ᵀ` (nonzero and never an eigenvector of `M ^ k` for `k ≥ 1`), and the
three-finisher family `Fs` (`F, F M₄, F M₄²` when `useM5 = false`, or `F, F M₄, F M₅` when
`useM5 = true`) of rank 2 with trivial row-space intersection, any unary signature `[x, y]` on
`targetTag` reduces in complex BSS polynomial time to `hol3Labeled binSigs unarySigs`. -/
theorem lemma_mainLemma (a b : ℂ) {S : RawBinaryStep}
    (hS : IsValidBinaryStep S) (hSym : IsSymBinaryStep a b S) (useM5 : Bool)
    (binSigs : ℕ → SymSig 2) (unarySigs : ℕ → SymSig 1) (targetTag : ℕ) (x y : ℂ)
    (h0 : binSigs 0 = edgeSig a b)
    (hM : IsUnit (binaryStepMat a b S).det)
    (hs : starterVec a b ≠ 0)
    (hNoEig : ∀ k : ℕ, 1 ≤ k → ∀ c : ℂ,
      (binaryStepMat a b S) ^ k *ᵥ starterVec a b ≠ c • starterVec a b)
    (hRank : ∀ r : Fin 3,
      (match r.val with
        | 0 => finisherMat a b
        | 1 => finisherMat a b * M4 a b
        | _ => finisherMat a b * (if useM5 then M5 a b else M4 a b * M4 a b)).rank = 2)
    (hInter : ⨅ r : Fin 3,
      rowSpace (match r.val with
        | 0 => finisherMat a b
        | 1 => finisherMat a b * M4 a b
        | _ => finisherMat a b * (if useM5 then M5 a b else M4 a b * M4 a b)) = ⊥) :
    BSSOracleReducible ℂ encLabeledReg3Grid encLabeledReg3Grid
      (hol3Labeled binSigs (Function.update unarySigs targetTag ![x, y]))
      (hol3Labeled binSigs unarySigs) := by
  let Fs : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ := fun r =>
    match r.val with
    | 0 => finisherMat a b
    | 1 => finisherMat a b * M4 a b
    | _ => finisherMat a b * (if useM5 then M5 a b else M4 a b * M4 a b)
  let n : LabeledReg3Grid → ℕ := fun G => G.unaryPins.countP fun p => decide (p.2 = targetTag)
  let bound : LabeledReg3Grid → ℕ := fun G => (n G + 2) ^ 3 + 1
  let query : LabeledReg3Grid × (ℕ × ℕ) → LabeledReg3Grid := fun p =>
    if isValidLabeledReg3GridBool p.1 then
      substUnaryTag p.1 targetTag
        (binFinisherGadget S useM5 (finOfNat3 p.2.1) (min p.2.2 (bound p.1)))
    else invalidLabeledReg3Grid
  have hn : ComputableInPolyTime n encLabeledReg3Grid encUnary :=
    computableInPolyTime_pinTagCount targetTag
  have hbound : ComputableInPolyTime bound encLabeledReg3Grid encUnary := by
    have hp2 := ComputableInPolyTime.unary_add.comp (hn.prod (ComputableInPolyTime.const 2))
    have hsq := ComputableInPolyTime.unary_mul.comp (hp2.prod hp2)
    have hcu := ComputableInPolyTime.unary_mul.comp (hsq.prod hp2)
    have hadd := ComputableInPolyTime.unary_add.comp (hcu.prod (ComputableInPolyTime.const 1))
    convert hadd using 1
    funext G; dsimp only [bound, Function.comp_apply]; ring
  have hquery : ComputableInPolyTime query (encPair encLabeledReg3Grid (encPair encNat encNat))
      encLabeledReg3Grid := by
    let encIn := encPair encLabeledReg3Grid (encPair encNat encNat)
    have hG : ComputableInPolyTime (fun p : LabeledReg3Grid × (ℕ × ℕ) => p.1)
        encIn encLabeledReg3Grid := ComputableInPolyTime.fst _ _
    have hR : ComputableInPolyTime (fun p : LabeledReg3Grid × (ℕ × ℕ) => p.2.1) encIn encNat := by
      fun_prop
    have hK : ComputableInPolyTime (fun p : LabeledReg3Grid × (ℕ × ℕ) => p.2.2) encIn encNat := by
      fun_prop
    have hcond := computableInPolyTime_isValidLabeledReg3GridBool.comp hG
    have hmin := computableInPolyTime_min_unary (hbound.comp hG) hK
    have hgad := (computableInPolyTime_binFinisherGadget_dispatch hS useM5).comp (hR.prod hmin)
    have hsub := (computableInPolyTime_substUnaryTag targetTag).comp (hG.prod hgad)
    exact ComputableInPolyTime.ite' hcond hsub (ComputableInPolyTime.const invalidLabeledReg3Grid)
  refine BSSOracleReducible.of_homLagrange_3x3_select (binaryStepMat a b S) (starterVec a b) Fs
    x y n query hn hquery hM hs hNoEig hRank hInter fun G => ?_
  by_cases hG : IsValidLabeledReg3Grid G
  · obtain ⟨z, hz⟩ := hol3LabeledRaw_poly_unaryTag binSigs unarySigs G targetTag
    refine ⟨z, ?_, fun r k hk => ?_⟩
    · rw [hol3Labeled_of_valid hG]; exact hz x y
    · have hkLe : k ≤ bound G := Nat.le_of_lt hk
      have hU := isValidUnaryGadget_binFinisherGadget hS useM5 r k
      have hG' := isValidLabeledReg3Grid_substUnaryTag targetTag hG hU
      have hbool : isValidLabeledReg3GridBool G = true :=
        (isValidLabeledReg3GridBool_eq_true_iff G).mpr hG
      simp only [query, hbool, ↓reduceIte, finOfNat3_val, Nat.min_eq_left hkLe]
      rw [hol3Labeled_of_valid hG',
        hol3LabeledRaw_substUnaryTag_binFinisher a b hS hSym useM5 binSigs unarySigs h0
          targetTag hG r k]
      exact hz _ _
  · refine ⟨fun _ => 0, ?_, fun r k _ => ?_⟩
    · rw [hol3Labeled_of_not_valid hG]; simp
    · have hbool : isValidLabeledReg3GridBool G = false :=
        Bool.eq_false_iff.mpr fun h => hG ((isValidLabeledReg3GridBool_eq_true_iff G).mp h)
      simp only [query, hbool, Bool.false_eq_true, ↓reduceIte]
      rw [hol3Labeled_of_not_valid not_isValidLabeledReg3Grid_invalid]; simp

/-- **Planar Lemma `mainLemma`** (`Kowalczyk.tex:535-620`, planar embedded 3-regular grids). -/
theorem lemma_mainLemma_planar (a b : ℂ) {S : RawBinaryStep}
    (hS : IsValidBinaryStep S) (hSym : IsSymBinaryStep a b S) (useM5 : Bool)
    (binSigs : ℕ → SymSig 2) (unarySigs : ℕ → SymSig 1) (targetTag : ℕ) (x y : ℂ)
    (h0 : binSigs 0 = edgeSig a b)
    (hM : IsUnit (binaryStepMat a b S).det)
    (hs : starterVec a b ≠ 0)
    (hNoEig : ∀ k : ℕ, 1 ≤ k → ∀ c : ℂ,
      (binaryStepMat a b S) ^ k *ᵥ starterVec a b ≠ c • starterVec a b)
    (hRank : ∀ r : Fin 3,
      (match r.val with
        | 0 => finisherMat a b
        | 1 => finisherMat a b * M4 a b
        | _ => finisherMat a b * (if useM5 then M5 a b else M4 a b * M4 a b)).rank = 2)
    (hInter : ⨅ r : Fin 3,
      rowSpace (match r.val with
        | 0 => finisherMat a b
        | 1 => finisherMat a b * M4 a b
        | _ => finisherMat a b * (if useM5 then M5 a b else M4 a b * M4 a b)) = ⊥) :
    BSSOracleReducible ℂ encPlaneLabeledReg3Grid encPlaneLabeledReg3Grid
      (hol3LabeledPlane binSigs (Function.update unarySigs targetTag ![x, y]))
      (hol3LabeledPlane binSigs unarySigs) := by
  let Fs : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ := fun r =>
    match r.val with
    | 0 => finisherMat a b
    | 1 => finisherMat a b * M4 a b
    | _ => finisherMat a b * (if useM5 then M5 a b else M4 a b * M4 a b)
  let n : LabeledReg3Grid × RotationCertificate → ℕ :=
    fun p => p.1.unaryPins.countP fun q => decide (q.2 = targetTag)
  let bound : LabeledReg3Grid × RotationCertificate → ℕ := fun p => (n p + 2) ^ 3 + 1
  let query : (LabeledReg3Grid × RotationCertificate) × (ℕ × ℕ) →
      LabeledReg3Grid × RotationCertificate := fun q =>
    if isPlaneLabeledReg3GridBool q.1 then
      substUnaryTagPlane q.1 targetTag
        (binFinisherGadget S useM5 (finOfNat3 q.2.1) (min q.2.2 (bound q.1)))
    else (invalidLabeledReg3Grid, ⟨[]⟩)
  have hn : ComputableInPolyTime n encPlaneLabeledReg3Grid encUnary :=
    (computableInPolyTime_pinTagCount targetTag).comp
      (ComputableInPolyTime.fst encLabeledReg3Grid encRotationCertificate)
  have hbound : ComputableInPolyTime bound encPlaneLabeledReg3Grid encUnary := by
    have hp2 := ComputableInPolyTime.unary_add.comp (hn.prod (ComputableInPolyTime.const 2))
    have hsq := ComputableInPolyTime.unary_mul.comp (hp2.prod hp2)
    have hcu := ComputableInPolyTime.unary_mul.comp (hsq.prod hp2)
    have hadd := ComputableInPolyTime.unary_add.comp (hcu.prod (ComputableInPolyTime.const 1))
    convert hadd using 1
    funext p; dsimp only [bound, Function.comp_apply]; ring
  have hquery : ComputableInPolyTime query
      (encPair encPlaneLabeledReg3Grid (encPair encNat encNat)) encPlaneLabeledReg3Grid := by
    let encIn := encPair encPlaneLabeledReg3Grid (encPair encNat encNat)
    have hP : ComputableInPolyTime
        (fun q : (LabeledReg3Grid × RotationCertificate) × (ℕ × ℕ) => q.1)
        encIn encPlaneLabeledReg3Grid := ComputableInPolyTime.fst _ _
    have hR : ComputableInPolyTime
        (fun q : (LabeledReg3Grid × RotationCertificate) × (ℕ × ℕ) => q.2.1) encIn encNat := by
      fun_prop
    have hK : ComputableInPolyTime
        (fun q : (LabeledReg3Grid × RotationCertificate) × (ℕ × ℕ) => q.2.2) encIn encNat := by
      fun_prop
    have hcond := computableInPolyTime_isPlaneLabeledReg3GridBool.comp hP
    have hmin := computableInPolyTime_min_unary (hbound.comp hP) hK
    have hgad := (computableInPolyTime_binFinisherGadget_dispatch hS useM5).comp (hR.prod hmin)
    have hsub := (computableInPolyTime_substUnaryTagPlane targetTag).comp (hP.prod hgad)
    exact ComputableInPolyTime.ite' hcond hsub
      (ComputableInPolyTime.const (invalidLabeledReg3Grid, (⟨[]⟩ : RotationCertificate)))
  refine BSSOracleReducible.of_homLagrange_3x3_select (binaryStepMat a b S) (starterVec a b) Fs
    x y n query hn hquery hM hs hNoEig hRank hInter fun p => ?_
  by_cases hp : IsPlaneLabeledReg3Grid p
  · obtain ⟨z, hz⟩ := hol3LabeledRaw_poly_unaryTag binSigs unarySigs p.1 targetTag
    refine ⟨z, ?_, fun r k hk => ?_⟩
    · rw [hol3LabeledPlane_of_plane hp]; exact hz x y
    · have hkLe : k ≤ bound p := Nat.le_of_lt hk
      have hU := isValidUnaryGadget_binFinisherGadget hS useM5 r k
      have hp' := isPlaneLabeledReg3Grid_substUnaryTagPlane targetTag hp hU
      have hbool : isPlaneLabeledReg3GridBool p = true :=
        (isPlaneLabeledReg3GridBool_eq_true_iff p).mpr hp
      simp only [query, hbool, ↓reduceIte, finOfNat3_val, Nat.min_eq_left hkLe]
      rw [hol3LabeledPlane_of_plane hp', substUnaryTagPlane_fst,
        hol3LabeledRaw_substUnaryTag_binFinisher a b hS hSym useM5 binSigs unarySigs h0
          targetTag hp.1 r k]
      exact hz _ _
  · refine ⟨fun _ => 0, ?_, fun r k _ => ?_⟩
    · rw [hol3LabeledPlane_of_not_plane hp]; simp
    · have hbool : isPlaneLabeledReg3GridBool p = false :=
        Bool.eq_false_iff.mpr fun h => hp ((isPlaneLabeledReg3GridBool_eq_true_iff p).mp h)
      simp only [query, hbool, Bool.false_eq_true, ↓reduceIte]
      rw [hol3LabeledPlane_of_not_plane not_isPlaneLabeledReg3Grid_invalid]; simp

/-! ### Reductions from Labeled Grids to Plain `hol3` / `hol3Plane` -/

/-- Any labeled grid whose edges all have tag `0` and whose unary pins are empty reduces in one
trivial projection to plain `hol3 a b`. -/
theorem hol3Labeled_to_hol3_of_noPins (a b : ℂ) (binSigs : ℕ → SymSig 2) (unarySigs : ℕ → SymSig 1)
    (h0 : binSigs 0 = edgeSig a b) :
    BSSOracleReducible ℂ encLabeledReg3Grid encGraph
      (fun G => if (G.edgeLabels.all fun l => decide (l = 0)) && G.unaryPins.isEmpty then
        hol3Labeled binSigs unarySigs G else 0)
      (hol3 a b) := by
  let cond : LabeledReg3Grid → Bool := fun G =>
    isValidLabeledReg3GridBool G &&
      (G.edgeLabels.all fun l => decide (l = 0)) && G.unaryPins.isEmpty
  have hcond : ComputableInPolyTime cond encLabeledReg3Grid encBool := by
    have hEls : ComputableInPolyTime (fun G : LabeledReg3Grid => G.edgeLabels)
        encLabeledReg3Grid (encList encNat) := by fun_prop
    have hPins : ComputableInPolyTime (fun G : LabeledReg3Grid => G.unaryPins)
        encLabeledReg3Grid (encList (encPair encNat encNat)) := by fun_prop
    have hall0 : ComputableInPolyTime
        (fun G : LabeledReg3Grid => G.edgeLabels.all fun l => decide (l = 0))
        encLabeledReg3Grid encBool :=
      ComputableInPolyTime.allWithInput hEls
        (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
          (ComputableInPolyTime.const 0))
    have hemp : ComputableInPolyTime (fun G : LabeledReg3Grid => G.unaryPins.isEmpty)
        encLabeledReg3Grid encBool := by
      have hlen := (ComputableInPolyTime.length (encPair encNat encNat)).comp hPins
      convert ComputableInPolyTime.decide_eq' hlen (ComputableInPolyTime.const 0) using 1
      funext G; cases h : G.unaryPins <;> simp [h]
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp
        (computableInPolyTime_isValidLabeledReg3GridBool.prod hall0)).prod hemp)
  refine BSSOracleReducible.of_scaled_const_prod_query [] cond (fun _ => [])
    (fun G => G.graph) hcond (ComputableInPolyTime.const []) (by fun_prop)
    (fun _ _ _ h => nomatch h) fun G => ?_
  dsimp only [List.foldl_nil, one_mul, cond]
  by_cases hG : IsValidLabeledReg3Grid G
  · have hb : isValidLabeledReg3GridBool G = true :=
      (isValidLabeledReg3GridBool_eq_true_iff G).mpr hG
    by_cases h01 : ((G.edgeLabels.all fun l => decide (l = 0)) && G.unaryPins.isEmpty) = true
    · simp only [hb, Bool.true_and, h01, ↓reduceIte, one_mul]
      have hAll0 : ∀ l ∈ G.edgeLabels, l = 0 := by
        have h1 := (Bool.and_eq_true ..).mp h01 |>.1
        simpa [List.all_eq_true] using h1
      have hNoPin : G.unaryPins = [] := by
        have h2 := (Bool.and_eq_true ..).mp h01 |>.2
        exact List.isEmpty_iff.mp h2
      have hReg : IsReg3Graph G.graph := by
        refine ⟨hG.1, hG.2.2.1, fun v hv => ?_⟩
        have h := hG.2.2.2.2 v hv
        rw [pinDeg_eq_countP, hNoPin, List.countP_nil, add_zero] at h
        exact h
      rw [hol3Labeled_of_valid hG, hol3_of_isReg3Graph hReg, hol3LabeledRaw_eq_sum, hol3Raw_eq_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hEmpty : (∏ k : Fin G.unaryPins.length,
          let u := unarySigs G.unaryPins[k.val].2
          unaryWeight (u 0) (u 1) (assignAt G.graph σ G.unaryPins[k.val].1)) = 1 := by
        apply Finset.prod_eq_one; intro k
        have hlen0 : G.unaryPins.length = 0 := by rw [hNoPin]; rfl
        exact (Nat.not_lt_zero k.val (hlen0 ▸ k.isLt)).elim
      rw [hEmpty, mul_one]
      refine Finset.prod_congr rfl fun e _ => ?_
      have hlt : e.val < G.edgeLabels.length := by rw [hG.2.1]; exact e.isLt
      rw [List.getD_eq_getElem _ _ hlt, hAll0 _ (List.getElem_mem hlt), h0]; rfl
    · have h01f : ((G.edgeLabels.all fun l => decide (l = 0)) && G.unaryPins.isEmpty) = false :=
        Bool.eq_false_iff.mpr h01
      simp only [hb, Bool.true_and, h01f, Bool.false_eq_true, ↓reduceIte]
  · have hb : isValidLabeledReg3GridBool G = false :=
      Bool.eq_false_iff.mpr fun h => hG ((isValidLabeledReg3GridBool_eq_true_iff G).mp h)
    rw [hol3Labeled_of_not_valid hG]
    simp [hb]

/-- Planar counterpart: any planar labeled grid with all edge labels `0` and no unary pins reduces
in one projection to `hol3Plane a b`. -/
theorem hol3LabeledPlane_to_hol3Plane_of_noPins (a b : ℂ) (binSigs : ℕ → SymSig 2)
    (unarySigs : ℕ → SymSig 1) (h0 : binSigs 0 = edgeSig a b) :
    BSSOracleReducible ℂ encPlaneLabeledReg3Grid encGraphRotationCertificate
      (fun p => if (p.1.edgeLabels.all fun l => decide (l = 0)) && p.1.unaryPins.isEmpty then
        hol3LabeledPlane binSigs unarySigs p else 0)
      (hol3Plane a b) := by
  let cond : LabeledReg3Grid × RotationCertificate → Bool := fun p =>
    isPlaneLabeledReg3GridBool p &&
      (p.1.edgeLabels.all fun l => decide (l = 0)) && p.1.unaryPins.isEmpty
  have hcond : ComputableInPolyTime cond encPlaneLabeledReg3Grid encBool := by
    have hEls : ComputableInPolyTime
        (fun p : LabeledReg3Grid × RotationCertificate => p.1.edgeLabels)
        encPlaneLabeledReg3Grid (encList encNat) := by fun_prop
    have hPins : ComputableInPolyTime
        (fun p : LabeledReg3Grid × RotationCertificate => p.1.unaryPins)
        encPlaneLabeledReg3Grid (encList (encPair encNat encNat)) := by fun_prop
    have hall0 : ComputableInPolyTime
        (fun p : LabeledReg3Grid × RotationCertificate =>
          p.1.edgeLabels.all fun l => decide (l = 0))
        encPlaneLabeledReg3Grid encBool :=
      ComputableInPolyTime.allWithInput hEls
        (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
          (ComputableInPolyTime.const 0))
    have hemp : ComputableInPolyTime
        (fun p : LabeledReg3Grid × RotationCertificate => p.1.unaryPins.isEmpty)
        encPlaneLabeledReg3Grid encBool := by
      have hlen := (ComputableInPolyTime.length (encPair encNat encNat)).comp hPins
      convert ComputableInPolyTime.decide_eq' hlen (ComputableInPolyTime.const 0) using 1
      funext p; cases h : p.1.unaryPins <;> simp [h]
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp
        (computableInPolyTime_isPlaneLabeledReg3GridBool.prod hall0)).prod hemp)
  refine BSSOracleReducible.of_scaled_const_prod_query [] cond (fun _ => [])
    (fun p => (p.1.graph, p.2)) hcond (ComputableInPolyTime.const []) (by fun_prop)
    (fun _ _ _ h => nomatch h) fun p => ?_
  dsimp only [List.foldl_nil, one_mul, cond]
  by_cases hp : IsPlaneLabeledReg3Grid p
  · have hb : isPlaneLabeledReg3GridBool p = true :=
      (isPlaneLabeledReg3GridBool_eq_true_iff p).mpr hp
    by_cases h01 : ((p.1.edgeLabels.all fun l => decide (l = 0)) && p.1.unaryPins.isEmpty) = true
    · simp only [hb, Bool.true_and, h01, ↓reduceIte, one_mul]
      have hAll0 : ∀ l ∈ p.1.edgeLabels, l = 0 := by
        have h1 := (Bool.and_eq_true ..).mp h01 |>.1
        simpa [List.all_eq_true] using h1
      have hNoPin : p.1.unaryPins = [] := by
        have h2 := (Bool.and_eq_true ..).mp h01 |>.2
        exact List.isEmpty_iff.mp h2
      have hReg : IsReg3Graph p.1.graph := by
        refine ⟨hp.1.1, hp.1.2.2.1, fun v hv => ?_⟩
        have h := hp.1.2.2.2.2 v hv
        rw [pinDeg_eq_countP, hNoPin, List.countP_nil, add_zero] at h
        exact h
      have hPinEq : pinGraph p.1 = p.1.graph := by
        cases h : pinGraph p.1
        have hv := pinGraph_vertices p.1; have he := pinGraph_edges p.1
        rw [h, hNoPin] at hv he
        simp only [List.length_nil, List.range_zero, List.map_nil, List.append_nil,
          List.zipIdx_nil] at hv he
        cases hg : p.1.graph; rw [hg] at hv he; simp only [hv, he]
      have hPlane : IsPlaneReg3 (p.1.graph, p.2) := ⟨hReg, by rw [← hPinEq]; exact hp.2⟩
      rw [hol3LabeledPlane_of_plane hp, hol3Plane_of_isPlaneReg3 hPlane,
        hol3LabeledRaw_eq_sum, hol3Raw_eq_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hEmpty : (∏ k : Fin p.1.unaryPins.length,
          let u := unarySigs p.1.unaryPins[k.val].2
          unaryWeight (u 0) (u 1) (assignAt p.1.graph σ p.1.unaryPins[k.val].1)) = 1 := by
        apply Finset.prod_eq_one; intro k
        have hlen0 : p.1.unaryPins.length = 0 := by rw [hNoPin]; rfl
        exact (Nat.not_lt_zero k.val (hlen0 ▸ k.isLt)).elim
      rw [hEmpty, mul_one]
      refine Finset.prod_congr rfl fun e _ => ?_
      have hlt : e.val < p.1.edgeLabels.length := by rw [hp.1.2.1]; exact e.isLt
      rw [List.getD_eq_getElem _ _ hlt, hAll0 _ (List.getElem_mem hlt), h0]; rfl
    · have h01f : ((p.1.edgeLabels.all fun l => decide (l = 0)) && p.1.unaryPins.isEmpty) = false :=
        Bool.eq_false_iff.mpr h01
      simp only [hb, Bool.true_and, h01f, Bool.false_eq_true, ↓reduceIte]
  · have hb : isPlaneLabeledReg3GridBool p = false :=
      Bool.eq_false_iff.mpr fun h => hp ((isPlaneLabeledReg3GridBool_eq_true_iff p).mp h)
    rw [hol3LabeledPlane_of_not_plane hp]
    simp [hb]

/-! ### Tag-Guarded Sequential Unary Elimination (`guardTags`) -/

/-- Boolean guard asserting that every binary edge of `G` has tag `0` and every unary pin tag
belongs to the finite list `tags`. -/
@[expose] def guardTags (tags : List ℕ) (G : LabeledReg3Grid) : Bool :=
  (G.edgeLabels.all fun l => decide (l = 0)) &&
    (G.unaryPins.all fun p => tags.any fun t => decide (p.2 = t))

theorem guardTags_eq_true_iff (tags : List ℕ) (G : LabeledReg3Grid) :
    guardTags tags G = true ↔
      (∀ l ∈ G.edgeLabels, l = 0) ∧ (∀ p ∈ G.unaryPins, p.2 ∈ tags) := by
  simp [guardTags]

theorem guardTags_nil (G : LabeledReg3Grid) :
    guardTags [] G = ((G.edgeLabels.all fun l => decide (l = 0)) && G.unaryPins.isEmpty) := by
  unfold guardTags
  congr 1
  cases G.unaryPins <;> simp

theorem guardTags_substUnaryTag {targetTag : ℕ} {rest : List ℕ} {G : LabeledReg3Grid}
    {U : RawUnaryGadget} (h : guardTags (targetTag :: rest) G = true) :
    guardTags rest (substUnaryTag G targetTag U) = true := by
  simp only [guardTags, substUnaryTag_edgeLabels, substUnaryTag_unaryPins, Bool.and_eq_true,
    List.all_eq_true, List.all_append, List.mem_filter, List.any_cons, List.any_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  refine ⟨⟨h.1, ?_⟩, ?_⟩
  · intro l hl; exact (List.eq_of_mem_replicate hl)
  · intro p ⟨hp, hne⟩
    rcases h.2 p hp with heq | hmem
    · exact absurd heq hne
    · exact hmem

theorem computableInPolyTime_guardTags (tags : List ℕ) :
    ComputableInPolyTime (guardTags tags) encLabeledReg3Grid encBool := by
  unfold guardTags
  have hEls : ComputableInPolyTime (fun G : LabeledReg3Grid => G.edgeLabels)
      encLabeledReg3Grid (encList encNat) := by fun_prop
  have hPins : ComputableInPolyTime (fun G : LabeledReg3Grid => G.unaryPins)
      encLabeledReg3Grid (encList (encPair encNat encNat)) := by fun_prop
  have hall0 : ComputableInPolyTime
      (fun G : LabeledReg3Grid => G.edgeLabels.all fun l => decide (l = 0))
      encLabeledReg3Grid encBool :=
    ComputableInPolyTime.allWithInput hEls
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.const 0))
  have hallP : ComputableInPolyTime
      (fun G : LabeledReg3Grid => G.unaryPins.all fun p => tags.any fun t => decide (p.2 = t))
      encLabeledReg3Grid encBool := by
    refine ComputableInPolyTime.allWithInput hPins ?_
    refine ComputableInPolyTime.anyWithInput (encA := encNat)
      (ComputableInPolyTime.const (encOut := encList encNat) tags) ?_
    exact ComputableInPolyTime.decide_eq' (by fun_prop) (ComputableInPolyTime.snd _ encNat)
  exact ComputableInPolyTime.bool_and.comp (hall0.prod hallP)

/-- Tag-guarded `hol3Labeled`: equals `hol3Labeled binSigs unarySigs G` when `guardTags tags G`
holds, and `0` otherwise. -/
@[expose] noncomputable def hol3LabeledTags (tags : List ℕ) (binSigs : ℕ → SymSig 2)
    (unarySigs : ℕ → SymSig 1) (G : LabeledReg3Grid) : ℂ :=
  if guardTags tags G then hol3Labeled binSigs unarySigs G else 0

theorem hol3LabeledTags_of_true {tags : List ℕ} {binSigs : ℕ → SymSig 2}
    {unarySigs : ℕ → SymSig 1} {G : LabeledReg3Grid} (h : guardTags tags G = true) :
    hol3LabeledTags tags binSigs unarySigs G = hol3Labeled binSigs unarySigs G := by
  simp [hol3LabeledTags, h]

theorem hol3LabeledTags_of_false {tags : List ℕ} {binSigs : ℕ → SymSig 2}
    {unarySigs : ℕ → SymSig 1} {G : LabeledReg3Grid} (h : guardTags tags G = false) :
    hol3LabeledTags tags binSigs unarySigs G = 0 := by
  simp [hol3LabeledTags, h]

theorem hol3LabeledTags_invalid (tags : List ℕ) (binSigs : ℕ → SymSig 2)
    (unarySigs : ℕ → SymSig 1) :
    hol3LabeledTags tags binSigs unarySigs invalidLabeledReg3Grid = 0 := by
  simp [hol3LabeledTags, hol3Labeled_of_not_valid not_isValidLabeledReg3Grid_invalid]

/-- Tag-guarded `hol3LabeledPlane`: equals `hol3LabeledPlane binSigs unarySigs p` when
`guardTags tags p.1` holds, and `0` otherwise. -/
@[expose] noncomputable def hol3LabeledPlaneTags (tags : List ℕ) (binSigs : ℕ → SymSig 2)
    (unarySigs : ℕ → SymSig 1) (p : LabeledReg3Grid × RotationCertificate) : ℂ :=
  if guardTags tags p.1 then hol3LabeledPlane binSigs unarySigs p else 0

theorem hol3LabeledPlaneTags_of_true {tags : List ℕ} {binSigs : ℕ → SymSig 2}
    {unarySigs : ℕ → SymSig 1} {p : LabeledReg3Grid × RotationCertificate}
    (h : guardTags tags p.1 = true) :
    hol3LabeledPlaneTags tags binSigs unarySigs p = hol3LabeledPlane binSigs unarySigs p := by
  simp [hol3LabeledPlaneTags, h]

theorem hol3LabeledPlaneTags_of_false {tags : List ℕ} {binSigs : ℕ → SymSig 2}
    {unarySigs : ℕ → SymSig 1} {p : LabeledReg3Grid × RotationCertificate}
    (h : guardTags tags p.1 = false) :
    hol3LabeledPlaneTags tags binSigs unarySigs p = 0 := by
  simp [hol3LabeledPlaneTags, h]

theorem hol3LabeledPlaneTags_invalid (tags : List ℕ) (binSigs : ℕ → SymSig 2)
    (unarySigs : ℕ → SymSig 1) :
    hol3LabeledPlaneTags tags binSigs unarySigs (invalidLabeledReg3Grid, ⟨[]⟩) = 0 := by
  simp [hol3LabeledPlaneTags, hol3LabeledPlane_of_not_plane not_isPlaneLabeledReg3Grid_invalid]

theorem hol3LabeledTags_nil_to_hol3 (a b : ℂ) (binSigs : ℕ → SymSig 2) (unarySigs : ℕ → SymSig 1)
    (h0 : binSigs 0 = edgeSig a b) :
    BSSOracleReducible ℂ encLabeledReg3Grid encGraph
      (hol3LabeledTags [] binSigs unarySigs) (hol3 a b) := by
  convert hol3Labeled_to_hol3_of_noPins a b binSigs unarySigs h0 using 1
  funext G; simp [hol3LabeledTags, guardTags_nil]

theorem hol3LabeledPlaneTags_nil_to_hol3Plane (a b : ℂ) (binSigs : ℕ → SymSig 2)
    (unarySigs : ℕ → SymSig 1) (h0 : binSigs 0 = edgeSig a b) :
    BSSOracleReducible ℂ encPlaneLabeledReg3Grid encGraphRotationCertificate
      (hol3LabeledPlaneTags [] binSigs unarySigs) (hol3Plane a b) := by
  convert hol3LabeledPlane_to_hol3Plane_of_noPins a b binSigs unarySigs h0 using 1
  funext p; simp [hol3LabeledPlaneTags, guardTags_nil]

/-- Tag-guarded `lemma_unaryConstruction` peeling `targetTag` off `targetTag :: rest`. -/
theorem lemma_unaryConstruction_tags (a b : ℂ) {S : RawUnaryStep} {U : RawUnaryGadget}
    (hS : IsValidUnaryStep S) (hU : IsValidUnaryGadget U)
    (binSigs : ℕ → SymSig 2) (unarySigs : ℕ → SymSig 1) (targetTag : ℕ) (rest : List ℕ)
    (x y : ℂ) (h0 : binSigs 0 = edgeSig a b)
    (hdet : (unaryStepMat a b S).det ≠ 0) {α β : ℂ}
    (hα : (unaryStepMat a b S).charpoly.IsRoot α)
    (hβ : (unaryStepMat a b S).charpoly.IsRoot β)
    (hratio : ∀ k : ℕ, 1 ≤ k → (α / β) ^ k ≠ 1)
    (hs0 : unaryDanglingSig a b U ≠ 0)
    (hnotEig : ∀ c : ℂ, unaryStepMat a b S *ᵥ unaryDanglingSig a b U ≠ c • unaryDanglingSig a b U) :
    BSSOracleReducible ℂ encLabeledReg3Grid encLabeledReg3Grid
      (hol3LabeledTags (targetTag :: rest) binSigs (Function.update unarySigs targetTag ![x, y]))
      (hol3LabeledTags rest binSigs unarySigs) := by
  let n : LabeledReg3Grid → ℕ := fun G => G.unaryPins.countP fun p => decide (p.2 = targetTag)
  let ok : LabeledReg3Grid → Bool := fun G =>
    isValidLabeledReg3GridBool G && guardTags (targetTag :: rest) G
  let query : LabeledReg3Grid × ℕ → LabeledReg3Grid := fun p =>
    if ok p.1 then substUnaryTag p.1 targetTag (iterUnaryStep S U (min p.2 (n p.1)))
    else invalidLabeledReg3Grid
  have hn : ComputableInPolyTime n encLabeledReg3Grid encUnary :=
    computableInPolyTime_pinTagCount targetTag
  have hok : ComputableInPolyTime ok encLabeledReg3Grid encBool :=
    ComputableInPolyTime.bool_and.comp
      (computableInPolyTime_isValidLabeledReg3GridBool.prod
        (computableInPolyTime_guardTags (targetTag :: rest)))
  have hquery : ComputableInPolyTime query
      (encPair encLabeledReg3Grid encNat) encLabeledReg3Grid := by
    have hmin := computableInPolyTime_min_unary
      (hn.comp (ComputableInPolyTime.fst encLabeledReg3Grid encNat))
      (ComputableInPolyTime.snd encLabeledReg3Grid encNat)
    have hiter := (computableInPolyTime_iterUnaryStep hS hU).comp hmin
    have hsub := (computableInPolyTime_substUnaryTag targetTag).comp
      ((ComputableInPolyTime.fst encLabeledReg3Grid encNat).prod hiter)
    exact ComputableInPolyTime.ite'
      (hok.comp (ComputableInPolyTime.fst encLabeledReg3Grid encNat))
      hsub (ComputableInPolyTime.const invalidLabeledReg3Grid)
  refine BSSOracleReducible.of_homLagrange_2x2 (unaryStepMat a b S) (unaryDanglingSig a b U) x y
    n query hn hquery
    (fun _ k l hkl => pairwiseLinIndep_pow_fin2 hdet hα hβ hratio hs0 hnotEig
      k.val l.val (Fin.val_ne_of_ne hkl))
    (fun G => ?_)
  by_cases hOk : ok G = true
  · have hG : IsValidLabeledReg3Grid G :=
      (isValidLabeledReg3GridBool_eq_true_iff G).mp ((Bool.and_eq_true ..).mp hOk).1
    have hTg : guardTags (targetTag :: rest) G = true := ((Bool.and_eq_true ..).mp hOk).2
    obtain ⟨z, hz⟩ := hol3LabeledRaw_poly_unaryTag binSigs unarySigs G targetTag
    refine ⟨z, ?_, fun k => ?_⟩
    · rw [hol3LabeledTags_of_true hTg, hol3Labeled_of_valid hG]; exact hz x y
    · have hkLe : k.val ≤ n G := Nat.le_of_lt_succ k.isLt
      have hU' := isValidUnaryGadget_iterUnaryStep hS hU k.val
      have hG' := isValidLabeledReg3Grid_substUnaryTag targetTag hG hU'
      have hTg' := guardTags_substUnaryTag (U := iterUnaryStep S U k.val) hTg
      simp only [query, hOk, ↓reduceIte, Nat.min_eq_left hkLe]
      rw [hol3LabeledTags_of_true hTg', hol3Labeled_of_valid hG',
        hol3LabeledRaw_substUnaryTag_iter a b hS hU binSigs unarySigs h0 targetTag hG k.val]
      exact hz _ _
  · have hOkF : ok G = false := Bool.eq_false_iff.mpr hOk
    refine ⟨fun _ => 0, ?_, fun k => ?_⟩
    · simp only [zero_mul, Finset.sum_const_zero, hol3LabeledTags]
      by_cases hTg : guardTags (targetTag :: rest) G = true
      · have hInvalid : ¬ IsValidLabeledReg3Grid G := fun hG =>
          hOk (by simp [ok, (isValidLabeledReg3GridBool_eq_true_iff G).mpr hG, hTg])
        rw [ite_eq_left hTg, hol3Labeled_of_not_valid hInvalid]
      · rw [ite_eq_right hTg]
    · simp only [query, hOkF, Bool.false_eq_true, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      rw [hol3LabeledTags, hol3Labeled_of_not_valid not_isValidLabeledReg3Grid_invalid]; simp

/-- Planar tag-guarded `lemma_unaryConstruction` peeling `targetTag` off `targetTag :: rest`. -/
theorem lemma_unaryConstruction_planar_tags (a b : ℂ) {S : RawUnaryStep} {U : RawUnaryGadget}
    (hS : IsValidUnaryStep S) (hU : IsValidUnaryGadget U)
    (binSigs : ℕ → SymSig 2) (unarySigs : ℕ → SymSig 1) (targetTag : ℕ) (rest : List ℕ)
    (x y : ℂ) (h0 : binSigs 0 = edgeSig a b)
    (hdet : (unaryStepMat a b S).det ≠ 0) {α β : ℂ}
    (hα : (unaryStepMat a b S).charpoly.IsRoot α)
    (hβ : (unaryStepMat a b S).charpoly.IsRoot β)
    (hratio : ∀ k : ℕ, 1 ≤ k → (α / β) ^ k ≠ 1)
    (hs0 : unaryDanglingSig a b U ≠ 0)
    (hnotEig : ∀ c : ℂ, unaryStepMat a b S *ᵥ unaryDanglingSig a b U ≠ c • unaryDanglingSig a b U) :
    BSSOracleReducible ℂ encPlaneLabeledReg3Grid encPlaneLabeledReg3Grid
      (hol3LabeledPlaneTags (targetTag :: rest) binSigs
        (Function.update unarySigs targetTag ![x, y]))
      (hol3LabeledPlaneTags rest binSigs unarySigs) := by
  let n : LabeledReg3Grid × RotationCertificate → ℕ :=
    fun p => p.1.unaryPins.countP fun q => decide (q.2 = targetTag)
  let ok : LabeledReg3Grid × RotationCertificate → Bool := fun p =>
    isPlaneLabeledReg3GridBool p && guardTags (targetTag :: rest) p.1
  let query : (LabeledReg3Grid × RotationCertificate) × ℕ →
      LabeledReg3Grid × RotationCertificate := fun q =>
    if ok q.1 then substUnaryTagPlane q.1 targetTag (iterUnaryStep S U (min q.2 (n q.1)))
    else (invalidLabeledReg3Grid, (⟨[]⟩ : RotationCertificate))
  have hn : ComputableInPolyTime n encPlaneLabeledReg3Grid encUnary :=
    (computableInPolyTime_pinTagCount targetTag).comp
      (ComputableInPolyTime.fst encLabeledReg3Grid encRotationCertificate)
  have hok : ComputableInPolyTime ok encPlaneLabeledReg3Grid encBool :=
    ComputableInPolyTime.bool_and.comp
      (computableInPolyTime_isPlaneLabeledReg3GridBool.prod
        ((computableInPolyTime_guardTags (targetTag :: rest)).comp
          (ComputableInPolyTime.fst encLabeledReg3Grid encRotationCertificate)))
  have hquery : ComputableInPolyTime query (encPair encPlaneLabeledReg3Grid encNat)
      encPlaneLabeledReg3Grid := by
    have hmin := computableInPolyTime_min_unary
      (hn.comp (ComputableInPolyTime.fst encPlaneLabeledReg3Grid encNat))
      (ComputableInPolyTime.snd encPlaneLabeledReg3Grid encNat)
    have hiter := (computableInPolyTime_iterUnaryStep hS hU).comp hmin
    have hsub := (computableInPolyTime_substUnaryTagPlane targetTag).comp
      ((ComputableInPolyTime.fst encPlaneLabeledReg3Grid encNat).prod hiter)
    exact ComputableInPolyTime.ite'
      (hok.comp (ComputableInPolyTime.fst encPlaneLabeledReg3Grid encNat))
      hsub (ComputableInPolyTime.const (invalidLabeledReg3Grid, (⟨[]⟩ : RotationCertificate)))
  refine BSSOracleReducible.of_homLagrange_2x2 (unaryStepMat a b S) (unaryDanglingSig a b U) x y
    n query hn hquery
    (fun _ k l hkl => pairwiseLinIndep_pow_fin2 hdet hα hβ hratio hs0 hnotEig
      k.val l.val (Fin.val_ne_of_ne hkl))
    (fun p => ?_)
  by_cases hOk : ok p = true
  · have hp : IsPlaneLabeledReg3Grid p :=
      (isPlaneLabeledReg3GridBool_eq_true_iff p).mp ((Bool.and_eq_true ..).mp hOk).1
    have hTg : guardTags (targetTag :: rest) p.1 = true := ((Bool.and_eq_true ..).mp hOk).2
    obtain ⟨z, hz⟩ := hol3LabeledRaw_poly_unaryTag binSigs unarySigs p.1 targetTag
    refine ⟨z, ?_, fun k => ?_⟩
    · rw [hol3LabeledPlaneTags_of_true hTg, hol3LabeledPlane_of_plane hp]; exact hz x y
    · have hkLe : k.val ≤ n p := Nat.le_of_lt_succ k.isLt
      have hU' := isValidUnaryGadget_iterUnaryStep hS hU k.val
      have hp' := isPlaneLabeledReg3Grid_substUnaryTagPlane targetTag hp hU'
      have hTg' : guardTags rest
          (substUnaryTagPlane p targetTag (iterUnaryStep S U k.val)).1 = true :=
        guardTags_substUnaryTag (U := iterUnaryStep S U k.val) hTg
      simp only [query, hOk, ↓reduceIte, Nat.min_eq_left hkLe]
      rw [hol3LabeledPlaneTags_of_true hTg', hol3LabeledPlane_of_plane hp',
        substUnaryTagPlane_fst,
        hol3LabeledRaw_substUnaryTag_iter a b hS hU binSigs unarySigs h0 targetTag hp.1 k.val]
      exact hz _ _
  · have hOkF : ok p = false := Bool.eq_false_iff.mpr hOk
    refine ⟨fun _ => 0, ?_, fun k => ?_⟩
    · simp only [zero_mul, Finset.sum_const_zero, hol3LabeledPlaneTags]
      by_cases hTg : guardTags (targetTag :: rest) p.1 = true
      · have hInvalid : ¬ IsPlaneLabeledReg3Grid p := fun hp =>
          hOk (by simp [ok, (isPlaneLabeledReg3GridBool_eq_true_iff p).mpr hp, hTg])
        rw [ite_eq_left hTg, hol3LabeledPlane_of_not_plane hInvalid]
      · rw [ite_eq_right hTg]
    · simp only [query, hOkF, Bool.false_eq_true, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      rw [hol3LabeledPlaneTags, hol3LabeledPlane_of_not_plane not_isPlaneLabeledReg3Grid_invalid]
      simp

/-- Tag-guarded `theorem_mainUnary` peeling `targetTag` off `targetTag :: rest`. -/
theorem theorem_mainUnary_tags (a b : ℂ) (hab1 : a * b ≠ 1) (hcube : a ^ 3 ≠ b ^ 3)
    {S : RawUnaryStep} (hS : IsValidUnaryStep S)
    (binSigs : ℕ → SymSig 2) (unarySigs : ℕ → SymSig 1) (targetTag : ℕ) (rest : List ℕ)
    (x y : ℂ) (h0 : binSigs 0 = edgeSig a b)
    (hdet : (unaryStepMat a b S).det ≠ 0) {α β : ℂ}
    (hα : (unaryStepMat a b S).charpoly.IsRoot α)
    (hβ : (unaryStepMat a b S).charpoly.IsRoot β)
    (hratio : ∀ k : ℕ, 1 ≤ k → (α / β) ^ k ≠ 1) :
    BSSOracleReducible ℂ encLabeledReg3Grid encLabeledReg3Grid
      (hol3LabeledTags (targetTag :: rest) binSigs (Function.update unarySigs targetTag ![x, y]))
      (hol3LabeledTags rest binSigs unarySigs) := by
  obtain ⟨U, hU, hs0, hne⟩ := exists_valid_unaryStarter_nonEig a b hab1 hcube hdet hα hβ hratio
  exact lemma_unaryConstruction_tags a b hS hU binSigs unarySigs targetTag rest x y h0 hdet hα hβ
    hratio hs0 hne

/-- Planar tag-guarded `theorem_mainUnary` peeling `targetTag` off `targetTag :: rest`. -/
theorem theorem_mainUnary_planar_tags (a b : ℂ) (hab1 : a * b ≠ 1) (hcube : a ^ 3 ≠ b ^ 3)
    {S : RawUnaryStep} (hS : IsValidUnaryStep S)
    (binSigs : ℕ → SymSig 2) (unarySigs : ℕ → SymSig 1) (targetTag : ℕ) (rest : List ℕ)
    (x y : ℂ) (h0 : binSigs 0 = edgeSig a b)
    (hdet : (unaryStepMat a b S).det ≠ 0) {α β : ℂ}
    (hα : (unaryStepMat a b S).charpoly.IsRoot α)
    (hβ : (unaryStepMat a b S).charpoly.IsRoot β)
    (hratio : ∀ k : ℕ, 1 ≤ k → (α / β) ^ k ≠ 1) :
    BSSOracleReducible ℂ encPlaneLabeledReg3Grid encPlaneLabeledReg3Grid
      (hol3LabeledPlaneTags (targetTag :: rest) binSigs
        (Function.update unarySigs targetTag ![x, y]))
      (hol3LabeledPlaneTags rest binSigs unarySigs) := by
  obtain ⟨U, hU, hs0, hne⟩ := exists_valid_unaryStarter_nonEig a b hab1 hcube hdet hα hβ hratio
  exact lemma_unaryConstruction_planar_tags a b hS hU binSigs unarySigs targetTag rest x y h0 hdet
    hα hβ hratio hs0 hne

/-- Tag-guarded `lemma_mainLemma` peeling `targetTag` off `targetTag :: rest`. -/
theorem lemma_mainLemma_tags (a b : ℂ) {S : RawBinaryStep}
    (hS : IsValidBinaryStep S) (hSym : IsSymBinaryStep a b S) (useM5 : Bool)
    (binSigs : ℕ → SymSig 2) (unarySigs : ℕ → SymSig 1) (targetTag : ℕ) (rest : List ℕ)
    (x y : ℂ) (h0 : binSigs 0 = edgeSig a b)
    (hM : IsUnit (binaryStepMat a b S).det) (hs : starterVec a b ≠ 0)
    (hNoEig : ∀ k : ℕ, 1 ≤ k → ∀ c : ℂ,
      (binaryStepMat a b S) ^ k *ᵥ starterVec a b ≠ c • starterVec a b)
    (hRank : ∀ r : Fin 3,
      (match r.val with
        | 0 => finisherMat a b
        | 1 => finisherMat a b * M4 a b
        | _ => finisherMat a b * (if useM5 then M5 a b else M4 a b * M4 a b)).rank = 2)
    (hInter : ⨅ r : Fin 3,
      rowSpace (match r.val with
        | 0 => finisherMat a b
        | 1 => finisherMat a b * M4 a b
        | _ => finisherMat a b * (if useM5 then M5 a b else M4 a b * M4 a b)) = ⊥) :
    BSSOracleReducible ℂ encLabeledReg3Grid encLabeledReg3Grid
      (hol3LabeledTags (targetTag :: rest) binSigs (Function.update unarySigs targetTag ![x, y]))
      (hol3LabeledTags rest binSigs unarySigs) := by
  let Fs : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ := fun r =>
    match r.val with
    | 0 => finisherMat a b
    | 1 => finisherMat a b * M4 a b
    | _ => finisherMat a b * (if useM5 then M5 a b else M4 a b * M4 a b)
  let n : LabeledReg3Grid → ℕ := fun G => G.unaryPins.countP fun p => decide (p.2 = targetTag)
  let bound : LabeledReg3Grid → ℕ := fun G => (n G + 2) ^ 3 + 1
  let ok : LabeledReg3Grid → Bool := fun G =>
    isValidLabeledReg3GridBool G && guardTags (targetTag :: rest) G
  let query : LabeledReg3Grid × (ℕ × ℕ) → LabeledReg3Grid := fun p =>
    if ok p.1 then
      substUnaryTag p.1 targetTag
        (binFinisherGadget S useM5 (finOfNat3 p.2.1) (min p.2.2 (bound p.1)))
    else invalidLabeledReg3Grid
  have hn : ComputableInPolyTime n encLabeledReg3Grid encUnary :=
    computableInPolyTime_pinTagCount targetTag
  have hbound : ComputableInPolyTime bound encLabeledReg3Grid encUnary := by
    have hp2 := ComputableInPolyTime.unary_add.comp (hn.prod (ComputableInPolyTime.const 2))
    have hsq := ComputableInPolyTime.unary_mul.comp (hp2.prod hp2)
    have hcu := ComputableInPolyTime.unary_mul.comp (hsq.prod hp2)
    have hadd := ComputableInPolyTime.unary_add.comp (hcu.prod (ComputableInPolyTime.const 1))
    convert hadd using 1; funext G; dsimp only [bound, Function.comp_apply]; ring
  have hok : ComputableInPolyTime ok encLabeledReg3Grid encBool :=
    ComputableInPolyTime.bool_and.comp
      (computableInPolyTime_isValidLabeledReg3GridBool.prod
        (computableInPolyTime_guardTags (targetTag :: rest)))
  have hquery : ComputableInPolyTime query (encPair encLabeledReg3Grid (encPair encNat encNat))
      encLabeledReg3Grid := by
    let encIn := encPair encLabeledReg3Grid (encPair encNat encNat)
    have hG : ComputableInPolyTime (fun p : LabeledReg3Grid × (ℕ × ℕ) => p.1)
        encIn encLabeledReg3Grid := ComputableInPolyTime.fst _ _
    have hR : ComputableInPolyTime (fun p : LabeledReg3Grid × (ℕ × ℕ) => p.2.1) encIn encNat := by
      fun_prop
    have hK : ComputableInPolyTime (fun p : LabeledReg3Grid × (ℕ × ℕ) => p.2.2) encIn encNat := by
      fun_prop
    have hmin := computableInPolyTime_min_unary (hbound.comp hG) hK
    have hgad := (computableInPolyTime_binFinisherGadget_dispatch hS useM5).comp (hR.prod hmin)
    have hsub := (computableInPolyTime_substUnaryTag targetTag).comp (hG.prod hgad)
    exact ComputableInPolyTime.ite' (hok.comp hG) hsub
      (ComputableInPolyTime.const invalidLabeledReg3Grid)
  refine BSSOracleReducible.of_homLagrange_3x3_select (binaryStepMat a b S) (starterVec a b) Fs
    x y n query hn hquery hM hs hNoEig hRank hInter fun G => ?_
  by_cases hOk : ok G = true
  · have hG : IsValidLabeledReg3Grid G :=
      (isValidLabeledReg3GridBool_eq_true_iff G).mp ((Bool.and_eq_true ..).mp hOk).1
    have hTg : guardTags (targetTag :: rest) G = true := ((Bool.and_eq_true ..).mp hOk).2
    obtain ⟨z, hz⟩ := hol3LabeledRaw_poly_unaryTag binSigs unarySigs G targetTag
    refine ⟨z, ?_, fun r k hk => ?_⟩
    · rw [hol3LabeledTags_of_true hTg, hol3Labeled_of_valid hG]; exact hz x y
    · have hkLe : k ≤ bound G := Nat.le_of_lt hk
      have hU := isValidUnaryGadget_binFinisherGadget hS useM5 r k
      have hG' := isValidLabeledReg3Grid_substUnaryTag targetTag hG hU
      have hTg' := guardTags_substUnaryTag (U := binFinisherGadget S useM5 r k) hTg
      simp only [query, hOk, ↓reduceIte, finOfNat3_val, Nat.min_eq_left hkLe]
      rw [hol3LabeledTags_of_true hTg', hol3Labeled_of_valid hG',
        hol3LabeledRaw_substUnaryTag_binFinisher a b hS hSym useM5 binSigs unarySigs h0
          targetTag hG r k]
      exact hz _ _
  · have hOkF : ok G = false := Bool.eq_false_iff.mpr hOk
    refine ⟨fun _ => 0, ?_, fun r k _ => ?_⟩
    · simp only [zero_mul, Finset.sum_const_zero, hol3LabeledTags]
      by_cases hTg : guardTags (targetTag :: rest) G = true
      · have hInvalid : ¬ IsValidLabeledReg3Grid G := fun hG =>
          hOk (by simp [ok, (isValidLabeledReg3GridBool_eq_true_iff G).mpr hG, hTg])
        rw [ite_eq_left hTg, hol3Labeled_of_not_valid hInvalid]
      · rw [ite_eq_right hTg]
    · simp only [query, hOkF, Bool.false_eq_true, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      rw [hol3LabeledTags, hol3Labeled_of_not_valid not_isValidLabeledReg3Grid_invalid]; simp

/-- Planar tag-guarded `lemma_mainLemma` peeling `targetTag` off `targetTag :: rest`. -/
theorem lemma_mainLemma_planar_tags (a b : ℂ) {S : RawBinaryStep}
    (hS : IsValidBinaryStep S) (hSym : IsSymBinaryStep a b S) (useM5 : Bool)
    (binSigs : ℕ → SymSig 2) (unarySigs : ℕ → SymSig 1) (targetTag : ℕ) (rest : List ℕ)
    (x y : ℂ) (h0 : binSigs 0 = edgeSig a b)
    (hM : IsUnit (binaryStepMat a b S).det) (hs : starterVec a b ≠ 0)
    (hNoEig : ∀ k : ℕ, 1 ≤ k → ∀ c : ℂ,
      (binaryStepMat a b S) ^ k *ᵥ starterVec a b ≠ c • starterVec a b)
    (hRank : ∀ r : Fin 3,
      (match r.val with
        | 0 => finisherMat a b
        | 1 => finisherMat a b * M4 a b
        | _ => finisherMat a b * (if useM5 then M5 a b else M4 a b * M4 a b)).rank = 2)
    (hInter : ⨅ r : Fin 3,
      rowSpace (match r.val with
        | 0 => finisherMat a b
        | 1 => finisherMat a b * M4 a b
        | _ => finisherMat a b * (if useM5 then M5 a b else M4 a b * M4 a b)) = ⊥) :
    BSSOracleReducible ℂ encPlaneLabeledReg3Grid encPlaneLabeledReg3Grid
      (hol3LabeledPlaneTags (targetTag :: rest) binSigs
        (Function.update unarySigs targetTag ![x, y]))
      (hol3LabeledPlaneTags rest binSigs unarySigs) := by
  let Fs : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ := fun r =>
    match r.val with
    | 0 => finisherMat a b
    | 1 => finisherMat a b * M4 a b
    | _ => finisherMat a b * (if useM5 then M5 a b else M4 a b * M4 a b)
  let n : LabeledReg3Grid × RotationCertificate → ℕ :=
    fun p => p.1.unaryPins.countP fun q => decide (q.2 = targetTag)
  let bound : LabeledReg3Grid × RotationCertificate → ℕ := fun p => (n p + 2) ^ 3 + 1
  let ok : LabeledReg3Grid × RotationCertificate → Bool := fun p =>
    isPlaneLabeledReg3GridBool p && guardTags (targetTag :: rest) p.1
  let query : (LabeledReg3Grid × RotationCertificate) × (ℕ × ℕ) →
      LabeledReg3Grid × RotationCertificate := fun q =>
    if ok q.1 then
      substUnaryTagPlane q.1 targetTag
        (binFinisherGadget S useM5 (finOfNat3 q.2.1) (min q.2.2 (bound q.1)))
    else (invalidLabeledReg3Grid, (⟨[]⟩ : RotationCertificate))
  have hn : ComputableInPolyTime n encPlaneLabeledReg3Grid encUnary :=
    (computableInPolyTime_pinTagCount targetTag).comp
      (ComputableInPolyTime.fst encLabeledReg3Grid encRotationCertificate)
  have hbound : ComputableInPolyTime bound encPlaneLabeledReg3Grid encUnary := by
    have hp2 := ComputableInPolyTime.unary_add.comp (hn.prod (ComputableInPolyTime.const 2))
    have hsq := ComputableInPolyTime.unary_mul.comp (hp2.prod hp2)
    have hcu := ComputableInPolyTime.unary_mul.comp (hsq.prod hp2)
    have hadd := ComputableInPolyTime.unary_add.comp (hcu.prod (ComputableInPolyTime.const 1))
    convert hadd using 1; funext p; dsimp only [bound, Function.comp_apply]; ring
  have hok : ComputableInPolyTime ok encPlaneLabeledReg3Grid encBool :=
    ComputableInPolyTime.bool_and.comp
      (computableInPolyTime_isPlaneLabeledReg3GridBool.prod
        ((computableInPolyTime_guardTags (targetTag :: rest)).comp
          (ComputableInPolyTime.fst encLabeledReg3Grid encRotationCertificate)))
  have hquery : ComputableInPolyTime query
      (encPair encPlaneLabeledReg3Grid (encPair encNat encNat)) encPlaneLabeledReg3Grid := by
    let encIn := encPair encPlaneLabeledReg3Grid (encPair encNat encNat)
    have hP : ComputableInPolyTime
        (fun q : (LabeledReg3Grid × RotationCertificate) × (ℕ × ℕ) => q.1)
        encIn encPlaneLabeledReg3Grid := ComputableInPolyTime.fst _ _
    have hR : ComputableInPolyTime
        (fun q : (LabeledReg3Grid × RotationCertificate) × (ℕ × ℕ) => q.2.1) encIn encNat := by
      fun_prop
    have hK : ComputableInPolyTime
        (fun q : (LabeledReg3Grid × RotationCertificate) × (ℕ × ℕ) => q.2.2) encIn encNat := by
      fun_prop
    have hmin := computableInPolyTime_min_unary (hbound.comp hP) hK
    have hgad := (computableInPolyTime_binFinisherGadget_dispatch hS useM5).comp (hR.prod hmin)
    have hsub := (computableInPolyTime_substUnaryTagPlane targetTag).comp (hP.prod hgad)
    exact ComputableInPolyTime.ite' (hok.comp hP) hsub
      (ComputableInPolyTime.const (invalidLabeledReg3Grid, (⟨[]⟩ : RotationCertificate)))
  refine BSSOracleReducible.of_homLagrange_3x3_select (binaryStepMat a b S) (starterVec a b) Fs
    x y n query hn hquery hM hs hNoEig hRank hInter fun p => ?_
  by_cases hOk : ok p = true
  · have hp : IsPlaneLabeledReg3Grid p :=
      (isPlaneLabeledReg3GridBool_eq_true_iff p).mp ((Bool.and_eq_true ..).mp hOk).1
    have hTg : guardTags (targetTag :: rest) p.1 = true := ((Bool.and_eq_true ..).mp hOk).2
    obtain ⟨z, hz⟩ := hol3LabeledRaw_poly_unaryTag binSigs unarySigs p.1 targetTag
    refine ⟨z, ?_, fun r k hk => ?_⟩
    · rw [hol3LabeledPlaneTags_of_true hTg, hol3LabeledPlane_of_plane hp]; exact hz x y
    · have hkLe : k ≤ bound p := Nat.le_of_lt hk
      have hU := isValidUnaryGadget_binFinisherGadget hS useM5 r k
      have hp' := isPlaneLabeledReg3Grid_substUnaryTagPlane targetTag hp hU
      have hTg' : guardTags rest
          (substUnaryTagPlane p targetTag (binFinisherGadget S useM5 r k)).1 = true :=
        guardTags_substUnaryTag (U := binFinisherGadget S useM5 r k) hTg
      simp only [query, hOk, ↓reduceIte, finOfNat3_val, Nat.min_eq_left hkLe]
      rw [hol3LabeledPlaneTags_of_true hTg', hol3LabeledPlane_of_plane hp',
        substUnaryTagPlane_fst,
        hol3LabeledRaw_substUnaryTag_binFinisher a b hS hSym useM5 binSigs unarySigs h0
          targetTag hp.1 r k]
      exact hz _ _
  · have hOkF : ok p = false := Bool.eq_false_iff.mpr hOk
    refine ⟨fun _ => 0, ?_, fun r k _ => ?_⟩
    · simp only [zero_mul, Finset.sum_const_zero, hol3LabeledPlaneTags]
      by_cases hTg : guardTags (targetTag :: rest) p.1 = true
      · have hInvalid : ¬ IsPlaneLabeledReg3Grid p := fun hp =>
          hOk (by simp [ok, (isPlaneLabeledReg3GridBool_eq_true_iff p).mpr hp, hTg])
        rw [ite_eq_left hTg, hol3LabeledPlane_of_not_plane hInvalid]
      · rw [ite_eq_right hTg]
    · simp only [query, hOkF, Bool.false_eq_true, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      rw [hol3LabeledPlaneTags, hol3LabeledPlane_of_not_plane not_isPlaneLabeledReg3Grid_invalid]
      simp

end Papers.arxiv_1001_0464
