module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manu Basavaraju, L. Sunil Chandran,
   Deepak Rajendraprasad, and Arunselvan Ramaswamy, "Rainbow Connection Number and Radius",
   arXiv:1011.0620, https://arxiv.org/abs/1011.0620. Original paper copyright (c) 2010
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1011_0620.TarjanBridges
public import Papers.arxiv_1011_0620.BridgeContraction

/-!
# Linear-Time Bridge Contraction and Rainbow-Coloring Extension Algorithms

Linear-time $O(n + m)$ ($O(m)$ on connected graphs) bridge-contraction and rainbow-coloring
extension algorithms from `arXiv:1011.0620` (inside `namespace Papers.arxiv_1011_0620`).

## Main declarations

- `bridgeCompWork`, `bridgeCompRootsLoop`, `addEdgeBuckets`, `BridgeContraction`,
  `contractBridgesAlg`, `contractBridgesAlg_compOf_surjective`, `contractBridgesAlg_compOf_eq_iff`
- `contractedSimpleGraph`, `contractBridgesAlg_represents`, `contractBridgesAlg_iso`,
  `contractBridgesAlg_iso_compOf`, `contractBridgesAlg_isBridgeless`, `contractBridgesAlg_rad_le`,
  `contractBridgesAlg_diam_le`, `contractBridgesAlg_steps_le_of_connected`
- `bridgeChildOfPair`, `bridgeChild`, `assignBridgeIndicesLoop`, `assignBridgeIndices`,
  `liftedColorNat`, `materializeColoring`, `liftedColoringSteps`,
  `liftedColoring_steps_le_of_connected`, `inducedSymEdgeLabeling`, `liftedEdgeLabeling`,
  `liftedEdgeLabeling_isRainbowConnectedColoring`
- `contractBridgesAlg_pathGraph_four`

## Source correspondence
Corresponds to `main.tex` (Section 3.2).
-/

public section

namespace Papers.arxiv_1011_0620

open SimpleGraph

/-! ### 1. Computable Bridge-Component Partition -/

section BridgeComponents

/-- Explicit-worklist traversal exploring one bridge-connected component labeled `k`. -/
@[expose]
def bridgeCompWork {n : ℕ} (A : AdjListGraph n) (tin : Fin n → Option ℕ) (low : Fin n → ℕ)
    (k : ℕ) : ℕ → Fin n → List (Fin n) → List (Fin n) → (Fin n → Option ℕ) → ℕ →
      (Fin n → Option ℕ) × ℕ
  | 0, _, _, _, comp, steps | _ + 1, _, [], [], comp, steps => (comp, steps)
  | fuel + 1, _, [], v :: vs, comp, steps =>
    bridgeCompWork A tin low k fuel v (A.adj v) vs comp (steps + 1)
  | fuel + 1, u, w :: ws, work, comp, steps =>
    if (comp w).isNone && tarjanIsBridge tin low u w then
      bridgeCompWork A tin low k fuel u ws (w :: work)
        (Function.update comp w (some k)) (steps + 1)
    else bridgeCompWork A tin low k fuel u ws work comp (steps + 1)

private def workPot {n : ℕ} (A : AdjListGraph n) (ws work : List (Fin n))
    (comp : Fin n → Option ℕ) : ℕ :=
  ws.length + (work.map fun v ↦ (A.adj v).length + 1).sum +
    ∑ v ∈ Finset.univ.filter (fun v ↦ comp v = none), ((A.adj v).length + 1)

private lemma workPot_update {n : ℕ} (A : AdjListGraph n) (ws work : List (Fin n))
    (comp : Fin n → Option ℕ) {w : Fin n} (hw : comp w = none) (c : ℕ) :
    workPot A ws work (Function.update comp w (some c)) + ((A.adj w).length + 1) =
      workPot A ws work comp := by
  have hf : Finset.univ.filter (fun v ↦ Function.update comp w (some c) v = none) =
      (Finset.univ.filter (fun v ↦ comp v = none)).erase w := by
    ext v; by_cases h : v = w <;> simp [h]
  simp only [workPot, hf]
  rw [← Finset.add_sum_erase (Finset.univ.filter fun v ↦ comp v = none)
    (fun v ↦ (A.adj v).length + 1) (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)]; omega

private lemma bridgeCompWork_uncond {n : ℕ} (A : AdjListGraph n) (tin : Fin n → Option ℕ)
    (low : Fin n → ℕ) (k : ℕ) :
    ∀ (fuel : ℕ) (u : Fin n) (ws work : List (Fin n)) (comp : Fin n → Option ℕ) (steps : ℕ),
      (let res := bridgeCompWork A tin low k fuel u ws work comp steps
       (∀ x, res.1 x = comp x ∨ (comp x = none ∧ res.1 x = some k)) ∧
       res.2 + ∑ v ∈ Finset.univ.filter (fun v ↦ res.1 v = none), ((A.adj v).length + 1) ≤
         steps + workPot A ws work comp)
  | 0, _, _, _, _, _ => ⟨fun _ ↦ .inl rfl, by
    simp only [bridgeCompWork, workPot]; exact Nat.add_le_add_left (Nat.le_add_left _ _) _⟩
  | _ + 1, _, [], [], _, _ => ⟨fun _ ↦ .inl rfl, by
    simp only [bridgeCompWork, workPot, List.length_nil, List.map_nil, List.sum_nil, zero_add]
    exact le_rfl⟩
  | fuel + 1, _, [], v :: vs, comp, steps => by
    dsimp only [bridgeCompWork]
    obtain ⟨g1, g2⟩ := bridgeCompWork_uncond A tin low k fuel v (A.adj v) vs comp (steps + 1)
    exact ⟨g1, by simp only [workPot, List.length_nil, List.map_cons, List.sum_cons] at g2 ⊢; omega⟩
  | fuel + 1, u, w :: ws, work, comp, steps => by
    dsimp only [bridgeCompWork]; by_cases hcond : ((comp w).isNone && tarjanIsBridge tin low u w)
    · simp only [hcond, ↓reduceIte]
      have hcw : comp w = none := by cases h : comp w <;> simp_all
      obtain ⟨g1, g2⟩ := bridgeCompWork_uncond A tin low k fuel u ws (w :: work)
        (Function.update comp w (some k)) (steps + 1)
      have hpot := workPot_update A ws work comp hcw k
      simp only [workPot, List.map_cons, List.sum_cons, List.length_cons] at g2 hpot ⊢
      refine ⟨fun x ↦ ?_, by omega⟩
      by_cases hxw : x = w <;> rcases g1 x with gx | ⟨gn, gk⟩
      · subst hxw; exact .inr ⟨hcw, by simpa using gx⟩
      · subst hxw; simp at gn
      · exact .inl (by simpa [Function.update_of_ne hxw] using gx)
      · rw [Function.update_of_ne hxw] at gn; exact .inr ⟨gn, gk⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨g1, g2⟩ := bridgeCompWork_uncond A tin low k fuel u ws work comp (steps + 1)
      exact ⟨g1, by simp only [workPot, List.length_cons] at g2 ⊢; omega⟩

private lemma bridgeCompWork_correct {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {tin : Fin n → Option ℕ} {low : Fin n → ℕ}
    (hbr : ∀ {u w : Fin n}, G.Adj u w → (tarjanIsBridge tin low u w = true ↔ G.IsBridge s(u, w)))
    (k : ℕ) (r : Fin n) :
    ∀ (fuel : ℕ) (u : Fin n) (ws work : List (Fin n)) (comp : Fin n → Option ℕ) (steps : ℕ),
      (∀ x c, c < k → comp x = some c → ∀ w, (bridgeSubgraph G).Adj x w → comp w = some c) →
      (∀ x c, comp x = some c → c ≤ k) →
      (∀ x, comp x = some k → (bridgeSubgraph G).Reachable r x) →
      comp u = some k → (∀ v ∈ ws, G.Adj u v) → (∀ v ∈ work, comp v = some k) →
      (∀ x, comp x = some k → ∀ w, (bridgeSubgraph G).Adj x w →
        comp w = some k ∨ x ∈ work ∨ (x = u ∧ w ∈ ws)) →
      workPot A ws work comp ≤ fuel →
      let res := bridgeCompWork A tin low k fuel u ws work comp steps
      (∀ x c, c < k + 1 → res.1 x = some c → ∀ w, (bridgeSubgraph G).Adj x w → res.1 w = some c) ∧
      (∀ x, res.1 x = some k → (bridgeSubgraph G).Reachable r x)
  | fuel, u, [], [], comp, steps, hold, _, hreach, _, _, _, hcov, _ => by
    have hnil : bridgeCompWork A tin low k fuel u [] [] comp steps = (comp, steps) := by
      cases fuel <;> rfl
    rw [hnil]; refine ⟨fun x c hc hx w hxw ↦ ?_, hreach⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hck | rfl
    exacts [hold x c hck hx w hxw, (hcov x hx w hxw).elim id fun h ↦
      h.elim (fun hm ↦ (List.not_mem_nil hm).elim) fun ⟨_, hm⟩ ↦ (List.not_mem_nil hm).elim]
  | 0, _, [], _ :: _, _, _, _, _, _, _, _, _, _, hfuel |
    0, _, _ :: _, _, _, _, _, _, _, _, _, _, _, hfuel => by
    simp only [workPot, List.length_cons, List.map_cons, List.sum_cons] at hfuel; omega
  | fuel + 1, _, [], v :: vs, comp, steps, hold, hle, hreach, _, _, hwork, hcov, hfuel => by
    dsimp only [bridgeCompWork]
    refine bridgeCompWork_correct hA hbr k r fuel v (A.adj v) vs comp (steps + 1) hold hle hreach
      (hwork v (List.Mem.head _)) (fun w hw ↦ (hA.mem_adj_iff v w).mp hw)
      (fun w hw ↦ hwork w (List.mem_cons_of_mem _ hw)) (fun x hx w hxw ↦ ?_)
      (by simp only [workPot, List.length_nil, List.map_cons, List.sum_cons] at hfuel ⊢; omega)
    rcases hcov x hx w hxw with hy | hm | ⟨_, hnil⟩
    exacts [.inl hy, (List.mem_cons.mp hm).elim
      (fun e ↦ .inr (.inr ⟨e, (hA.mem_adj_iff _ w).mpr (e ▸ hxw.1)⟩)) (.inr ∘ .inl),
      (List.not_mem_nil hnil).elim]
  | fuel + 1, u, w :: ws, work, comp, steps, hold, hle, hreach, hu, hws, hwork, hcov, hfuel => by
    dsimp only [bridgeCompWork]; have hadj : G.Adj u w := hws w (List.Mem.head _)
    by_cases hcond : ((comp w).isNone && tarjanIsBridge tin low u w) = true
    · simp only [hcond, ↓reduceIte]
      have hcw : comp w = none := by cases h : comp w <;> simp_all
      have htb : tarjanIsBridge tin low u w = true := by simp_all
      let comp₁ := Function.update comp w (some k)
      have hpres : ∀ x c, comp x = some c → comp₁ x = some c := fun x c hx ↦ by
        have hne : x ≠ w := fun e ↦ by simp [e, hcw] at hx
        simp [comp₁, hne, hx]
      have hback : ∀ x c, comp₁ x = some c → x ≠ w → comp x = some c := fun x c hx h ↦ by
        simpa [comp₁, h] using hx
      have hpot := workPot_update A ws work comp hcw k
      simp only [workPot, List.length_cons] at hpot hfuel
      refine bridgeCompWork_correct hA hbr k r fuel u ws (w :: work) comp₁ (steps + 1)
        (fun x c hck hx y hxy ↦ hpres y c (hold x c hck (hback x c hx fun e ↦ by
          simp [comp₁, e] at hx; omega) y hxy))
        (fun x c hx ↦ by
          by_cases h : x = w
          · simp [comp₁, h] at hx; omega
          · exact hle x c (hback x c hx h))
        (fun x hx ↦ by
          by_cases h : x = w
          · subst h; exact (hreach u hu).trans
              ((bridgeSubgraph_adj G).mpr ⟨hadj, (hbr hadj).mp htb⟩).reachable
          · exact hreach x (hback x k hx h))
        (hpres u k hu) (fun v hv ↦ hws v (List.mem_cons_of_mem _ hv))
        (fun v hv ↦ (List.mem_cons.mp hv).elim (fun e ↦ by simp [comp₁, e]) (hpres v k ∘ hwork v))
        (fun x hx y hxy ↦ by
          by_cases h : x = w
          · exact .inr (.inl (h ▸ List.Mem.head _))
          · rcases hcov x (hback x k hx h) y hxy with hy | hm | ⟨rfl, hy⟩
            exacts [.inl (hpres y k hy), .inr (.inl (List.mem_cons_of_mem _ hm)),
              (List.mem_cons.mp hy).elim (fun e ↦ .inl (by simp [comp₁, e]))
                fun hy' ↦ .inr (.inr ⟨rfl, hy'⟩)])
        (by dsimp only [comp₁]; simp only [workPot, List.map_cons, List.sum_cons]; omega)
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      refine bridgeCompWork_correct hA hbr k r fuel u ws work comp (steps + 1) hold hle hreach hu
        (fun v hv ↦ hws v (List.mem_cons_of_mem _ hv)) hwork (fun x hx y hxy ↦ ?_)
        (by simp only [workPot, List.length_cons] at hfuel ⊢; omega)
      rcases hcov x hx y hxy with hy | hm | ⟨rfl, hy⟩
      exacts [.inl hy, .inr (.inl hm), (List.mem_cons.mp hy).elim (fun e ↦ by
        have htb : tarjanIsBridge tin low x y = true := (hbr hxy.1).mpr hxy.2
        cases hcy : comp y with
        | none => exact absurd (by simp [← e, hcy, htb]) hcond
        | some c =>
          rcases Nat.lt_or_eq_of_le (hle y c hcy) with hlt | rfl
          · have hxk := hold y c hlt hcy x hxy.symm; rw [hu, Option.some.injEq] at hxk; omega
          · exact .inl rfl)
        fun hy' ↦ .inr (.inr ⟨rfl, hy'⟩)]

/-- Outer root-scanning loop assigning sequential block IDs `0, ..., numBlocks - 1`. -/
@[expose]
def bridgeCompRootsLoop {n : ℕ} (A : AdjListGraph n) (tin : Fin n → Option ℕ)
    (low : Fin n → ℕ) :
    List (Fin n) → ℕ → (Fin n → Option ℕ) → ℕ → ℕ × (Fin n → Option ℕ) × ℕ
  | [], k, comp, steps => (k, comp, steps)
  | r :: rs, k, comp, steps =>
    match comp r with
    | some _ => bridgeCompRootsLoop A tin low rs k comp (steps + 1)
    | none =>
      let res := bridgeCompWork A tin low k (n + ∑ v : Fin n, (A.adj v).length)
        r (A.adj r) [] (Function.update comp r (some k)) (steps + 1)
      bridgeCompRootsLoop A tin low rs (k + 1) res.1 res.2

private lemma bridgeCompWork_step_inv {n : ℕ} (A : AdjListGraph n) (tin : Fin n → Option ℕ)
    (low : Fin n → ℕ) (k : ℕ) (r : Fin n) (comp : Fin n → Option ℕ) (steps : ℕ)
    (hcr : comp r = none) (hlt : ∀ u c, comp u = some c → c < k) :
    let comp' := Function.update comp r (some k)
    let fuel := n + ∑ v : Fin n, (A.adj v).length
    let res₁ := bridgeCompWork A tin low k fuel r (A.adj r) [] comp' (steps + 1)
    (∀ u c, comp' u = some c → res₁.1 u = some c) ∧
    (∀ u c, res₁.1 u = some c → c < k + 1) ∧ (∀ u c, comp u = some c → res₁.1 u = some c) ∧
    ((∀ c < k, ∃ v, comp v = some c) → ∀ c < k + 1, ∃ v, res₁.1 v = some c) ∧
    (res₁.2 + ∑ v ∈ Finset.univ.filter (fun v ↦ res₁.1 v = none), ((A.adj v).length + 1) ≤
      steps + 1 + ∑ v ∈ Finset.univ.filter (fun v ↦ comp v = none), ((A.adj v).length + 1)) ∧
    workPot A (A.adj r) [] comp' ≤ fuel ∧ (∀ c < k, ∀ x, res₁.1 x = some c → comp x = some c) := by
  let comp' := Function.update comp r (some k)
  let fuel := n + ∑ v : Fin n, (A.adj v).length
  obtain ⟨hun₁, hpot₁⟩ := bridgeCompWork_uncond A tin low k fuel r (A.adj r) [] comp' (steps + 1)
  let res₁ := bridgeCompWork A tin low k fuel r (A.adj r) [] comp' (steps + 1)
  have hpres' : ∀ u c, comp' u = some c → res₁.1 u = some c := fun u c hu ↦
    (hun₁ u).elim (· ▸ hu) fun ⟨hn, _⟩ ↦ by simp [hu] at hn
  have hpres : ∀ u c, comp u = some c → res₁.1 u = some c := fun u c hu ↦
    hpres' u c (by
      have hne : u ≠ r := fun e ↦ by simp [e, hcr] at hu
      simp [comp', hne, hu])
  have hnp := workPot_update A (A.adj r) [] comp hcr k
  simp only [workPot, List.map_nil, List.sum_nil, add_zero] at hpot₁ hnp
  have hsub := Finset.sum_le_sum_of_subset (f := fun v ↦ (A.adj v).length + 1)
    (Finset.filter_subset (fun v ↦ comp v = none) Finset.univ)
  have huniv : ∑ v : Fin n, ((A.adj v).length + 1) = (∑ v : Fin n, (A.adj v).length) + n := by
    simp [Finset.sum_add_distrib]
  refine ⟨hpres', fun u c hu ↦ ?_, hpres, fun hex c hc ↦ ?_,
    by dsimp only [fuel, comp'] at hpot₁; omega,
    by simp only [workPot, List.map_nil, List.sum_nil, add_zero]; omega,
    fun c hc x hx ↦ ?_⟩
  · rcases hun₁ u with h | ⟨_, hk⟩
    · by_cases hur : u = r
      · rw [h] at hu; simp only [comp', hur, Function.update_self, Option.some.injEq] at hu
        omega
      · rw [h] at hu; simp only [comp', Function.update_of_ne hur] at hu
        exact Nat.lt_succ_of_lt (hlt u c hu)
    · rw [hk, Option.some.injEq] at hu; omega
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hck | heq
    · obtain ⟨v, hv⟩ := hex c hck; exact ⟨v, hpres v c hv⟩
    · rw [heq]; exact ⟨r, hpres' r k (by simp [comp'])⟩
  · rcases hun₁ x with h | ⟨_, hk⟩
    · by_cases hxr : x = r
      · rw [h] at hx; simp only [comp', hxr, Function.update_self, Option.some.injEq] at hx
        omega
      · simpa [comp', hxr] using h.symm.trans hx
    · rw [hk, Option.some.injEq] at hx; omega

/-- Soundness and linear-time potential bound for `bridgeCompRootsLoop`. -/
lemma bridgeCompRootsLoop_uncond {n : ℕ} (A : AdjListGraph n) (tin : Fin n → Option ℕ)
    (low : Fin n → ℕ) :
    ∀ (roots : List (Fin n)) (k : ℕ) (comp : Fin n → Option ℕ) (steps : ℕ),
      (∀ u c, comp u = some c → c < k) → (∀ c < k, ∃ r, comp r = some c) →
      let res := bridgeCompRootsLoop A tin low roots k comp steps
      k ≤ res.1 ∧ (roots ≠ [] → 0 < res.1) ∧
      (∀ u c, comp u = some c → res.2.1 u = some c) ∧
      (∀ u c, res.2.1 u = some c → c < res.1) ∧
      (∀ r ∈ roots, (res.2.1 r).isSome) ∧ (∀ c < res.1, ∃ r, res.2.1 r = some c) ∧
      res.2.2 + ∑ v ∈ Finset.univ.filter (fun v ↦ res.2.1 v = none), ((A.adj v).length + 1) ≤
        steps + roots.length +
          ∑ v ∈ Finset.univ.filter (fun v ↦ comp v = none), ((A.adj v).length + 1)
  | [], _, _, _, hlt, hex => by
    simp only [bridgeCompRootsLoop, ne_eq, not_true_eq_false, List.not_mem_nil, List.length_nil,
      add_zero]
    exact ⟨le_rfl, False.elim, fun _ _ h ↦ h, hlt, fun _ hc ↦ False.elim hc, hex, le_rfl⟩
  | r :: rs, k, comp, steps, hlt, hex => by
    dsimp only [bridgeCompRootsLoop]
    cases hcr : comp r with
    | some c₀ =>
      have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (hlt r c₀ hcr)
      obtain ⟨hk, _, hpres, hlt', hvis, hex', hpot⟩ :=
        bridgeCompRootsLoop_uncond A tin low rs k comp (steps + 1) hlt hex
      refine ⟨hk, fun _ ↦ lt_of_lt_of_le hkpos hk, hpres, hlt', fun x hx ↦
        (List.mem_cons.mp hx).elim (fun e ↦ by rw [e]; simp [hpres r c₀ hcr]) (hvis x),
        hex', by simp only [List.length_cons] at hpot ⊢; omega⟩
    | none =>
      obtain ⟨hpres', hlt₁, hpres₁, hex₁, hpot₁, _, _⟩ :=
        bridgeCompWork_step_inv A tin low k r comp steps hcr hlt
      let res₁ := bridgeCompWork A tin low k (n + ∑ v : Fin n, (A.adj v).length)
        r (A.adj r) [] (Function.update comp r (some k)) (steps + 1)
      obtain ⟨hk, _, hpres₂, hlt₂, hvis, hex₂, hpot₂⟩ :=
        bridgeCompRootsLoop_uncond A tin low rs (k + 1) res₁.1 res₁.2 hlt₁ (hex₁ hex)
      dsimp only [res₁] at hk hpres₂ hlt₂ hvis hex₂ hpot₁ hpot₂
      refine ⟨(Nat.le_succ k).trans hk, fun _ ↦ lt_of_lt_of_le (Nat.succ_pos k) hk,
        fun u c hu ↦ hpres₂ u c (hpres₁ u c hu), hlt₂, fun x hx ↦
        (List.mem_cons.mp hx).elim (fun e ↦ by rw [e, hpres₂ r k (hpres' r k (by simp))]; rfl)
          (hvis x), hex₂, by simp only [List.length_cons] at hpot₂ ⊢; omega⟩

private lemma bridgeCompRootsLoop_correct {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {tin : Fin n → Option ℕ} {low : Fin n → ℕ}
    (hbr : ∀ {u w : Fin n}, G.Adj u w → (tarjanIsBridge tin low u w = true ↔ G.IsBridge s(u, w))) :
    ∀ (roots : List (Fin n)) (k : ℕ) (comp : Fin n → Option ℕ) (steps : ℕ),
      (∀ u c, comp u = some c → c < k) →
      (∀ u c, comp u = some c → ∀ w, (bridgeSubgraph G).Adj u w → comp w = some c) →
      (∀ u v c, comp u = some c → comp v = some c → (bridgeSubgraph G).Reachable u v) →
      let res := bridgeCompRootsLoop A tin low roots k comp steps
      (∀ u c, res.2.1 u = some c → ∀ w, (bridgeSubgraph G).Adj u w → res.2.1 w = some c) ∧
      (∀ u v c, res.2.1 u = some c → res.2.1 v = some c → (bridgeSubgraph G).Reachable u v)
  | [], _, _, _, _, hcl, hsame => ⟨hcl, hsame⟩
  | r :: rs, k, comp, steps, hlt, hcl, hsame => by
    dsimp only [bridgeCompRootsLoop]
    cases hcr : comp r with
    | some _ => exact bridgeCompRootsLoop_correct hA hbr rs k comp (steps + 1) hlt hcl hsame
    | none =>
      let comp' := Function.update comp r (some k)
      let fuel := n + ∑ v : Fin n, (A.adj v).length
      obtain ⟨_, hlt₁, _, _, _, hfuel', hback⟩ :=
        bridgeCompWork_step_inv A tin low k r comp steps hcr hlt
      obtain ⟨hcl₁, hreach₁⟩ :=
        bridgeCompWork_correct hA hbr k r fuel r (A.adj r) [] comp' (steps + 1)
        (fun u c _ hu w huw ↦ by
          have hur : u ≠ r := fun e ↦ by simp [comp', e] at hu; omega
          have hw₀ := hcl u c (by simpa [comp', hur] using hu) w huw
          have hwr : w ≠ r := fun e ↦ by simp [e, hcr] at hw₀
          simp [comp', hwr, hw₀])
        (fun u c hu ↦ by
          by_cases h : u = r
          · subst h; simp only [comp', Function.update_self, Option.some.injEq] at hu; omega
          · dsimp only [comp'] at hu; rw [Function.update_of_ne h] at hu; exact (hlt u c hu).le)
        (fun u hu ↦ by
          by_cases h : u = r
          · subst h; exact .refl _
          · dsimp only [comp'] at hu; rw [Function.update_of_ne h] at hu
            exact absurd (hlt u k hu) (by omega))
        (by simp [comp']) (fun v hv ↦ (hA.mem_adj_iff r v).mp hv)
        (fun _ h ↦ (List.not_mem_nil h).elim) (fun x hx w hxw ↦ by
          have hxr : x = r := by
            by_contra h; dsimp only [comp'] at hx; rw [Function.update_of_ne h] at hx
            exact absurd (hlt x k hx) (by omega)
          exact .inr (.inr ⟨hxr, (hA.mem_adj_iff r w).mpr (hxr ▸ hxw.1)⟩)) hfuel'
      let res₁ := bridgeCompWork A tin low k fuel r (A.adj r) [] comp' (steps + 1)
      refine bridgeCompRootsLoop_correct hA hbr rs (k + 1) res₁.1 res₁.2 hlt₁
        (fun u c hu ↦ hcl₁ u c (hlt₁ u c hu) hu) fun u v c hu hv ↦ ?_
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (hlt₁ u c hu)) with hck | rfl
      exacts [hsame u v c (hback c hck u hu) (hback c hck v hv),
        (hreach₁ u hu).symm.trans (hreach₁ v hv)]

end BridgeComponents

/-! ### 2. Bucketed Contracted Adjacency List and Graph Isomorphism -/

section ContractedGraph

private lemma vec_set_get {α : Type*} {m : ℕ} (v : Vector α m) (i j : Fin m) (x : α) :
    (v.set i.1 x i.2)[j.1] = if j = i then x else v[j.1] := by
  by_cases h : j = i
  · subst h; simp [Vector.getElem_set_self]
  · simp [h, Vector.getElem_set_ne i.2 j.2 (fun h' ↦ h (Fin.ext h'.symm))]

/-- Scan directed edges `(u, v)`, appending `compOf v` to bucket `compOf u` when distinct. -/
@[expose]
def addEdgeBuckets {n numBlocks : ℕ} (compOf : Fin n → Fin numBlocks) :
    List (Fin n × Fin n) → Vector (List (Fin numBlocks)) numBlocks → ℕ →
      Vector (List (Fin numBlocks)) numBlocks × ℕ
  | [], buckets, steps => (buckets, steps)
  | (u, v) :: es, buckets, steps =>
    let cu := compOf u; let cv := compOf v
    let buckets' := if cu = cv then buckets else buckets.set cu.1 (cv :: buckets[cu.1]) cu.2
    addEdgeBuckets compOf es buckets' (steps + 1)

private lemma addEdgeBuckets_spec {n numBlocks : ℕ} (compOf : Fin n → Fin numBlocks) :
    ∀ (es : List (Fin n × Fin n)) (buckets : Vector (List (Fin numBlocks)) numBlocks) (steps : ℕ),
      let res := addEdgeBuckets compOf es buckets steps
      res.2 = steps + es.length ∧
      (∀ c d : Fin numBlocks, d ∈ res.1[c.1] ↔
        d ∈ buckets[c.1] ∨ ∃ p ∈ es, compOf p.1 = c ∧ compOf p.2 = d ∧ c ≠ d) ∧
      ∑ c : Fin numBlocks, (res.1[c.1]).length ≤
        (∑ c : Fin numBlocks, (buckets[c.1]).length) + es.length ∧
      (es.Nodup →
        (∀ p₁ ∈ es, ∀ p₂ ∈ es, compOf p₁.1 = compOf p₂.1 → compOf p₁.2 = compOf p₂.2 →
          compOf p₁.1 ≠ compOf p₁.2 → p₁ = p₂) →
        (∀ c : Fin numBlocks, (buckets[c.1]).Nodup) →
        (∀ p ∈ es, compOf p.1 ≠ compOf p.2 → compOf p.2 ∉ buckets[(compOf p.1).1]) →
        ∀ c : Fin numBlocks, (res.1[c.1]).Nodup)
  | [], _, _ => by simp [addEdgeBuckets]
  | (u, v) :: es, buckets, steps => by
    dsimp only [addEdgeBuckets]
    let buckets₁ := if compOf u = compOf v then buckets
      else buckets.set (compOf u).1 (compOf v :: buckets[(compOf u).1]) (compOf u).2
    obtain ⟨hst, hmem, hsum, hnd⟩ := addEdgeBuckets_spec compOf es buckets₁ (steps + 1)
    have hget : ∀ c : Fin numBlocks, buckets₁[c.1] =
        if compOf u ≠ compOf v ∧ c = compOf u then compOf v :: buckets[c.1] else buckets[c.1] :=
      fun c ↦ by by_cases heq : compOf u = compOf v <;> by_cases hc : c = compOf u <;>
        simp [buckets₁, heq, hc, vec_set_get]
    have hsum₁ : ∑ c : Fin numBlocks, (buckets₁[c.1]).length ≤
        (∑ c : Fin numBlocks, (buckets[c.1]).length) + 1 := by
      have hlen : ∀ c : Fin numBlocks, (buckets₁[c.1]).length ≤
          (buckets[c.1]).length + if c = compOf u then 1 else 0 := fun c ↦ by
        rw [hget c]; by_cases heq : compOf u = compOf v <;> by_cases hc : c = compOf u <;>
          simp [heq, hc]
      exact (Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦ hlen c).trans_eq
        (by simp [Finset.sum_add_distrib])
    dsimp only [buckets₁] at hst hsum hsum₁
    refine ⟨by simp only [List.length_cons]; omega, fun c d ↦ ?_,
      by simp only [List.length_cons]; omega, fun hnd_es huniq hb hfresh c ↦ ?_⟩
    · rw [hmem c d, hget c]; by_cases hif : compOf u ≠ compOf v ∧ c = compOf u
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hif h), List.mem_cons]; constructor
        · rintro ((rfl | hd) | ⟨p, hp, hcp⟩)
          exacts [.inr ⟨(u, v), List.Mem.head _, hif.2.symm, rfl, hif.2 ▸ hif.1⟩, .inl hd,
            .inr ⟨p, List.mem_cons_of_mem _ hp, hcp⟩]
        · rintro (hd | ⟨p, hp, hcu, hdv, hne⟩)
          · exact .inl (.inr hd)
          · rcases List.mem_cons.mp hp with rfl | hp'
            exacts [.inl (.inl hdv.symm), .inr ⟨p, hp', hcu, hdv, hne⟩]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hif)]; constructor
        · exact Or.imp_right fun ⟨p, hp, hcp⟩ ↦ ⟨p, List.mem_cons_of_mem _ hp, hcp⟩
        · rintro (hd | ⟨p, hp, hcu, hdv, hne⟩)
          · exact .inl hd
          · rcases List.mem_cons.mp hp with rfl | hp'
            · exact (hif ⟨fun e ↦ hne (hcu.symm.trans (e.trans hdv)), hcu.symm⟩).elim
            · exact .inr ⟨p, hp', hcu, hdv, hne⟩
    · rcases List.nodup_cons.mp hnd_es with ⟨hpnot, hes_nd⟩
      refine hnd hes_nd (fun p₁ h₁ p₂ h₂ ↦
          huniq p₁ (List.mem_cons_of_mem _ h₁) p₂ (List.mem_cons_of_mem _ h₂))
        (fun c' ↦ ?_) (fun p hp hne hm ↦ ?_) c
      · rw [hget c']; split_ifs with h
        exacts [List.nodup_cons.mpr ⟨h.2 ▸ hfresh (u, v) (List.Mem.head _) h.1, hb c'⟩, hb c']
      · rw [hget (compOf p.1)] at hm; split_ifs at hm with h
        · rcases List.mem_cons.mp hm with hvv | hm'
          · exact hpnot ((huniq (u, v) (List.Mem.head _) p (List.mem_cons_of_mem _ hp)
              h.2.symm hvv.symm h.1).symm ▸ hp)
          · exact hfresh p (List.mem_cons_of_mem _ hp) hne hm'
        · exact hfresh p (List.mem_cons_of_mem _ hp) hne hm

/-- Computable output of linear-time bridge contraction on `A : AdjListGraph n`. -/
structure BridgeContraction (n : ℕ) where
  /-- Number of bridge-connected components (`BridgeBlock`s). -/
  numBlocks : ℕ
  /-- Component index assigned to each original vertex `v : Fin n`. -/
  compOf : Fin n → Fin numBlocks
  /-- Adjacency-list representation of the contracted simple graph on `Fin numBlocks`. -/
  graph : AdjListGraph numBlocks
  /-- Tarjan DFS discovery times. -/
  tin : Fin n → Option ℕ
  /-- Tarjan DFS low-link values. -/
  low : Fin n → ℕ
  /-- Duplicate-free list of discovered bridge edges. -/
  bridges : List (Sym2 (Fin n))
  /-- Total explicit step count for Tarjan DFS, partition, and edge bucketing. -/
  steps : ℕ

/-- Computable $O(n + m)$ bridge-contraction algorithm on `A : AdjListGraph n`. -/
@[expose]
def contractBridgesAlg {n : ℕ} (A : AdjListGraph n) : BridgeContraction n :=
  let tst := tarjanState A
  let part := bridgeCompRootsLoop A tst.1 tst.2.1 (List.finRange n) 0 (fun _ ↦ none) 0
  let compOf : Fin n → Fin part.1 := fun u ↦
    have hpos : 0 < part.1 := (bridgeCompRootsLoop_uncond A tst.1 tst.2.1 (List.finRange n) 0
      (fun _ ↦ none) 0 (fun _ _ h ↦ by simp at h) (fun _ hc ↦ (Nat.not_lt_zero _ hc).elim)).2.1
      (by rw [ne_eq, List.finRange_eq_nil_iff]; exact u.pos.ne')
    if h : (part.2.1 u).getD 0 < part.1 then ⟨(part.2.1 u).getD 0, h⟩ else ⟨0, hpos⟩
  let buck := addEdgeBuckets compOf ((List.finRange n).flatMap fun u ↦ (A.adj u).map (u, ·))
    (Vector.replicate part.1 []) 0
  ⟨part.1, compOf, ⟨fun c ↦ buck.1[c.1]⟩, tst.1, tst.2.1, tst.2.2.1,
    tst.2.2.2 + part.2.2 + buck.2⟩

/-- Definitional expansion of `contractBridgesAlg`. -/
lemma contractBridgesAlg_def {n : ℕ} (A : AdjListGraph n) :
    contractBridgesAlg A =
      let tst := tarjanState A
      let part := bridgeCompRootsLoop A tst.1 tst.2.1 (List.finRange n) 0 (fun _ ↦ none) 0
      let compOf : Fin n → Fin part.1 := fun u ↦
        have hpos : 0 < part.1 := (bridgeCompRootsLoop_uncond A tst.1 tst.2.1 (List.finRange n) 0
          (fun _ ↦ none) 0 (fun _ _ h ↦ by simp at h)
          (fun _ hc ↦ (Nat.not_lt_zero _ hc).elim)).2.1
          (by rw [ne_eq, List.finRange_eq_nil_iff]; exact u.pos.ne')
        if h : (part.2.1 u).getD 0 < part.1 then ⟨(part.2.1 u).getD 0, h⟩ else ⟨0, hpos⟩
      let buck := addEdgeBuckets compOf ((List.finRange n).flatMap fun u ↦ (A.adj u).map (u, ·))
        (Vector.replicate part.1 []) 0
      ⟨part.1, compOf, ⟨fun c ↦ buck.1[c.1]⟩, tst.1, tst.2.1, tst.2.2.1,
        tst.2.2.2 + part.2.2 + buck.2⟩ := rfl

private lemma rootsPart_inv {n : ℕ} (A : AdjListGraph n) :
    let res := bridgeCompRootsLoop A (tarjanState A).1 (tarjanState A).2.1
      (List.finRange n) 0 (fun _ ↦ none) 0
    (∀ u c, res.2.1 u = some c → c < res.1) ∧ (∀ r, (res.2.1 r).isSome) ∧
    (∀ c < res.1, ∃ r, res.2.1 r = some c) ∧
    res.2.2 ≤ 2 * n + ∑ v : Fin n, (A.adj v).length := by
  have h := bridgeCompRootsLoop_uncond A (tarjanState A).1 (tarjanState A).2.1
    (List.finRange n) 0 (fun _ ↦ none) 0 (fun _ _ s ↦ by simp at s)
    (fun _ hc ↦ (Nat.not_lt_zero _ hc).elim)
  dsimp only at h
  refine ⟨h.2.2.2.1, fun r ↦ h.2.2.2.2.1 r (List.mem_finRange r), h.2.2.2.2.2.1, ?_⟩
  have hpot := h.2.2.2.2.2.2
  simp only [zero_add, List.length_finRange, Finset.filter_true, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hpot
  omega

private lemma comp_of_compOf_eq {n : ℕ} (A : AdjListGraph n) (u : Fin n) :
    (bridgeCompRootsLoop A (tarjanState A).1 (tarjanState A).2.1 (List.finRange n) 0
      (fun _ ↦ none) 0).2.1 u = some ((contractBridgesAlg A).compOf u).1 := by
  have hinv := rootsPart_inv A
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hinv.2.1 u)
  have hlt := hinv.1 u c hc; rw [contractBridgesAlg_def]; dsimp only; simp [hc, hlt]

/-- `(contractBridgesAlg A).compOf` is surjective onto `Fin (contractBridgesAlg A).numBlocks`. -/
theorem contractBridgesAlg_compOf_surjective {n : ℕ} (A : AdjListGraph n) :
    Function.Surjective (contractBridgesAlg A).compOf := fun c ↦ by
  obtain ⟨r, hr⟩ := (rootsPart_inv A).2.2.1 c.1 c.2
  have hce := comp_of_compOf_eq A r; rw [hr, Option.some.injEq] at hce
  exact ⟨r, Fin.ext hce.symm⟩

/-- Two vertices receive the same block ID iff they lie in the same `BridgeBlock` of `G`. -/
theorem contractBridgesAlg_compOf_eq_iff {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (u v : Fin n) :
    (contractBridgesAlg A).compOf u = (contractBridgesAlg A).compOf v ↔
      bridgeBlockProj G u = bridgeBlockProj G v := by
  have hcor := bridgeCompRootsLoop_correct hA (fun hadj ↦ tarjanIsBridge_eq_true_iff hA hadj)
    (List.finRange n) 0 (fun _ ↦ none) 0
    (fun _ _ h ↦ by simp at h) (fun _ _ h ↦ by simp at h) (fun _ _ _ h ↦ by simp at h)
  have hu := comp_of_compOf_eq A u; have hv := comp_of_compOf_eq A v
  rw [bridgeBlockProj_eq_iff]
  refine ⟨fun heq ↦ hcor.2 u v ((contractBridgesAlg A).compOf v).1 (heq ▸ hu) hv, fun ⟨p⟩ ↦ ?_⟩
  have hwalk : ∀ {x y : Fin n}, (bridgeSubgraph G).Walk x y →
      (bridgeCompRootsLoop A (tarjanState A).1 (tarjanState A).2.1 (List.finRange n) 0
        (fun _ ↦ none) 0).2.1 x = some ((contractBridgesAlg A).compOf u).1 →
      (bridgeCompRootsLoop A (tarjanState A).1 (tarjanState A).2.1 (List.finRange n) 0
        (fun _ ↦ none) 0).2.1 y = some ((contractBridgesAlg A).compOf u).1 := fun q ↦ by
    induction q with
    | nil => exact id | @cons a b _ hab _ ih => exact fun ha ↦ ih (hcor.1 a _ ha b hab)
  have hcv := hwalk p hu; rw [hv, Option.some.injEq] at hcv; exact Fin.ext hcv.symm

/-- The canonical simple graph on `Fin numBlocks` induced by block projection `compOf`. -/
@[expose] def contractedSimpleGraph {n numBlocks : ℕ}
    (compOf : Fin n → Fin numBlocks) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin numBlocks) where
  Adj c₁ c₂ := c₁ ≠ c₂ ∧ ∃ u v : Fin n, compOf u = c₁ ∧ compOf v = c₂ ∧ G.Adj u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨u, v, hu, hv, huv⟩ := h.2; ⟨v, u, hv, hu, huv.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional adjacency characterization of `contractedSimpleGraph`. -/
@[simp] lemma contractedSimpleGraph_adj {n numBlocks : ℕ}
    (compOf : Fin n → Fin numBlocks) (G : SimpleGraph (Fin n)) (c₁ c₂ : Fin numBlocks) :
    (contractedSimpleGraph compOf G).Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ∃ u v : Fin n, compOf u = c₁ ∧ compOf v = c₂ ∧ G.Adj u v := Iff.rfl

/-- `(contractBridgesAlg A).graph` represents the contracted simple graph. -/
theorem contractBridgesAlg_represents {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) :
    (contractBridgesAlg A).graph.Represents
      (contractedSimpleGraph (contractBridgesAlg A).compOf G) := by
  let res := contractBridgesAlg A
  let edges := (List.finRange n).flatMap fun u ↦ (A.adj u).map (u, ·)
  have hed : ∀ p : Fin n × Fin n, p ∈ edges ↔ G.Adj p.1 p.2 := fun ⟨_, _⟩ ↦ by
    simp [edges, hA.mem_adj_iff]
  have hedges_nd : edges.Nodup := List.nodup_flatMap.mpr
    ⟨fun u _ ↦ (hA.nodup u).map fun _ _ h ↦ (Prod.ext_iff.mp h).2,
     (List.nodup_finRange n).imp fun {_ _} hne ↦ List.disjoint_left.mpr fun _ h₁ h₂ ↦ by
       rw [List.mem_map] at h₁ h₂; obtain ⟨_, _, rfl⟩ := h₁; obtain ⟨_, _, heq⟩ := h₂
       exact hne (Prod.ext_iff.mp heq).1.symm⟩
  have huniq : ∀ p₁ ∈ edges, ∀ p₂ ∈ edges, res.compOf p₁.1 = res.compOf p₂.1 →
      res.compOf p₁.2 = res.compOf p₂.2 → res.compOf p₁.1 ≠ res.compOf p₁.2 → p₁ = p₂ := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hu hv hne
    dsimp only [res] at hu hv hne; rw [contractBridgesAlg_compOf_eq_iff hA] at hu hv
    rw [ne_eq, contractBridgesAlg_compOf_eq_iff hA] at hne
    obtain ⟨rfl, rfl⟩ := unique_edge_between_bridgeBlocks hne rfl hu.symm rfl hv.symm
      ((hed _).mp h₁) ((hed _).mp h₂); rfl
  obtain ⟨_, hsp_mem, _, hnd⟩ :=
    addEdgeBuckets_spec res.compOf edges (Vector.replicate res.numBlocks []) 0
  have hnd' := hnd hedges_nd huniq (fun _ ↦ by simp [Vector.getElem_replicate])
    (fun _ _ _ ↦ by simp [Vector.getElem_replicate])
  intro c; refine ⟨by simpa [res, contractBridgesAlg, edges] using hnd' c, fun d ↦ ?_⟩
  have hmem := hsp_mem c d; simp only [Vector.getElem_replicate, List.not_mem_nil, false_or] at hmem
  change d ∈ (addEdgeBuckets res.compOf edges (Vector.replicate res.numBlocks []) 0).1[c.1] ↔ _
  rw [hmem]
  exact ⟨fun ⟨p, hp, hcu, hdv, hne⟩ ↦ ⟨hne, p.1, p.2, hcu, hdv, (hed p).mp hp⟩,
    fun ⟨hne, u, v, hcu, hdv, huv⟩ ↦ ⟨(u, v), (hed (u, v)).mpr huv, hcu, hdv, hne⟩⟩

/-- Explicit graph isomorphism from the computably contracted graph to `contractBridges G`. -/
noncomputable def contractBridgesAlg_iso {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) :
    contractedSimpleGraph (contractBridgesAlg A).compOf G ≃g contractBridges G where
  toFun c := bridgeBlockProj G (Function.surjInv (contractBridgesAlg_compOf_surjective A) c)
  invFun := BridgeBlock.lift G (contractBridgesAlg A).compOf fun u v huv ↦
    (contractBridgesAlg_compOf_eq_iff hA u v).mpr ((bridgeBlockProj_eq_iff G).mpr huv.reachable)
  left_inv c := by simp [Function.surjInv_eq (contractBridgesAlg_compOf_surjective A)]
  right_inv B := by
    induction B using BridgeBlock.ind with
    | _ u =>
      simpa [BridgeBlock.lift_proj] using (contractBridgesAlg_compOf_eq_iff hA _ _).mp
        (Function.surjInv_eq (contractBridgesAlg_compOf_surjective A) _)
  map_rel_iff' {c₁ c₂} := by
    have hs := Function.surjInv_eq (contractBridgesAlg_compOf_surjective A)
    have hcomp_eq : ∀ u, bridgeBlockProj G (Function.surjInv
        (contractBridgesAlg_compOf_surjective A) ((contractBridgesAlg A).compOf u)) =
        bridgeBlockProj G u := fun u ↦ (contractBridgesAlg_compOf_eq_iff hA _ _).mp (hs _)
    simp only [Equiv.coe_fn_mk, contractBridges_adj, contractedSimpleGraph_adj]
    exact ⟨fun ⟨hne, u, v, hu, hv, huv⟩ ↦ ⟨fun h ↦ hne (by rw [h]), u, v,
      by simpa [hs] using (contractBridgesAlg_compOf_eq_iff hA u _).mpr hu,
      by simpa [hs] using (contractBridgesAlg_compOf_eq_iff hA v _).mpr hv, huv⟩,
      fun ⟨hne, u, v, hu, hv, huv⟩ ↦
        ⟨fun h ↦ hne (by simpa [hs] using (contractBridgesAlg_compOf_eq_iff hA _ _).mpr h),
          u, v, by rw [← hu, hcomp_eq], by rw [← hv, hcomp_eq], huv⟩⟩

/-- `contractBridgesAlg_iso` intertwines `(contractBridgesAlg A).compOf` and `bridgeBlockProj G`. -/
theorem contractBridgesAlg_iso_compOf {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (u : Fin n) :
    contractBridgesAlg_iso hA ((contractBridgesAlg A).compOf u) = bridgeBlockProj G u :=
  (contractBridgesAlg_compOf_eq_iff hA _ _).mp
    (Function.surjInv_eq (contractBridgesAlg_compOf_surjective A) _)

/-- On a connected graph, the computably contracted graph is bridgeless. -/
theorem contractBridgesAlg_isBridgeless {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (hA : A.Represents G) :
    IsBridgeless (contractedSimpleGraph (contractBridgesAlg A).compOf G) :=
  (isBridgeless_iff_of_iso (contractBridgesAlg_iso hA)).mpr (isBridgeless_contractBridges hG)

/-- On a connected graph, the computably contracted graph has radius at most `G.radius.toNat`. -/
theorem contractBridgesAlg_rad_le {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (hA : A.Represents G) :
    (contractedSimpleGraph (contractBridgesAlg A).compOf G).radius.toNat ≤ G.radius.toNat := by
  rw [← (contractBridgesAlg_iso hA).toNat_radius_eq]
  exact rad_contractBridges_le hG

/-- On a connected graph, the computably contracted graph has diameter at most `G.diam`. -/
theorem contractBridgesAlg_diam_le {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (hA : A.Represents G) :
    (contractedSimpleGraph (contractBridgesAlg A).compOf G).diam ≤ G.diam := by
  let e := contractBridgesAlg_iso hA
  have hed : (contractedSimpleGraph (contractBridgesAlg A).compOf G).ediam =
      (contractBridges G).ediam := by
    simp only [SimpleGraph.ediam_def]; rw [← (Equiv.prodCongr e.toEquiv e.toEquiv).iSup_comp]
    exact iSup_congr fun p ↦ (e.edist_eq p.1 p.2).symm
  rw [SimpleGraph.diam, hed]; exact diam_contractBridges_le hG

/-- The contracted block count satisfies `numBlocks ≤ n`. -/
theorem contractBridgesAlg_numBlocks_le {n : ℕ} (A : AdjListGraph n) :
    (contractBridgesAlg A).numBlocks ≤ n := by
  simpa using Fintype.card_le_of_surjective _ (contractBridgesAlg_compOf_surjective A)

/-- On a nonempty vertex set (`1 ≤ n`), `1 ≤ numBlocks`. -/
theorem contractBridgesAlg_one_le_numBlocks {n : ℕ} (A : AdjListGraph n) (hn : 1 ≤ n) :
    1 ≤ (contractBridgesAlg A).numBlocks := ((contractBridgesAlg A).compOf ⟨0, hn⟩).pos

private lemma sum_adj_eq_flatMap_length {n : ℕ} (A : AdjListGraph n) :
    ((List.finRange n).flatMap fun u ↦ (A.adj u).map (u, ·)).length =
      ∑ v : Fin n, (A.adj v).length := by
  rw [List.length_flatMap, Fin.univ_def]; simp [Finset.sum, Multiset.map_coe]

/-- The total adjacency-list length does not increase under contraction. -/
theorem contractBridgesAlg_sum_adj_le {n : ℕ} (A : AdjListGraph n) :
    ∑ c : Fin (contractBridgesAlg A).numBlocks, ((contractBridgesAlg A).graph.adj c).length ≤
      ∑ v : Fin n, (A.adj v).length := by
  have hle := (addEdgeBuckets_spec (contractBridgesAlg A).compOf
    ((List.finRange n).flatMap fun u ↦ (A.adj u).map (u, ·))
    (Vector.replicate (contractBridgesAlg A).numBlocks []) 0).2.2.1
  simp only [Vector.getElem_replicate, List.length_nil, Finset.sum_const_zero, zero_add,
    sum_adj_eq_flatMap_length] at hle
  simpa [contractBridgesAlg] using hle

/-- General linear step-count bound: `steps ≤ 3 * (n + ∑ v, (A.adj v).length)`. -/
theorem contractBridgesAlg_steps_le {n : ℕ} (A : AdjListGraph n) :
    (contractBridgesAlg A).steps ≤ 3 * (n + ∑ v : Fin n, (A.adj v).length) := by
  rw [contractBridgesAlg_def]; dsimp only
  have h1 : (tarjanState A).2.2.2 ≤ n + ∑ v : Fin n, (A.adj v).length := by
    simpa [tarjanState_def, tarjanBridges_def] using tarjanBridges_steps_le A
  have h2 := (rootsPart_inv A).2.2.2
  rw [(addEdgeBuckets_spec _ _ _ _).1, zero_add, sum_adj_eq_flatMap_length]; omega

private lemma sum_adj_length_ge_of_connected {n : ℕ} {A : AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hG : G.Connected) (hA : A.Represents G) (hn : 2 ≤ n) :
    n ≤ ∑ v : Fin n, (A.adj v).length := by
  have hdeg : ∀ v : Fin n, 1 ≤ (A.adj v).length := fun v ↦ by
    obtain ⟨w, hw⟩ : ∃ w : Fin n, w ≠ v := by
      by_cases hv : v.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hv] at h⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ hv (by simpa [Fin.ext_iff] using h.symm)⟩
    obtain ⟨p⟩ := hG v w
    exact List.length_pos_iff.mpr (List.ne_nil_of_mem
      ((hA.mem_adj_iff v p.snd).mpr (p.adj_snd (p.not_nil_of_ne hw.symm))))
  simpa using Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hdeg v

/-- Linear $O(m)$ step-count bound when `G` is connected. -/
theorem contractBridgesAlg_steps_le_of_connected {n : ℕ} {A : AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hG : G.Connected) (hA : A.Represents G) :
    (contractBridgesAlg A).steps ≤ 6 * ∑ v : Fin n, (A.adj v).length + 3 := by
  have hbase := contractBridgesAlg_steps_le A; obtain ⟨v₀⟩ := hG.nonempty; have := v₀.pos
  by_cases hn1 : n = 1; · subst hn1; omega
  · have := sum_adj_length_ge_of_connected hG hA (by omega); omega

end ContractedGraph

/-! ### 3. Computable Linear-Time Rainbow-Coloring Lift -/

section ColoringLift

/-- Select the later-discovered tree-bridge child endpoint if `tin u ≠ tin v`. -/
@[expose]
def bridgeChildOfPair {n : ℕ} (tin : Fin n → Option ℕ) (u v : Fin n) : Option (Fin n) :=
  let tu := (tin u).getD 0; let tv := (tin v).getD 0
  if tu < tv then some v else if tv < tu then some u else none

lemma bridgeChildOfPair_symm {n : ℕ} (tin : Fin n → Option ℕ) (u v : Fin n) :
    bridgeChildOfPair tin u v = bridgeChildOfPair tin v u := by
  dsimp only [bridgeChildOfPair]; split_ifs <;> first | rfl | omega

/-- Symmetric lift of `bridgeChildOfPair` to unordered pairs `Sym2 (Fin n)`. -/
@[expose]
def bridgeChild {n : ℕ} (tin : Fin n → Option ℕ) : Sym2 (Fin n) → Option (Fin n) :=
  Sym2.lift ⟨bridgeChildOfPair tin, bridgeChildOfPair_symm tin⟩

/-- Assign consecutive fresh indices `0 .. b - 1` to bridge-child vertices in `O(b)` steps. -/
@[expose]
def assignBridgeIndicesLoop {n : ℕ} (tin : Fin n → Option ℕ) :
    List (Sym2 (Fin n)) → ℕ → Vector (Option ℕ) n → ℕ → Vector (Option ℕ) n × ℕ × ℕ
  | [], idx, childIdx, steps => (childIdx, idx, steps)
  | e :: es, idx, childIdx, steps =>
    match bridgeChild tin e with
    | none => assignBridgeIndicesLoop tin es idx childIdx (steps + 1)
    | some c =>
      assignBridgeIndicesLoop tin es (idx + 1) (childIdx.set c.1 (some idx) c.2) (steps + 1)

/-- Assign fresh indices `0 .. b - 1` to every bridge edge in `bridges`. -/
@[expose]
def assignBridgeIndices {n : ℕ} (tin : Fin n → Option ℕ) (bridges : List (Sym2 (Fin n))) :
    Vector (Option ℕ) n × ℕ × ℕ :=
  assignBridgeIndicesLoop tin bridges 0 (Vector.replicate n none) 0

private lemma assignBridgeIndicesLoop_spec {n : ℕ} (tin : Fin n → Option ℕ) :
    ∀ (es : List (Sym2 (Fin n))) (idx : ℕ) (childIdx : Vector (Option ℕ) n) (steps : ℕ),
      es.Nodup → (∀ e ∈ es, ∃ c, bridgeChild tin e = some c) →
      (∀ e₁ ∈ es, ∀ e₂ ∈ es, bridgeChild tin e₁ = bridgeChild tin e₂ → e₁ = e₂) →
      let res := assignBridgeIndicesLoop tin es idx childIdx steps
      res.2.2 = steps + es.length ∧
      (∀ x, (∀ e ∈ es, bridgeChild tin e ≠ some x) → res.1[x.1] = childIdx[x.1]) ∧
      (∀ e ∈ es, ∃ c j, bridgeChild tin e = some c ∧ res.1[c.1] = some j ∧
        idx ≤ j ∧ j < idx + es.length) ∧
      (∀ e₁ ∈ es, ∀ e₂ ∈ es, ∀ c₁ c₂ j₁ j₂, bridgeChild tin e₁ = some c₁ →
        bridgeChild tin e₂ = some c₂ → res.1[c₁.1] = some j₁ → res.1[c₂.1] = some j₂ →
        j₁ = j₂ → e₁ = e₂)
  | [], _, _, _, _, _, _ => by simp [assignBridgeIndicesLoop]
  | e :: es, idx, childIdx, steps, hnd, hchild, hinj => by
    rcases List.nodup_cons.mp hnd with ⟨henot, hes_nd⟩
    obtain ⟨c, hc⟩ := hchild e (List.Mem.head _)
    dsimp only [assignBridgeIndicesLoop]; rw [hc]
    obtain ⟨hstp, hunch, hmem, heq_inj⟩ := assignBridgeIndicesLoop_spec tin es (idx + 1)
      (childIdx.set c.1 (some idx) c.2) (steps + 1) hes_nd
      (fun e' he' ↦ hchild e' (List.mem_cons_of_mem _ he'))
      (fun e₁ h₁ e₂ h₂ ↦ hinj e₁ (List.mem_cons_of_mem _ h₁) e₂ (List.mem_cons_of_mem _ h₂))
    have hc_not : ∀ e' ∈ es, bridgeChild tin e' ≠ some c := fun e' he' hce' ↦
      henot ((hinj e (List.Mem.head _) e' (List.mem_cons_of_mem _ he') (hc.trans hce'.symm)) ▸ he')
    have hval_c : (assignBridgeIndicesLoop tin es (idx + 1)
        (childIdx.set c.1 (some idx) c.2) (steps + 1)).1[c.1] = some idx := by
      rw [hunch c hc_not, vec_set_get]; simp
    refine ⟨by simp only [List.length_cons]; omega, fun x hx ↦ ?_, fun e' he' ↦ ?_,
      fun e₁ h₁ e₂ h₂ c₁ c₂ j₁ j₂ hc₁ hc₂ hj₁ hj₂ hj_eq ↦ ?_⟩
    · rw [hunch x fun e' he' ↦ hx e' (List.mem_cons_of_mem _ he'), vec_set_get]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hc) (hx e (List.Mem.head _))
    · rcases List.mem_cons.mp he' with rfl | he'
      · exact ⟨c, idx, hc, hval_c, le_rfl, by simp⟩
      · obtain ⟨c', j, hc', hj, hlo, hhi⟩ := hmem e' he'
        exact ⟨c', j, hc', hj, by omega, by simp; omega⟩
    · rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
      · rfl
      · obtain ⟨c'', j'', hc'', hj'', _, _⟩ := hmem e₂ h₂'; simp_all
      · obtain ⟨c'', j'', hc'', hj'', _, _⟩ := hmem e₁ h₁'; simp_all
      · exact heq_inj e₁ h₁' e₂ h₂' c₁ c₂ j₁ j₂ hc₁ hc₂ hj₁ hj₂ hj_eq

private lemma tarjanState_bridges_child_spec {n : ℕ} {A : AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) :
    let res := contractBridgesAlg A
    let bi := assignBridgeIndices res.tin res.bridges
    bi.2.2 ≤ n ∧
    (∀ e ∈ G.edgeSet, G.IsBridge e →
      ∃ c j, bridgeChild res.tin e = some c ∧ bi.1[c.1] = some j ∧ j < bridgeCount G) ∧
    (∀ e₁ e₂ : {e : Sym2 (Fin n) // e ∈ G.edgeSet ∧ G.IsBridge e},
      (match bridgeChild res.tin e₁.1 with | some c => (bi.1[c.1]).getD 0 | none => 0) =
      (match bridgeChild res.tin e₂.1 with | some c => (bi.1[c.1]).getD 0 | none => 0) →
      e₁ = e₂) := by
  have hbr_eq : (contractBridgesAlg A).bridges = (tarjanBridges A).1 := by
    rw [contractBridgesAlg_def]; dsimp only; rw [tarjanBridges_def, tarjanState_def]
  have hnd : (contractBridgesAlg A).bridges.Nodup := hbr_eq ▸ tarjanBridges_nodup hA
  have hchild_of : ∀ e ∈ (contractBridgesAlg A).bridges, ∃ u c : Fin n, e = s(u, c) ∧
      G.Adj u c ∧ G.IsBridge s(u, c) ∧ bridgeChild (contractBridgesAlg A).tin e = some c ∧
      ((tarjanState A).1 u).getD 0 < ((tarjanState A).1 c).getD 0 := fun e he ↦ by
    rw [hbr_eq] at he; induction e using Sym2.ind with | _ a b =>
    obtain ⟨hb, hadj⟩ := (mem_tarjanBridges_iff hA).mp he
    have htb := (tarjanIsBridge_eq_true_iff hA hadj).mpr hb
    rw [tarjanIsBridge_def, decide_eq_true_eq] at htb
    rcases htb with ⟨hlt, _⟩ | ⟨hlt, _⟩
    · exact ⟨a, b, rfl, hadj, hb, by simp [bridgeChild, bridgeChildOfPair, hlt,
        show (contractBridgesAlg A).tin = (tarjanState A).1 from rfl], hlt⟩
    · have hnlt : ¬ ((tarjanState A).1 a).getD 0 < ((tarjanState A).1 b).getD 0 := by omega
      exact ⟨b, a, Sym2.eq_swap, hadj.symm, Sym2.eq_swap ▸ hb, by simp [bridgeChild,
        bridgeChildOfPair, hnlt, hlt,
        show (contractBridgesAlg A).tin = (tarjanState A).1 from rfl], hlt⟩
  have hch : ∀ e ∈ (contractBridgesAlg A).bridges,
      ∃ c, bridgeChild (contractBridgesAlg A).tin e = some c :=
    fun e he ↦ let ⟨_, c, _, _, _, hc, _⟩ := hchild_of e he; ⟨c, hc⟩
  have hinj : ∀ e₁ ∈ (contractBridgesAlg A).bridges, ∀ e₂ ∈ (contractBridgesAlg A).bridges,
      bridgeChild (contractBridgesAlg A).tin e₁ = bridgeChild (contractBridgesAlg A).tin e₂ →
        e₁ = e₂ := fun e₁ h₁ e₂ h₂ hceq ↦ by
    obtain ⟨_, _, rfl, hadj₁, hb₁, hc₁, hlt₁⟩ := hchild_of e₁ h₁
    obtain ⟨_, _, rfl, hadj₂, hb₂, hc₂, hlt₂⟩ := hchild_of e₂ h₂
    rw [hc₁, hc₂, Option.some.injEq] at hceq; subst hceq
    rw [tarjanState_bridge_parent_unique hA hadj₁ hadj₂ hb₁ hb₂ hlt₁ hlt₂]
  have hfin : Finset.univ.filter (· ∈ (contractBridgesAlg A).bridges) =
      (contractBridgesAlg A).bridges.toFinset := by ext x; simp
  have hlen : (contractBridgesAlg A).bridges.length = bridgeCount G := by
    rw [bridgeCount_eq_card_filter G (· ∈ (contractBridgesAlg A).bridges) fun e ↦ by
      induction e using Sym2.ind with | _ u v =>
      rw [hbr_eq, mem_tarjanBridges_iff hA, mem_edgeSet]; exact and_comm]
    rw [hfin, List.toFinset_card_of_nodup hnd]
  have hle_n : (contractBridgesAlg A).bridges.length ≤ n := by
    let f : {e : Sym2 (Fin n) // e ∈ (contractBridgesAlg A).bridges} → Fin n := fun e ↦
      (bridgeChild (contractBridgesAlg A).tin e.1).get (Option.isSome_iff_exists.mpr (hch e.1 e.2))
    have hc := Fintype.card_le_of_injective f fun e₁ e₂ hf ↦ Subtype.ext (hinj e₁.1 e₁.2 e₂.1 e₂.2
      ((Option.some_get _).symm.trans ((congrArg Option.some hf).trans (Option.some_get _))))
    rwa [Fintype.card_subtype, hfin, List.toFinset_card_of_nodup hnd, Fintype.card_fin] at hc
  have hbi := assignBridgeIndicesLoop_spec (contractBridgesAlg A).tin
    (contractBridgesAlg A).bridges 0 (Vector.replicate n none) 0 hnd hch hinj
  have hmem_br : ∀ e ∈ G.edgeSet, G.IsBridge e → e ∈ (contractBridgesAlg A).bridges := fun e he hb ↦
    Sym2.ind (fun _ _ he hb ↦ hbr_eq ▸ (mem_tarjanBridges_iff hA).mpr ⟨hb, he⟩) e he hb
  have hidx : ∀ e ∈ G.edgeSet, G.IsBridge e →
      ∃ c j, bridgeChild (contractBridgesAlg A).tin e = some c ∧
        (assignBridgeIndices (contractBridgesAlg A).tin (contractBridgesAlg A).bridges).1[c.1] =
          some j ∧ j < bridgeCount G := fun e he hbr ↦ by
    obtain ⟨c, j, hc, hj, _, hhi⟩ := hbi.2.2.1 e (hmem_br e he hbr)
    exact ⟨c, j, hc, hj, hlen ▸ by simpa using hhi⟩
  refine ⟨by simpa [assignBridgeIndices, hbi.1] using hle_n, hidx, fun e₁ e₂ heq ↦ ?_⟩
  obtain ⟨c₁, j₁, hc₁, hj₁, _⟩ := hidx e₁.1 e₁.2.1 e₁.2.2
  obtain ⟨c₂, j₂, hc₂, hj₂, _⟩ := hidx e₂.1 e₂.2.1 e₂.2.2
  simp only [hc₁, hc₂, hj₁, hj₂, Option.getD_some] at heq
  exact Subtype.ext (hbi.2.2.2 e₁.1 (hmem_br e₁.1 e₁.2.1 e₁.2.2)
    e₂.1 (hmem_br e₂.1 e₂.2.1 e₂.2.2) c₁ c₂ j₁ j₂ hc₁ hc₂ hj₁ hj₂ heq)

/-- Computable $O(1)$ per-edge color query lifting `col'` on contracted blocks to `G`. -/
@[expose]
def liftedColorNat {n : ℕ} (res : BridgeContraction n) (childIdx : Vector (Option ℕ) n)
    (k' : ℕ) (col' : Fin res.numBlocks → Fin res.numBlocks → ℕ) (u v : Fin n) : ℕ :=
  if tarjanIsBridge res.tin res.low u v then
    k' + match bridgeChildOfPair res.tin u v with | some c => (childIdx[c.1]).getD 0 | none => 0
  else
    let cu := res.compOf u; let cv := res.compOf v
    if cu.1 ≤ cv.1 then col' cu cv else col' cv cu

lemma liftedColorNat_symm {n : ℕ} (res : BridgeContraction n)
    (childIdx : Vector (Option ℕ) n) (k' : ℕ)
    (col' : Fin res.numBlocks → Fin res.numBlocks → ℕ) (u v : Fin n) :
    liftedColorNat res childIdx k' col' u v = liftedColorNat res childIdx k' col' v u := by
  have hbr : tarjanIsBridge res.tin res.low u v = tarjanIsBridge res.tin res.low v u := by
    simp only [tarjanIsBridge_def]; exact decide_eq_decide.mpr or_comm
  dsimp only [liftedColorNat]; rw [hbr, bridgeChildOfPair_symm res.tin u v]
  split_ifs with h1 h2 h3 <;> first | rfl | rw [Fin.ext (le_antisymm h2 h3)] | omega

/-- Computably materialize the lifted edge coloring across adjacency lists in `O(n + m)` steps. -/
@[expose]
def materializeColoring {n : ℕ} (A : AdjListGraph n) (res : BridgeContraction n)
    (childIdx : Vector (Option ℕ) n) (k' : ℕ)
    (col' : Fin res.numBlocks → Fin res.numBlocks → ℕ) : (Fin n → List (Fin n × ℕ)) × ℕ :=
  (fun u ↦ (A.adj u).map fun v ↦ (v, liftedColorNat res childIdx k' col' u v),
    n + ∑ v : Fin n, (A.adj v).length)

/-- Definitional expansion of `materializeColoring`. -/
lemma materializeColoring_def {n : ℕ} (A : AdjListGraph n) (res : BridgeContraction n)
    (childIdx : Vector (Option ℕ) n) (k' : ℕ)
    (col' : Fin res.numBlocks → Fin res.numBlocks → ℕ) :
    materializeColoring A res childIdx k' col' =
      (fun u ↦ (A.adj u).map fun v ↦ (v, liftedColorNat res childIdx k' col' u v),
        n + ∑ v : Fin n, (A.adj v).length) := rfl

/-- Total steps across bridge contraction, bridge-index assignment, and coloring materialization. -/
@[expose]
def liftedColoringSteps {n : ℕ} (A : AdjListGraph n) : ℕ :=
  let res := contractBridgesAlg A
  res.steps + (assignBridgeIndices res.tin res.bridges).2.2 + n + ∑ v : Fin n, (A.adj v).length

/-- General linear step-count bound for contraction and coloring lift on valid representations. -/
theorem liftedColoring_steps_le {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) :
    liftedColoringSteps A ≤ 5 * n + 4 * ∑ v : Fin n, (A.adj v).length := by
  dsimp only [liftedColoringSteps]
  have h1 := contractBridgesAlg_steps_le A; have h2 := (tarjanState_bridges_child_spec hA).1; omega

/-- Linear $O(m)$ step-count bound for contraction and coloring lift when `G` is connected. -/
theorem liftedColoring_steps_le_of_connected {n : ℕ} {A : AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hG : G.Connected) (hA : A.Represents G) :
    liftedColoringSteps A ≤ 9 * ∑ v : Fin n, (A.adj v).length + 5 := by
  have hbase := liftedColoring_steps_le hA; obtain ⟨v₀⟩ := hG.nonempty; have := v₀.pos
  by_cases hn1 : n = 1; · subst hn1; omega
  · have := sum_adj_length_ge_of_connected hG hA (by omega); omega

/-- Symmetrized `EdgeLabeling (Fin k')` on `G'` induced by `col'`. -/
@[expose]
def inducedSymEdgeLabeling {numBlocks : ℕ} (G' : SimpleGraph (Fin numBlocks)) (k' : ℕ)
    (col' : Fin numBlocks → Fin numBlocks → ℕ)
    (hcol'_lt : ∀ c₁ c₂, G'.Adj c₁ c₂ → col' c₁ c₂ < k') : G'.EdgeLabeling (Fin k') :=
  fun ⟨s, hs⟩ ↦
    ⟨Sym2.lift ⟨fun a b ↦ if a.1 ≤ b.1 then col' a b else col' b a, fun a b ↦ by
        dsimp only; split_ifs with h1 h2 <;> first | rw [Fin.ext (le_antisymm h1 h2)] | rfl | omega⟩
      s, by
      induction s using Sym2.ind with | _ a b =>
      dsimp only [Sym2.lift_mk]; split_ifs
      exacts [hcol'_lt a b hs, hcol'_lt b a hs.symm]⟩

/-- Evaluation of `inducedSymEdgeLabeling` on an ordered edge `{a, b}` of `G'`. -/
lemma inducedSymEdgeLabeling_apply {numBlocks : ℕ} (G' : SimpleGraph (Fin numBlocks)) (k' : ℕ)
    (col' : Fin numBlocks → Fin numBlocks → ℕ)
    (hcol'_lt : ∀ c₁ c₂, G'.Adj c₁ c₂ → col' c₁ c₂ < k')
    {a b : Fin numBlocks} (hab : G'.Adj a b) :
    (inducedSymEdgeLabeling G' k' col' hcol'_lt ⟨s(a, b), hab⟩).1 =
      if a.1 ≤ b.1 then col' a b else col' b a := rfl

/-- Verified `Fin (k' + bridgeCount G)` edge labeling of `G` matching `liftedColorNat`. -/
@[expose]
def liftedEdgeLabeling {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (k' : ℕ)
    (col' : Fin (contractBridgesAlg A).numBlocks → Fin (contractBridgesAlg A).numBlocks → ℕ)
    (hcol'_lt : ∀ c₁ c₂,
      (contractedSimpleGraph (contractBridgesAlg A).compOf G).Adj c₁ c₂ → col' c₁ c₂ < k') :
    G.EdgeLabeling (Fin (k' + bridgeCount G)) :=
  let res := contractBridgesAlg A
  let childIdx := (assignBridgeIndices res.tin res.bridges).1
  fun ⟨s, hs⟩ ↦
    ⟨Sym2.lift ⟨liftedColorNat res childIdx k' col', liftedColorNat_symm res childIdx k' col'⟩ s,
      by
        induction s using Sym2.ind with | _ u v =>
        have huv : G.Adj u v := hs
        dsimp only [Sym2.lift_mk, liftedColorNat]
        by_cases hbr : G.IsBridge s(u, v)
        · have htb : tarjanIsBridge res.tin res.low u v = true :=
            (tarjanIsBridge_eq_true_iff hA huv).mpr hbr
          obtain ⟨c, j, hc, hj, hhi⟩ := (tarjanState_bridges_child_spec hA).2.1 s(u, v) huv hbr
          have hc' : bridgeChildOfPair res.tin u v = some c := hc
          simp only [htb, ↓reduceIte, hc']; dsimp only [childIdx]; rw [hj]; simp; omega
        · have htb : tarjanIsBridge res.tin res.low u v = false :=
            Bool.eq_false_iff.mpr fun h ↦ hbr ((tarjanIsBridge_eq_true_iff hA huv).mp h)
          have hadj' : (contractedSimpleGraph res.compOf G).Adj (res.compOf u) (res.compOf v) :=
            ⟨fun h ↦ hbr (isBridge_of_adj_of_bridgeBlockProj_eq
              ((contractBridgesAlg_compOf_eq_iff hA u v).mp h) huv), u, v, rfl, rfl, huv⟩
          simp only [htb, Bool.false_eq_true, ↓reduceIte]; split_ifs
          exacts [Nat.lt_of_lt_of_le (hcol'_lt _ _ hadj') (Nat.le_add_right _ _),
            Nat.lt_of_lt_of_le (hcol'_lt _ _ hadj'.symm) (Nat.le_add_right _ _)]⟩

/-- `liftedEdgeLabeling` agrees pointwise on `G.edgeSet` with `liftedColorNat`. -/
theorem liftedEdgeLabeling_apply {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (k' : ℕ)
    (col' : Fin (contractBridgesAlg A).numBlocks → Fin (contractBridgesAlg A).numBlocks → ℕ)
    (hcol'_lt : ∀ c₁ c₂,
      (contractedSimpleGraph (contractBridgesAlg A).compOf G).Adj c₁ c₂ → col' c₁ c₂ < k')
    {u v : Fin n} (huv : G.Adj u v) :
    (liftedEdgeLabeling hA k' col' hcol'_lt ⟨s(u, v), huv⟩).1 =
      liftedColorNat (contractBridgesAlg A)
        (assignBridgeIndices (contractBridgesAlg A).tin (contractBridgesAlg A).bridges).1
        k' col' u v := by
  dsimp only [liftedEdgeLabeling, Sym2.lift_mk]

/-- Any rainbow-connected `Fin k'`-coloring of the contracted graph lifts in `O(n + m)` steps to
a verified `G.IsRainbowConnectedColoring` with `k' + bridgeCount G` colors. -/
theorem liftedEdgeLabeling_isRainbowConnectedColoring {n : ℕ} {A : AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) (k' : ℕ)
    (col' : Fin (contractBridgesAlg A).numBlocks → Fin (contractBridgesAlg A).numBlocks → ℕ)
    (hcol'_lt : ∀ c₁ c₂,
      (contractedSimpleGraph (contractBridgesAlg A).compOf G).Adj c₁ c₂ → col' c₁ c₂ < k')
    (hc' : (contractedSimpleGraph (contractBridgesAlg A).compOf G).IsRainbowConnectedColoring
      (inducedSymEdgeLabeling (contractedSimpleGraph (contractBridgesAlg A).compOf G) k' col'
        hcol'_lt)) :
    G.IsRainbowConnectedColoring (liftedEdgeLabeling hA k' col' hcol'_lt) := by
  let res := contractBridgesAlg A
  let childIdx := (assignBridgeIndices res.tin res.bridges).1
  let e_iso := contractBridgesAlg_iso hA
  let c' := inducedSymEdgeLabeling (contractedSimpleGraph res.compOf G) k' col' hcol'_lt
  let c_cb : (contractBridges G).EdgeLabeling (Fin k') := c'.pullback e_iso.symm.toHom
  have hpb : c_cb.pullback e_iso.toHom = c' := by
    funext ⟨s, hs⟩; induction s using Sym2.ind with | _ a b =>
    have hmem : s(e_iso.symm (e_iso a), e_iso.symm (e_iso b)) ∈
        (contractedSimpleGraph res.compOf G).edgeSet := by
      simpa using hs
    change c' ⟨s(e_iso.symm (e_iso a), e_iso.symm (e_iso b)), hmem⟩ = c' ⟨s(a, b), hs⟩
    congr 1; exact Subtype.ext (by simp)
  have hc_cb : (contractBridges G).IsRainbowConnectedColoring c_cb := fun B₁ B₂ hne ↦ by
    obtain ⟨q, hq⟩ := hc' (fun h ↦ hne (e_iso.symm.injective h))
    have hq' : q.IsRainbow c' := hq; rw [← hpb] at hq'
    exact ⟨(q.map e_iso.toHom).copy (e_iso.apply_symm_apply B₁) (e_iso.apply_symm_apply B₂),
      (Walk.isRainbow_copy _ _ _ _).mpr (Walk.IsRainbow.map hq')⟩
  obtain ⟨_, hidx_of, hbr_inj⟩ := tarjanState_bridges_child_spec hA
  let relabel : (Fin k' ⊕ {e : Sym2 (Fin n) // e ∈ G.edgeSet ∧ G.IsBridge e}) →
      Fin (k' + bridgeCount G)
    | Sum.inl c => c.castAdd (bridgeCount G)
    | Sum.inr e =>
      ⟨k' + (match bridgeChild res.tin e.1 with
        | some c => (childIdx[c.1]).getD 0 | none => 0), by
        obtain ⟨c, j, hc, hj, _⟩ := hidx_of e.1 e.2.1 e.2.2
        dsimp only [res, childIdx] at *; rw [hc]; dsimp only; rw [hj]; simp; omega⟩
  have hrel_inj : Function.Injective relabel := fun x₁ x₂ h ↦ by
    have hv := congrArg Fin.val h
    rcases x₁ with c₁ | e₁ <;> rcases x₂ with c₂ | e₂
    · exact congrArg Sum.inl (Fin.ext (by simpa [relabel] using hv))
    · dsimp only [relabel] at hv; rw [Fin.val_castAdd] at hv; omega
    · dsimp only [relabel] at hv; rw [Fin.val_castAdd] at hv; omega
    · exact congrArg Sum.inr (hbr_inj e₁ e₂ (by dsimp only [relabel, res, childIdx] at hv; omega))
  have hcol_eq : liftedEdgeLabeling hA k' col' hcol'_lt =
      (extendBridgeColoring G c_cb).compRight relabel := by
    funext ⟨s, hs⟩; induction s using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := hs
    by_cases hbr : G.IsBridge s(u, v)
    · have htb : tarjanIsBridge (contractBridgesAlg A).tin (contractBridgesAlg A).low u v = true :=
        (tarjanIsBridge_eq_true_iff hA huv).mpr hbr
      change (liftedEdgeLabeling hA k' col' hcol'_lt ⟨s(u, v), hs⟩) =
        relabel (extendBridgeColoring G c_cb ⟨s(u, v), hs⟩)
      rw [extendBridgeColoring_apply_isBridge c_cb ⟨s(u, v), hs⟩ hbr]
      apply Fin.ext; dsimp only [relabel, liftedEdgeLabeling, liftedColorNat, Sym2.lift_mk,
        bridgeChild]
      rw [htb]; rfl
    · have htb : tarjanIsBridge (contractBridgesAlg A).tin (contractBridgesAlg A).low u v =
          false := Bool.eq_false_iff.mpr fun h ↦ hbr ((tarjanIsBridge_eq_true_iff hA huv).mp h)
      change _ = relabel (extendBridgeColoring G c_cb ⟨s(u, v), hs⟩)
      rw [extendBridgeColoring_apply_not_isBridge c_cb ⟨s(u, v), hs⟩ hbr]
      have he_iso : ∀ x, e_iso.symm (bridgeBlockProj G x) = res.compOf x := fun x ↦ by
        rw [← contractBridgesAlg_iso_compOf hA x]; exact e_iso.symm_apply_apply _
      apply Fin.ext; dsimp only [relabel, liftedEdgeLabeling, Sym2.lift_mk, c_cb]
      rw [EdgeLabeling.pullback_apply]; dsimp only [c', inducedSymEdgeLabeling, liftedColorNat]
      rw [htb]; simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_castAdd]
      change _ = if (e_iso.symm (bridgeBlockProj G u)).1 ≤ (e_iso.symm (bridgeBlockProj G v)).1
        then _ else _
      rw [he_iso u, he_iso v]; rfl
  rw [hcol_eq]
  exact (extendBridgeColoring_isRainbowConnectedColoring hc_cb).compRight_of_injective hrel_inj

end ColoringLift

/-! ### 4. Concrete Computable Witness -/

section Witnesses

private lemma pathGraph_four_numBlocks_eq :
    (contractBridgesAlg (pathGraphAdjList 4)).numBlocks = 1 := by decide

/-- Concrete computable witness on `pathGraphAdjList 4`: bridge contraction collapses all `4`
vertices into `1` block and lifts the `0`-color contracted coloring to a verified `Fin 3`
rainbow-connected coloring. -/
theorem contractBridgesAlg_pathGraph_four :
    let res := contractBridgesAlg (pathGraphAdjList 4)
    res.numBlocks = 1 ∧
    (∀ c : Fin res.numBlocks, res.graph.adj c = []) ∧
    res.bridges = [s(0, 1), s(1, 2), s(2, 3)] ∧
    res.steps ≤ 3 * (4 + ∑ v : Fin 4, ((pathGraphAdjList 4).adj v).length) ∧
    (pathGraph 4).IsRainbowConnectedColoring
      (liftedEdgeLabeling (represents_pathGraphAdjList 4) 0 (fun _ _ ↦ 0)
        (fun c₁ c₂ h ↦ (h.1 (Fin.ext (by
          have := pathGraph_four_numBlocks_eq; omega))).elim)) := by
  have hnb := pathGraph_four_numBlocks_eq
  have hc' : (contractedSimpleGraph (contractBridgesAlg (pathGraphAdjList 4)).compOf
      (pathGraph 4)).IsRainbowConnectedColoring
      (inducedSymEdgeLabeling _ 0 (fun _ _ ↦ 0) (fun c₁ c₂ h ↦
        (h.1 (Fin.ext (by omega))).elim)) := fun a b hab ↦
    (hab (Fin.ext (by have := a.2; have := b.2; omega))).elim
  exact ⟨hnb, by decide, by decide,
    contractBridgesAlg_steps_le (pathGraphAdjList 4),
    liftedEdgeLabeling_isRainbowConnectedColoring (represents_pathGraphAdjList 4) 0 _ _ hc'⟩

end Witnesses

end Papers.arxiv_1011_0620
