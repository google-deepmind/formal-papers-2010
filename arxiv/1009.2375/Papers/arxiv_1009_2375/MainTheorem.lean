module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Multidimensional
   Kruskal-Katona theorem", arXiv:1009.2375 (v2), https://arxiv.org/abs/1009.2375. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1009_2375.ClaimFinal
public import Papers.arxiv_1009_2375.LatticeBox

/-!
# Multidimensional Kruskal–Katona Theorem and Product Rigidity

This module establishes the main multidimensional Kruskal–Katona shadow inequality and its equality
characterization (`\label{main_theorem}`) from Boris Bukh's *Multidimensional Kruskal–Katona
theorem* (`arXiv:1009.2375v2`), proved entirely under standard Lean axioms.

Given an arbitrary ground type `α` with `[DecidableEq α]`, integers `d` and `1 ≤ r`, a real number
`x ≥ r`, and a finite $d$-dimensional $r$-uniform family `ℱ : Finset (Fin d → Finset α)` of size
`(#ℱ : ℝ) = (Ring.choose x r) ^ d`:

1. **Shadow lower bound (`main_theorem_ineq`, `main_theorem_ineq_of_le`)**:
   `(#(tupleShadow ℱ) : ℝ) ≥ (Ring.choose x (r - 1)) ^ d`.
2. **Product equality characterization (`main_theorem_eq`, `main_theorem_eq_exists_product`,
   `main_theorem_eq_of_two_le`, `main_theorem_eq_iff`)**: under the sharp non-degeneracy regime
   `2 ≤ r ∨ d ≤ 1 ∨ x = 1`, equality `(#(tupleShadow ℱ) : ℝ) = (Ring.choose x (r - 1)) ^ d`
   implies that `ℱ = tuplePowersetCard r Y` (`∏ i, (Y i).powersetCard r`) for subsets
   `Y : Fin d → Finset α` with `#(Y i) = ⌊x⌋₊` (and `x = (⌊x⌋₊ : ℝ)` whenever `1 ≤ d`).
3. **Intended-domain attainment and strictness witnesses (`exists_main_theorem_witness`)**:
   exhibits two $2$-dimensional $2$-uniform families on `Fin 4` of size `9 = (Ring.choose 3 2) ^ 2`
   (`x = 3`), one attaining shadow equality `9 = (Ring.choose 3 1) ^ 2` and one having strictly
   larger shadow `16 > 9`.

## Main declarations

- `Papers.«arxiv-1009.2375».main_theorem_ineq`, `main_theorem_ineq_of_le`: multidimensional
  Lovász–Kruskal–Katona shadow lower bound.
- `Papers.«arxiv-1009.2375».main_theorem_eq`, `main_theorem_eq_exists_product`,
  `main_theorem_eq_of_two_le`, `main_theorem_eq_iff`: product-powerset characterizations of
  equality.
- `Papers.«arxiv-1009.2375».exists_main_theorem_witness`: concrete `d = 2, r = 2` tightness and
  strictness witnesses on `Fin 4`.

## Source correspondence & formalization notes

From `kkmultidim.tex` (`arXiv:1009.2375v2`, lines 91–104 and
197–208): Theorem 1 (`\label{main_theorem}`). As documented in `README.md` (`## Formalization
Notes`) and witnessed by `erratum_main_theorem_r_eq_one_equality` in
`Papers.«arxiv-1009.2375».Errata`, the shadow lower bound holds for all `1 ≤ r`, while at `r = 1`
with `2 ≤ d` and `1 < x` every nonempty `1`-uniform family has shadow `{(∅, …, ∅)}` of size
`1 = (Ring.choose x 0) ^ d`, including non-product diagonal families; the equality characterization
holds sharply under `2 ≤ r ∨ d ≤ 1 ∨ x = 1`.
-/

public section

namespace Papers.arxiv_1009_2375

open Finset MeasureTheory
open scoped ENNReal FinsetFamily

/-! ### 1. Arithmetic and Boundary Helpers -/

section Helpers

private lemma choose_pos_of_ge {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : (r : ℝ) ≤ x) :
    0 < Ring.choose x r := by
  refine choose_real_pos_of_sub_one_lt hr ?_
  exact (by exact_mod_cast (by omega : r - 1 < r) : ((r - 1 : ℕ) : ℝ) < r).trans_le hx

private lemma choose_pred_nonneg_of_ge {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : (r : ℝ) ≤ x) :
    0 ≤ Ring.choose x (r - 1) := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · simp
  · refine choose_real_nonneg_of_sub_one_le ?_
    exact (by exact_mod_cast (by omega : r - 1 - 1 ≤ r) : ((r - 1 - 1 : ℕ) : ℝ) ≤ r).trans hx

private lemma le_rpow_inv_natCast_of_pow_le {d : ℕ} (hd : 1 ≤ d) {u V : ℝ}
    (hu : 0 ≤ u) (hle : u ^ d ≤ V) : u ≤ V ^ (1 / (d : ℝ)) := by
  have h1 : (u ^ d) ^ (1 / (d : ℝ)) = u := by
    simpa [one_div] using Real.pow_rpow_inv_natCast hu (by omega : d ≠ 0)
  exact h1 ▸ Real.rpow_le_rpow (pow_nonneg hu d) hle (by positivity)

private lemma rpow_inv_natCast_of_pow_eq {d : ℕ} (hd : 1 ≤ d) {u V : ℝ}
    (hu : 0 ≤ u) (heq : V = u ^ d) : V ^ (1 / (d : ℝ)) = u := by
  subst heq
  simpa [one_div] using Real.pow_rpow_inv_natCast hu (by omega : d ≠ 0)

private lemma eq_tuplePowersetCard_of_dim_zero {α : Type*} {r : ℕ}
    {ℱ : Finset (Fin 0 → Finset α)} (hne : ℱ.Nonempty) :
    ℱ = tuplePowersetCard r Fin.elim0 := by
  ext S
  rw [mem_tuplePowersetCard]
  refine ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ ?_⟩
  obtain ⟨S₀, hS₀⟩ := hne
  exact (Subsingleton.elim S S₀) ▸ hS₀

private lemma eq_tuplePowersetCard_of_dim_one_r_one {α : Type*} [DecidableEq α]
    {ℱ : Finset (Fin 1 → Finset α)} (hℱ : IsTupleSized ℱ 1) :
    #(ℱ.biUnion fun S ↦ S 0) = #ℱ ∧
      ℱ = tuplePowersetCard 1 (fun _ : Fin 1 ↦ ℱ.biUnion fun S ↦ S 0) := by
  let Y₀ : Finset α := ℱ.biUnion fun S ↦ S 0
  change #Y₀ = #ℱ ∧ ℱ = tuplePowersetCard 1 (fun _ : Fin 1 ↦ Y₀)
  let singleTuple : α → (Fin 1 → Finset α) := fun a _ ↦ {a}
  have hinj : Function.Injective singleTuple := fun a₁ a₂ h ↦
    Finset.singleton_injective (congrFun h 0)
  have himg : Y₀.image singleTuple = ℱ := by
    ext S
    rw [mem_image]
    constructor
    · rintro ⟨a, haY, rfl⟩
      obtain ⟨T, hT, haT⟩ := mem_biUnion.mp haY
      obtain ⟨b, hb⟩ := card_eq_one.mp (isTupleSized_iff.mp hℱ hT 0)
      have hab : a = b := mem_singleton.mp (hb ▸ haT)
      have hTeq : singleTuple a = T := funext fun i ↦ by
        rw [Subsingleton.elim i 0, hb, hab]
      exact hTeq ▸ hT
    · intro hS
      obtain ⟨a, ha⟩ := card_eq_one.mp (isTupleSized_iff.mp hℱ hS 0)
      refine ⟨a, mem_biUnion.mpr ⟨S, hS, ha ▸ mem_singleton_self a⟩, funext fun i ↦ ?_⟩
      rw [Subsingleton.elim i 0, ha]
  refine ⟨by rw [← himg, card_image_of_injective _ hinj], ?_⟩
  ext S
  rw [← himg, mem_image, mem_tuplePowersetCard]
  constructor
  · rintro ⟨a, haY, rfl⟩ i
    exact ⟨singleton_subset_iff.mpr haY, card_singleton a⟩
  · intro hS
    obtain ⟨a, ha⟩ := card_eq_one.mp (hS 0).2
    have haY : a ∈ Y₀ := (hS 0).1 (ha ▸ mem_singleton_self a)
    refine ⟨a, haY, funext fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0, ha]

private lemma eq_tuplePowersetCard_of_r_one_card_one {α : Type*} {d : ℕ}
    {ℱ : Finset (Fin d → Finset α)} (hℱ : IsTupleSized ℱ 1) (hcard : #ℱ = 1) :
    ∃ Y : Fin d → Finset α, (∀ i : Fin d, #(Y i) = 1) ∧ ℱ = tuplePowersetCard 1 Y := by
  obtain ⟨S₀, hS₀_eq⟩ := card_eq_one.mp hcard
  have hS₀_mem : S₀ ∈ ℱ := hS₀_eq ▸ mem_singleton_self S₀
  have hS₀_sz : ∀ i : Fin d, #(S₀ i) = 1 := fun i ↦ isTupleSized_iff.mp hℱ hS₀_mem i
  refine ⟨S₀, hS₀_sz, ?_⟩
  rw [hS₀_eq]
  ext T
  rw [mem_singleton, mem_tuplePowersetCard]
  constructor
  · rintro rfl i
    exact ⟨Subset.rfl, hS₀_sz i⟩
  · intro hT
    funext i
    exact eq_of_subset_of_card_le (hT i).1 (by rw [(hT i).2, hS₀_sz i])

end Helpers

/-! ### 2. Multidimensional Kruskal–Katona Inequality -/

section Inequality

/-- Multidimensional Lovász–Kruskal–Katona shadow lower bound under `(Ring.choose x r) ^ d ≤ #ℱ`:
for `1 ≤ r`, any real `x ≥ r`, and any finite $d$-dimensional $r$-uniform family `ℱ` of size at
least `(Ring.choose x r) ^ d`, the shadow `tupleShadow ℱ` has size at least
`(Ring.choose x (r - 1)) ^ d`. -/
theorem main_theorem_ineq_of_le {α : Type*} [DecidableEq α] {d r : ℕ} (hr : 1 ≤ r)
    {ℱ : Finset (Fin d → Finset α)} (hℱ : IsTupleSized ℱ r)
    {x : ℝ} (hx : (r : ℝ) ≤ x) (hcard : (Ring.choose x r) ^ d ≤ (#ℱ : ℝ)) :
    (Ring.choose x (r - 1)) ^ d ≤ (#(tupleShadow ℱ) : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hℱ_pos : 0 < #ℱ := by
      have : (1 : ℝ) ≤ (#ℱ : ℝ) := by simpa using hcard
      exact_mod_cast (zero_lt_one.trans_le this)
    obtain ⟨S, hS⟩ := card_pos.mp hℱ_pos
    have hshad_mem : S ∈ tupleShadow ℱ :=
      mem_tupleShadow_iff.mpr ⟨S, hS, fun i ↦ Fin.elim0 i⟩
    have hshad_ge : (1 : ℝ) ≤ (#(tupleShadow ℱ) : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr ⟨S, hshad_mem⟩
    simpa using hshad_ge
  · rcases eq_or_lt_of_le hr with rfl | hr2
    · have hx1 : (1 : ℝ) ≤ x := by simpa using hx
      have hℱ_pos : 0 < #ℱ := by
        have h1 : (1 : ℝ) ≤ (Ring.choose x 1) ^ d := by
          rw [Ring.choose_one_right]; exact one_le_pow₀ hx1
        exact_mod_cast (zero_lt_one.trans_le (h1.trans hcard))
      obtain ⟨S, hS⟩ := card_pos.mp hℱ_pos
      have hex : ∀ i : Fin d, ∃ a : α, a ∈ S i := fun i ↦
        card_pos.mp (by rw [isTupleSized_iff.mp hℱ hS i]; exact zero_lt_one)
      choose a ha using hex
      have hshad_mem : (fun i : Fin d ↦ (S i).erase (a i)) ∈ tupleShadow ℱ :=
        mem_tupleShadow_iff.mpr ⟨S, hS, fun i ↦ ⟨a i, ha i, rfl⟩⟩
      have hshad_ge : (1 : ℝ) ≤ (#(tupleShadow ℱ) : ℝ) := by
        exact_mod_cast Finset.one_le_card.mpr ⟨_, hshad_mem⟩
      simpa using hshad_ge
    · obtain ⟨n, _, ℱ', hℱ'_sz, hℱ'_card, hℱ'_shad, -, -⟩ := hℱ.exists_fin_embedding
      obtain ⟨ℱ₀, hℱ₀_sz, hℱ₀_mono, hℱ₀_card, hℱ₀_shad, -⟩ :=
        tupleCompression_rigidity_exists ℱ' hℱ'_sz
      let L : Finset (Fin d → ℕ+) := tupleColexRanks n r ℱ₀
      let M : Set (Fin d → ℝ) := latticeBoxUnion L
      have hM_vol : volume.real M = (#ℱ : ℝ) := by
        rw [volume_real_latticeBoxUnion, card_tupleColexRanks hℱ₀_sz, hℱ₀_card, hℱ'_card]
      have hch_nn : 0 ≤ Ring.choose x r := (choose_pos_of_ge hr hx).le
      have hT_ge : Ring.choose x r ≤ (volume.real M) ^ (1 / (d : ℝ)) :=
        le_rpow_inv_natCast_of_pow_le hd hch_nn (hM_vol.symm ▸ hcard)
      have hf_ge : Ring.choose x (r - 1) ≤ smoothLovasz r ((volume.real M) ^ (1 / (d : ℝ))) := by
        rw [← smoothLovasz_choose hr2 hx]
        exact (smoothLovasz_monotone_nonneg hr2) (Set.mem_Ici.mpr hch_nn)
          (Set.mem_Ici.mpr (hch_nn.trans hT_ge)) hT_ge
      calc (Ring.choose x (r - 1)) ^ d
          ≤ (smoothLovasz r ((volume.real M) ^ (1 / (d : ℝ)))) ^ d :=
            pow_le_pow_left₀ (choose_pred_nonneg_of_ge hr hx) hf_ge d
        _ ≤ volume.real ((fun p : Fin d → ℝ ↦ fun i ↦ smoothLovasz r (p i)) '' M) :=
            claim_final_real_ineq hd (isCompact_latticeBoxUnion L)
              (isOrthantMonotone_latticeBoxUnion hℱ₀_mono.isPnatMonotone_tupleColexRanks)
              smoothLovasz_zero (continuousOn_smoothLovasz hr2) (contDiffOn_smoothLovasz hr2)
              (strictMonoOn_smoothLovasz hr2) (concaveOn_smoothLovasz hr2)
              (elasticity_strictMonoOn_smoothLovasz hr2)
        _ ≤ (#(tupleShadow ℱ₀) : ℝ) :=
            volume_real_smoothLovasz_image_latticeBoxUnion_le hr2 hℱ₀_mono
        _ ≤ (#(tupleShadow ℱ) : ℝ) := by
            rw [← hℱ'_shad]; exact_mod_cast hℱ₀_shad

/-- Multidimensional Kruskal–Katona shadow inequality: for `1 ≤ r`, any real `x ≥ r`, and any
finite $d$-dimensional $r$-uniform family `ℱ : Finset (Fin d → Finset α)` with
`(#ℱ : ℝ) = (Ring.choose x r) ^ d`, the multidimensional lower shadow satisfies
`(Ring.choose x (r - 1)) ^ d ≤ (#(tupleShadow ℱ) : ℝ)`. -/
theorem main_theorem_ineq {α : Type*} [DecidableEq α] {d r : ℕ} (hr : 1 ≤ r)
    {ℱ : Finset (Fin d → Finset α)} (hℱ : IsTupleSized ℱ r)
    {x : ℝ} (hx : (r : ℝ) ≤ x) (hcard : (#ℱ : ℝ) = (Ring.choose x r) ^ d) :
    (Ring.choose x (r - 1)) ^ d ≤ (#(tupleShadow ℱ) : ℝ) :=
  main_theorem_ineq_of_le hr hℱ hx hcard.symm.le

end Inequality

/-! ### 3. Equality Characterization and Product Rigidity -/

section Equality

private lemma main_theorem_eq_core {α : Type*} [DecidableEq α] {d r : ℕ}
    (hd : 1 ≤ d) (hr : 2 ≤ r) {ℱ : Finset (Fin d → Finset α)} (hℱ : IsTupleSized ℱ r)
    {x : ℝ} (hx : (r : ℝ) ≤ x) (hcard : (#ℱ : ℝ) = (Ring.choose x r) ^ d)
    (hshadow : (#(tupleShadow ℱ) : ℝ) = (Ring.choose x (r - 1)) ^ d) :
    ∃ t : ℕ, r ≤ t ∧ x = (t : ℝ) ∧
      ∃ Y : Fin d → Finset α, (∀ i : Fin d, #(Y i) = t) ∧ ℱ = tuplePowersetCard r Y := by
  have hr1 : 1 ≤ r := by omega
  obtain ⟨n, emb, ℱ', hℱ'_sz, hℱ'_card, hℱ'_shad, -, hℱ'_prod⟩ := hℱ.exists_fin_embedding
  obtain ⟨ℱ₀, hℱ₀_sz, hℱ₀_mono, hℱ₀_card, hℱ₀_shad, hℱ₀_rig⟩ :=
    tupleCompression_rigidity_exists ℱ' hℱ'_sz
  let L : Finset (Fin d → ℕ+) := tupleColexRanks n r ℱ₀
  let M : Set (Fin d → ℝ) := latticeBoxUnion L
  let F : (Fin d → ℝ) → (Fin d → ℝ) := fun p i ↦ smoothLovasz r (p i)
  have hch_pos : 0 < Ring.choose x r := choose_pos_of_ge hr1 hx
  have hM_vol_real : volume.real M = (Ring.choose x r) ^ d := by
    rw [volume_real_latticeBoxUnion, card_tupleColexRanks hℱ₀_sz, hℱ₀_card, hℱ'_card, hcard]
  have hM_rpow : (volume.real M) ^ (1 / (d : ℝ)) = Ring.choose x r :=
    rpow_inv_natCast_of_pow_eq hd hch_pos.le hM_vol_real
  have hf_rpow : smoothLovasz r ((volume.real M) ^ (1 / (d : ℝ))) = Ring.choose x (r - 1) := by
    rw [hM_rpow, smoothLovasz_choose hr hx]
  have hshad_enn :
      (#(tupleShadow ℱ) : ℝ≥0∞) =
        ENNReal.ofReal ((smoothLovasz r ((volume.real M) ^ (1 / (d : ℝ)))) ^ d) := by
    rw [hf_rpow, ← hshadow, ENNReal.ofReal_natCast]
  have hvol_low :
      ENNReal.ofReal ((smoothLovasz r ((volume.real M) ^ (1 / (d : ℝ)))) ^ d) ≤
        volume (F '' M) :=
    claim_final_ineq hd (isClosed_latticeBoxUnion L)
      (by rw [volume_latticeBoxUnion]; exact ENNReal.natCast_ne_top #L)
      (isOrthantMonotone_latticeBoxUnion hℱ₀_mono.isPnatMonotone_tupleColexRanks)
      smoothLovasz_zero (continuousOn_smoothLovasz hr) (contDiffOn_smoothLovasz hr)
      (strictMonoOn_smoothLovasz hr) (concaveOn_smoothLovasz hr)
      (elasticity_strictMonoOn_smoothLovasz hr)
  have hvol_up : volume (F '' M) ≤ (#(tupleShadow ℱ₀) : ℝ≥0∞) :=
    volume_smoothLovasz_image_latticeBoxUnion_le hr hℱ₀_mono
  have hshad₀_enn : (#(tupleShadow ℱ₀) : ℝ≥0∞) ≤ (#(tupleShadow ℱ) : ℝ≥0∞) := by
    rw [← hℱ'_shad]; exact_mod_cast hℱ₀_shad
  have hvol_eq :
      volume (F '' M) =
        ENNReal.ofReal ((smoothLovasz r ((volume.real M) ^ (1 / (d : ℝ)))) ^ d) :=
    le_antisymm (hvol_up.trans (hshad₀_enn.trans_eq hshad_enn)) hvol_low
  have hshad₀_eq : #(tupleShadow ℱ₀) = #(tupleShadow ℱ) := by
    have henn : (#(tupleShadow ℱ₀) : ℝ≥0∞) = (#(tupleShadow ℱ) : ℝ≥0∞) :=
      le_antisymm hshad₀_enn ((hshad_enn.trans_le hvol_low).trans hvol_up)
    exact_mod_cast henn
  have hL_pos : 0 < #L := by
    have hpos_real : (0 : ℝ) < (#L : ℝ) := by
      rw [← volume_real_latticeBoxUnion L, hM_vol_real]; exact pow_pos hch_pos d
    exact_mod_cast hpos_real
  obtain ⟨a₀, ha₀⟩ := card_pos.mp hL_pos
  have hM_ne : M.Nonempty := ⟨fun i ↦ (a₀ i : ℝ), latticeBox_subset_latticeBoxUnion ha₀
    (coe_mem_latticeBox a₀)⟩
  have hM_cube : M = orthantCube (Ring.choose x r) d := by
    have heq := claim_final_eq hd (isClosed_latticeBoxUnion L)
      (by rw [volume_latticeBoxUnion]; exact ENNReal.natCast_ne_top #L)
      (isOrthantMonotone_latticeBoxUnion hℱ₀_mono.isPnatMonotone_tupleColexRanks)
      hM_ne (closure_latticeBoxUnion_inter_posOrthant L)
      smoothLovasz_zero (continuousOn_smoothLovasz hr) (contDiffOn_smoothLovasz hr)
      (strictMonoOn_smoothLovasz hr) (concaveOn_smoothLovasz hr)
      (elasticity_strictMonoOn_smoothLovasz hr) hvol_eq
    rwa [hM_rpow] at heq
  obtain ⟨m, hm_eq, hL_eq⟩ := latticeBoxUnion_eq_orthantCube hd hch_pos
    hℱ₀_mono.isPnatMonotone_tupleColexRanks hM_cube
  have hm_mem_L : (fun _ : Fin d ↦ m) ∈ L := by
    change (fun _ : Fin d ↦ m) ∈ tupleColexRanks n r ℱ₀
    rw [hL_eq, Fintype.mem_piFinset]
    exact fun _ ↦ Finset.mem_Iic.mpr le_rfl
  obtain ⟨S_top, hS_top_mem, hS_top_rank⟩ := mem_tupleColexRanks.mp hm_mem_L
  let i₀ : Fin d := ⟨0, hd⟩
  have hm_le_ch : (m : ℕ) ≤ n.choose r := by
    have hi₀ : colexRankPNat n r (S_top i₀) = m := congrFun hS_top_rank i₀
    rw [← hi₀]
    exact colexRankPNat_le_choose (isTupleSized_iff.mp hℱ₀_sz hS_top_mem i₀)
  have hℱ₀_init : ℱ₀ = Fintype.piFinset fun _ : Fin d ↦ colexInitSeg n r m :=
    eq_piFinset_colexInitSeg_of_tupleColexRanks_eq_piFinset_Iic hℱ₀_sz hm_le_ch hL_eq
  have hshad₀_kk : #(tupleShadow ℱ₀) = (kruskalKatonaNat n r m) ^ d := by
    rw [hℱ₀_init]
    exact card_tupleShadow_piFinset_colexInitSeg hm_le_ch
  have hk_pow : ((kruskalKatonaNat n r m : ℝ)) ^ d = (Ring.choose x (r - 1)) ^ d := by
    calc ((kruskalKatonaNat n r m : ℝ)) ^ d
        = (((kruskalKatonaNat n r m) ^ d : ℕ) : ℝ) := by push_cast; rfl
      _ = (#(tupleShadow ℱ) : ℝ) := by rw [← hshad₀_kk, hshad₀_eq]
      _ = (Ring.choose x (r - 1)) ^ d := hshadow
  have hk_eq : Ring.choose x (r - 1) = (kruskalKatonaNat n r m : ℝ) :=
    ((pow_left_inj₀ (Nat.cast_nonneg _) (choose_pred_nonneg_of_ge hr1 hx) (by omega : d ≠ 0)).mp
      hk_pow).symm
  obtain ⟨t, hrt, hxt⟩ := exists_nat_eq_of_choose_eq_nat hr hx hm_eq.symm hk_eq
  have hm_eq_ch : (m : ℕ) = t.choose r := by
    have hreal : ((m : ℕ) : ℝ) = (t.choose r : ℝ) := by
      rw [← Ring.choose_natCast, ← hxt]
      exact hm_eq
    exact Nat.cast_injective hreal
  have htn : t ≤ n := by
    by_contra hgt
    push Not at hgt
    by_cases hrn : r ≤ n
    · have hlt_real : Ring.choose (n : ℝ) r < Ring.choose (t : ℝ) r :=
        (strictMonoOn_choose_real hr1)
          (Set.mem_Ici.mpr (by exact_mod_cast (Nat.sub_le r 1).trans hrn))
          (Set.mem_Ici.mpr (by exact_mod_cast (Nat.sub_le r 1).trans hrt))
          (by exact_mod_cast hgt)
      rw [Ring.choose_natCast, Ring.choose_natCast] at hlt_real
      have hlt_nat : n.choose r < t.choose r := by exact_mod_cast hlt_real
      omega
    · have hzero : n.choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hpos_ch : 0 < t.choose r := Nat.choose_pos hrt
      omega
  let Z₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < t
  have hZ₀_card : #Z₀ = t := by
    have hZ₀_eq : Z₀ = (Finset.univ : Finset (Fin t)).image (Fin.castLE htn) := by
      ext i
      simp only [Z₀, mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hZ₀_eq, card_image_of_injective _ (Fin.castLE_injective htn), card_univ, Fintype.card_fin]
  have hℱ₀_prod : ℱ₀ = tuplePowersetCard r (fun _ : Fin d ↦ Z₀) := by
    rw [hℱ₀_init, tuplePowersetCard_def, hm_eq_ch, colexInitSeg_choose_eq_powersetCard htn]
  have hshad'_eq : #(tupleShadow ℱ') = (t.choose (r - 1)) ^ d := by
    have hreal : (#(tupleShadow ℱ) : ℝ) = (((t.choose (r - 1)) ^ d : ℕ) : ℝ) := by
      rw [hshadow, hxt, Ring.choose_natCast, Nat.cast_pow]
    rw [hℱ'_shad]
    exact Nat.cast_injective hreal
  obtain ⟨Z, hZt, hℱ'_eq⟩ :=
    hℱ₀_rig t hr hrt hshad'_eq ⟨fun _ ↦ Z₀, fun _ ↦ hZ₀_card, hℱ₀_prod⟩
  refine ⟨t, hrt, hxt, fun i ↦ (Z i).map emb, fun i ↦ ?_, hℱ'_prod Z hℱ'_eq⟩
  rw [card_map, hZt i]

/-- Product rigidity of the multidimensional Kruskal–Katona inequality: for `1 ≤ r`, any real
`x ≥ r` satisfying `2 ≤ r ∨ d ≤ 1 ∨ x = 1`, and any finite $d$-dimensional $r$-uniform family
`ℱ` with `(#ℱ : ℝ) = (Ring.choose x r) ^ d` and
`(#(tupleShadow ℱ) : ℝ) = (Ring.choose x (r - 1)) ^ d`, there exist subsets
`Y : Fin d → Finset α` of cardinality `⌊x⌋₊` such that `ℱ = tuplePowersetCard r Y` (and if
`1 ≤ d`, `x` is itself the natural number `⌊x⌋₊`). -/
theorem main_theorem_eq {α : Type*} [DecidableEq α] {d r : ℕ} (hr : 1 ≤ r)
    {x : ℝ} (hreg : 2 ≤ r ∨ d ≤ 1 ∨ x = 1)
    {ℱ : Finset (Fin d → Finset α)} (hℱ : IsTupleSized ℱ r)
    (hx : (r : ℝ) ≤ x) (hcard : (#ℱ : ℝ) = (Ring.choose x r) ^ d)
    (hshadow : (#(tupleShadow ℱ) : ℝ) = (Ring.choose x (r - 1)) ^ d) :
    (1 ≤ d → x = (⌊x⌋₊ : ℝ)) ∧
      ∃ Y : Fin d → Finset α, (∀ i : Fin d, #(Y i) = ⌊x⌋₊) ∧ ℱ = tuplePowersetCard r Y := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨fun h ↦ (Nat.not_succ_le_zero 0 h).elim, Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    have hℱ_ne : ℱ.Nonempty := card_pos.mp (by
      have : (#ℱ : ℝ) = 1 := by simpa using hcard
      have hc : #ℱ = 1 := by exact_mod_cast this
      omega)
    exact eq_tuplePowersetCard_of_dim_zero hℱ_ne
  · rcases eq_or_lt_of_le hr with rfl | hr2
    · rcases hreg with hr2 | hd1 | rfl
      · omega
      · have hd_eq : d = 1 := by omega
        subst hd_eq
        have hx_eq : x = (#ℱ : ℝ) := by simpa [Ring.choose_one_right] using hcard.symm
        have hfl : ⌊x⌋₊ = #ℱ := by rw [hx_eq, Nat.floor_natCast]
        obtain ⟨hY_card, hℱ_eq⟩ := eq_tuplePowersetCard_of_dim_one_r_one hℱ
        exact ⟨fun _ ↦ by rw [hfl, hx_eq], fun _ ↦ ℱ.biUnion (fun S ↦ S 0),
          fun _ ↦ by rw [hY_card, hfl], hℱ_eq⟩
      · have hcard1 : #ℱ = 1 := by
          have : (#ℱ : ℝ) = 1 := by simpa [Ring.choose_one_right] using hcard
          exact_mod_cast this
        have hfl1 : ⌊(1 : ℝ)⌋₊ = 1 := by norm_num
        obtain ⟨Y, hY1, hℱ_eq⟩ := eq_tuplePowersetCard_of_r_one_card_one hℱ hcard1
        exact ⟨fun _ ↦ by simp [hfl1], Y, fun i ↦ by rw [hY1 i, hfl1], hℱ_eq⟩
    · obtain ⟨t, -, rfl, Y, hYt, hℱ_eq⟩ :=
        main_theorem_eq_core hd hr2 hℱ hx hcard hshadow
      have hfl : ⌊(t : ℝ)⌋₊ = t := Nat.floor_natCast t
      exact ⟨fun _ ↦ by rw [hfl], Y, fun i ↦ by rw [hYt i, hfl], hℱ_eq⟩

/-- Existential product-family form of equality rigidity: under `1 ≤ r` and
`2 ≤ r ∨ d ≤ 1 ∨ x = 1`, equality in `main_theorem_ineq` holds only if
`ℱ = tuplePowersetCard r Y` (`∏ i, (Y i).powersetCard r`) for some `Y : Fin d → Finset α`. -/
theorem main_theorem_eq_exists_product {α : Type*} [DecidableEq α] {d r : ℕ} (hr : 1 ≤ r)
    {x : ℝ} (hreg : 2 ≤ r ∨ d ≤ 1 ∨ x = 1)
    {ℱ : Finset (Fin d → Finset α)} (hℱ : IsTupleSized ℱ r)
    (hx : (r : ℝ) ≤ x) (hcard : (#ℱ : ℝ) = (Ring.choose x r) ^ d)
    (hshadow : (#(tupleShadow ℱ) : ℝ) = (Ring.choose x (r - 1)) ^ d) :
    ∃ Y : Fin d → Finset α, ℱ = tuplePowersetCard r Y := by
  obtain ⟨-, Y, -, hℱ_eq⟩ := main_theorem_eq hr hreg hℱ hx hcard hshadow
  exact ⟨Y, hℱ_eq⟩

/-- Equality characterization for `2 ≤ r` (requiring no auxiliary dimension or `x = 1`
side-condition): if `(#ℱ : ℝ) = (Ring.choose x r) ^ d` and
`(#(tupleShadow ℱ) : ℝ) = (Ring.choose x (r - 1)) ^ d`, then `ℱ = tuplePowersetCard r Y` with
`#(Y i) = ⌊x⌋₊` for all `i : Fin d`, and `x = (⌊x⌋₊ : ℝ)` whenever `1 ≤ d`. -/
theorem main_theorem_eq_of_two_le {α : Type*} [DecidableEq α] {d r : ℕ} (hr : 2 ≤ r)
    {ℱ : Finset (Fin d → Finset α)} (hℱ : IsTupleSized ℱ r)
    {x : ℝ} (hx : (r : ℝ) ≤ x) (hcard : (#ℱ : ℝ) = (Ring.choose x r) ^ d)
    (hshadow : (#(tupleShadow ℱ) : ℝ) = (Ring.choose x (r - 1)) ^ d) :
    (1 ≤ d → x = (⌊x⌋₊ : ℝ)) ∧
      ∃ Y : Fin d → Finset α, (∀ i : Fin d, #(Y i) = ⌊x⌋₊) ∧ ℱ = tuplePowersetCard r Y :=
  main_theorem_eq (by omega) (Or.inl hr) hℱ hx hcard hshadow

/-- Two-way characterization of shadow equality for `1 ≤ d` and `1 ≤ r` in the non-degenerate
regime `2 ≤ r ∨ d ≤ 1 ∨ x = 1`: equality `(#(tupleShadow ℱ) : ℝ) = (Ring.choose x (r - 1)) ^ d`
holds if and only if `x` is an integer (`x = (⌊x⌋₊ : ℝ)`) and `ℱ = tuplePowersetCard r Y` for
subsets `Y : Fin d → Finset α` all of cardinality `⌊x⌋₊`. -/
theorem main_theorem_eq_iff {α : Type*} [DecidableEq α] {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    {x : ℝ} (hreg : 2 ≤ r ∨ d ≤ 1 ∨ x = 1)
    {ℱ : Finset (Fin d → Finset α)} (hℱ : IsTupleSized ℱ r)
    (hx : (r : ℝ) ≤ x) (hcard : (#ℱ : ℝ) = (Ring.choose x r) ^ d) :
    (#(tupleShadow ℱ) : ℝ) = (Ring.choose x (r - 1)) ^ d ↔
      x = (⌊x⌋₊ : ℝ) ∧
        ∃ Y : Fin d → Finset α, (∀ i : Fin d, #(Y i) = ⌊x⌋₊) ∧ ℱ = tuplePowersetCard r Y := by
  constructor
  · intro hshad
    obtain ⟨hx_int, hY⟩ := main_theorem_eq hr hreg hℱ hx hcard hshad
    exact ⟨hx_int hd, hY⟩
  · rintro ⟨hx_int, Y, hY_card, rfl⟩
    have hr_le_fl : r ≤ ⌊x⌋₊ := by
      exact_mod_cast (hx_int ▸ hx : (r : ℝ) ≤ (⌊x⌋₊ : ℝ))
    have hY_ge : ∀ i : Fin d, r ≤ #(Y i) := fun i ↦ (hY_card i).symm ▸ hr_le_fl
    rw [card_tupleShadow_tuplePowersetCard hr hY_ge]
    simp only [hY_card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Nat.cast_pow, ← Ring.choose_natCast, ← hx_int]

end Equality

/-! ### 4. Concrete Multidimensional Tightness and Strictness Witnesses -/

section Witnesses

/-- Concrete non-degenerate `d = 2, r = 2` witnesses on `Fin 4` at `x = 3` (`#ℱ = 9`):
exhibits both a product family `ℱ_eq` attaining exact shadow equality `#(tupleShadow ℱ_eq) = 9`
and a non-product star-product family `ℱ_strict` of the same size `#ℱ_strict = 9` with strictly
larger shadow `#(tupleShadow ℱ_strict) = 16 > 9`. -/
theorem exists_main_theorem_witness :
    ∃ (ℱ_eq ℱ_strict : Finset (Fin 2 → Finset (Fin 4))),
      IsTupleSized ℱ_eq 2 ∧ IsTupleSized ℱ_strict 2 ∧
      (#ℱ_eq : ℝ) = (Ring.choose (3 : ℝ) 2) ^ 2 ∧
      (#ℱ_strict : ℝ) = (Ring.choose (3 : ℝ) 2) ^ 2 ∧
      (#(tupleShadow ℱ_eq) : ℝ) = (Ring.choose (3 : ℝ) 1) ^ 2 ∧
      (Ring.choose (3 : ℝ) 1) ^ 2 < (#(tupleShadow ℱ_strict) : ℝ) := by
  let Y₀ : Finset (Fin 4) := {0, 1, 2}
  let 𝒜_star : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {0, 3}}
  let ℱ_eq : Finset (Fin 2 → Finset (Fin 4)) := tuplePowersetCard 2 (fun _ : Fin 2 ↦ Y₀)
  let ℱ_strict : Finset (Fin 2 → Finset (Fin 4)) := Fintype.piFinset fun _ : Fin 2 ↦ 𝒜_star
  have hch32 : Ring.choose (3 : ℝ) 2 = 3 := by
    rw [← Nat.cast_ofNat, Ring.choose_natCast]; norm_num
  have hch31 : Ring.choose (3 : ℝ) 1 = 3 := by
    rw [Ring.choose_one_right]
  have hY₀_card : #Y₀ = 3 := by decide
  have h𝒜_card : #𝒜_star = 3 := by decide
  have h𝒜_sz : ∀ A ∈ 𝒜_star, #A = 2 := by decide
  have h𝒜_shad_card : #(∂ 𝒜_star) = 4 := by decide
  refine ⟨ℱ_eq, ℱ_strict, isTupleSized_tuplePowersetCard 2 _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isTupleSized_iff]
    intro S hS i
    exact h𝒜_sz (S i) (Fintype.mem_piFinset.mp hS i)
  · have hc : #ℱ_eq = 9 := by
      rw [card_tuplePowersetCard]; simp [hY₀_card]
    rw [hc, hch32]; norm_num
  · have hc : #ℱ_strict = 9 := by
      rw [Fintype.card_piFinset]; simp [h𝒜_card]
    rw [hc, hch32]; norm_num
  · have hc : #(tupleShadow ℱ_eq) = 9 := by
      rw [card_tupleShadow_tuplePowersetCard (by omega : 1 ≤ 2) (fun _ ↦ by rw [hY₀_card]; omega)]
      simp [hY₀_card]
    rw [hc, hch31]; norm_num
  · have hc : #(tupleShadow ℱ_strict) = 16 := by
      rw [tupleShadow_piFinset_eq 2 𝒜_star, Fintype.card_piFinset]
      simp [h𝒜_shad_card]
    rw [hc, hch31]; norm_num

end Witnesses

end Papers.arxiv_1009_2375
