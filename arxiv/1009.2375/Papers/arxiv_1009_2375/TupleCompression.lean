module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Multidimensional
   Kruskal-Katona theorem", arXiv:1009.2375 (v2), https://arxiv.org/abs/1009.2375. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1009_2375.ColexRanks

/-!
# Coordinatewise Colexicographic Compression of Multidimensional Families

This module formalizes elementary $1$-section colexicographic compression (`coordCompress`), the
coordinatewise colexicographic rank weight (`tupleWeight`), and the colexicographic compression
existence theorem (`tupleCompression_exists`, `\label{compression_lemma}`) for Boris Bukh's
multidimensional Kruskal–Katona theorem (`arXiv:1009.2375v2`), building on
`Papers.«arxiv-1009.2375».ColexRanks` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1009.2375».coordCompress`, `coordCompress_def`, `mem_coordCompress`,
  `card_coordSection_le_choose`, `isTupleSized_coordCompress`, `coordSection_coordCompress`,
  `image_update_empty_coordCompress`, `card_coordCompress`: elementary $1$-section compression
  along coordinate `i` and its uniformity, section, and cardinality preservation properties.
- `Papers.«arxiv-1009.2375».card_coordSection_tupleShadow_coordCompress_le`,
  `image_update_empty_tupleShadow_subset`, `card_tupleShadow_coordCompress_le`: shadow size
  non-increase under $1$-section compression via the $1$-dimensional Kruskal–Katona inequality.
- `Papers.«arxiv-1009.2375».tupleWeight`, `tupleWeight_def`, `tupleWeight_coordCompress_lt`:
  total coordinatewise colexicographic rank weight and its strict decrease under nontrivial
  compression.
- `Papers.«arxiv-1009.2375».tupleCompression_exists`: every `r`-uniform family `ℱ` on `Fin n`
  admits a colexicographically monotone `r`-uniform family `ℱ₀` of equal cardinality and at most
  equal multidimensional shadow cardinality.

## Source correspondence

From `kkmultidim.tex` (`arXiv:1009.2375v2`):

- Compression operator `\Delta` and proof of Lemma 2 (`\label{compression_lemma}` and
  `\label{compression_lemma_proof}`): `coordCompress`, `card_tupleShadow_coordCompress_le`,
  `tupleWeight`, `tupleWeight_coordCompress_lt`, `tupleCompression_exists`.
-/

public section

namespace Papers.arxiv_1009_2375

open Finset
open scoped FinsetFamily

section TupleCompression

/-- Elementary `1`-section colexicographic compression along coordinate `i`: replaces each
`1`-section `coordSection ℱ i S` by the colexicographic initial segment of the same cardinality.
-/
def coordCompress {n d : ℕ} (r : ℕ) (i : Fin d) (ℱ : Finset (Fin d → Finset (Fin n))) :
    Finset (Fin d → Finset (Fin n)) :=
  (ℱ.image fun T ↦ Function.update T i ∅).biUnion fun S ↦
    (colexInitSeg n r #(coordSection ℱ i S)).image (Function.update S i)

/-- Definitional unfolding of `coordCompress`. -/
theorem coordCompress_def {n d : ℕ} (r : ℕ) (i : Fin d)
    (ℱ : Finset (Fin d → Finset (Fin n))) :
    coordCompress r i ℱ =
      (ℱ.image fun T ↦ Function.update T i ∅).biUnion fun S ↦
        (colexInitSeg n r #(coordSection ℱ i S)).image (Function.update S i) := by
  rfl

/-- Every `1`-section of an `r`-uniform family on `Fin n` has cardinality at most `n.choose r`.
-/
theorem card_coordSection_le_choose {n d r : ℕ} {ℱ : Finset (Fin d → Finset (Fin n))}
    (hℱ : IsTupleSized ℱ r) (i : Fin d) (S : Fin d → Finset (Fin n)) :
    #(coordSection ℱ i S) ≤ n.choose r := by
  have hsub : coordSection ℱ i S ⊆ (univ : Finset (Fin n)).powersetCard r := fun B hB ↦ by
    refine mem_powersetCard_univ.mpr ?_
    simpa using isTupleSized_iff.mp hℱ (mem_coordSection.mp hB) i
  simpa [card_powersetCard] using card_le_card hsub

/-- Membership characterization for elementary `1`-section compression `coordCompress r i ℱ`. -/
theorem mem_coordCompress {n d r : ℕ} {i : Fin d} {ℱ : Finset (Fin d → Finset (Fin n))}
    {T : Fin d → Finset (Fin n)} :
    T ∈ coordCompress r i ℱ ↔
      T i ∈ colexInitSeg n r #(coordSection ℱ i T) ∧
        ∃ U ∈ ℱ, ∀ j ≠ i, U j = T j := by
  rw [coordCompress_def]
  simp only [mem_biUnion, mem_image]
  constructor
  · rintro ⟨S, ⟨U, hU, rfl⟩, A, hA, hTeq⟩
    have hagree : ∀ j ≠ i, U j = T j := fun j hj ↦ by
      have := congrArg (fun f ↦ f j) hTeq
      simpa [Function.update_of_ne hj] using this
    have hTi : T i = A := by
      have := congrArg (fun f ↦ f i) hTeq
      simpa using this.symm
    have hsec : coordSection ℱ i (Function.update U i ∅) = coordSection ℱ i T :=
      coordSection_congr fun j hj ↦ by rw [Function.update_of_ne hj, hagree j hj]
    exact ⟨hTi ▸ (hsec ▸ hA), U, hU, hagree⟩
  · rintro ⟨hTi, U, hU, hagree⟩
    refine ⟨Function.update U i ∅, ⟨U, hU, rfl⟩, T i, ?_, ?_⟩
    · have hsec : coordSection ℱ i (Function.update U i ∅) = coordSection ℱ i T :=
        coordSection_congr fun j hj ↦ by rw [Function.update_of_ne hj, hagree j hj]
      rwa [hsec]
    · exact funext fun j ↦
        if hji : j = i then by subst hji; simp else by simp [hji, hagree j hji]

/-- Elementary `1`-section compression preserves `r`-uniformity (`IsTupleSized`). -/
theorem isTupleSized_coordCompress {n d r : ℕ} (i : Fin d)
    {ℱ : Finset (Fin d → Finset (Fin n))} (hℱ : IsTupleSized ℱ r) :
    IsTupleSized (coordCompress r i ℱ) r := by
  rw [isTupleSized_iff]
  intro T hT j
  obtain ⟨hTi, U, hU, hagree⟩ := mem_coordCompress.mp hT
  by_cases hji : j = i
  · subst hji; exact (mem_colexInitSeg.mp hTi).1
  · rw [← hagree j hji]; exact isTupleSized_iff.mp hℱ hU j

/-- The `1`-section of `coordCompress r i ℱ` at `S` along `i` is `colexInitSeg n r` of the same
cardinality as `coordSection ℱ i S`. -/
theorem coordSection_coordCompress {n d r : ℕ} (i : Fin d)
    (ℱ : Finset (Fin d → Finset (Fin n))) (S : Fin d → Finset (Fin n)) :
    coordSection (coordCompress r i ℱ) i S = colexInitSeg n r #(coordSection ℱ i S) := by
  ext A
  rw [mem_coordSection, mem_coordCompress]
  have hsec : coordSection ℱ i (Function.update S i A) = coordSection ℱ i S :=
    coordSection_congr fun j hj ↦ Function.update_of_ne hj A S
  rw [Function.update_self, hsec]
  constructor
  · rintro ⟨hA, -⟩; exact hA
  · intro hA
    refine ⟨hA, ?_⟩
    have hpos : 0 < #(coordSection ℱ i S) := by
      by_contra h0
      have hz : #(coordSection ℱ i S) = 0 := by omega
      rw [hz] at hA
      have := (mem_colexInitSeg.mp hA).2
      omega
    obtain ⟨B, hB⟩ := card_pos.mp hpos
    exact ⟨Function.update S i B, mem_coordSection.mp hB, fun j hj ↦ by
      rw [Function.update_of_ne hj B S, Function.update_of_ne hj A S]⟩

/-- Elementary `1`-section compression along `i` preserves the projection off coordinate `i`. -/
theorem image_update_empty_coordCompress {n d r : ℕ} (i : Fin d)
    {ℱ : Finset (Fin d → Finset (Fin n))} (hℱ : IsTupleSized ℱ r) :
    (coordCompress r i ℱ).image (fun T ↦ Function.update T i ∅) =
      ℱ.image (fun T ↦ Function.update T i ∅) := by
  ext S
  simp only [mem_image]
  constructor
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨-, U, hU, hagree⟩ := mem_coordCompress.mp hT
    exact ⟨U, hU, funext fun j ↦
      if hji : j = i then by subst hji; simp else by simp [hji, hagree j hji]⟩
  · rintro ⟨U, hU, rfl⟩
    have hpos : 0 < #(coordSection ℱ i U) :=
      card_pos.mpr ⟨U i, mem_coordSection.mpr (by simpa using hU)⟩
    have hle : #(coordSection ℱ i U) ≤ n.choose r := card_coordSection_le_choose hℱ i U
    obtain ⟨A, hA⟩ := card_pos.mp (by rw [card_colexInitSeg_of_le hle]; exact hpos)
    refine ⟨Function.update U i A, mem_coordCompress.mpr ⟨?_, U, hU, fun j hj ↦ by
        rw [Function.update_of_ne hj A U]⟩, ?_⟩
    · have hsec : coordSection ℱ i (Function.update U i A) = coordSection ℱ i U :=
        coordSection_congr fun j hj ↦ Function.update_of_ne hj A U
      simpa [hsec] using hA
    · exact funext fun j ↦ if hji : j = i then by subst hji; simp else by simp [hji]

/-- Elementary `1`-section compression preserves family cardinality. -/
theorem card_coordCompress {n d r : ℕ} (i : Fin d)
    {ℱ : Finset (Fin d → Finset (Fin n))} (hℱ : IsTupleSized ℱ r) :
    #(coordCompress r i ℱ) = #ℱ := by
  rw [card_eq_sum_coordSection (coordCompress r i ℱ) i, image_update_empty_coordCompress i hℱ,
    card_eq_sum_coordSection ℱ i]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [coordSection_coordCompress i ℱ S,
    card_colexInitSeg_of_le (card_coordSection_le_choose hℱ i S)]

/-- Every `1`-section of `tupleShadow (coordCompress r i ℱ)` along `i` has cardinality at most
that of the corresponding `1`-section of `tupleShadow ℱ`. -/
theorem card_coordSection_tupleShadow_coordCompress_le {n d r : ℕ} (i : Fin d)
    {ℱ : Finset (Fin d → Finset (Fin n))} (hℱ : IsTupleSized ℱ r)
    (U' : Fin d → Finset (Fin n)) :
    #(coordSection (tupleShadow (coordCompress r i ℱ)) i U') ≤
      #(coordSection (tupleShadow ℱ) i U') := by
  by_cases hne : (coordSection (tupleShadow (coordCompress r i ℱ)) i U').Nonempty
  · have hS_exists : ∀ B ∈ coordSection (tupleShadow (coordCompress r i ℱ)) i U',
        ∃ S : Fin d → Finset (Fin n),
          S i = ∅ ∧ (∀ j ≠ i, U' j ∈ ∂ ({S j} : Finset (Finset (Fin n)))) ∧
            B ∈ ∂ (colexInitSeg n r #(coordSection ℱ i S)) := fun B hB ↦ by
      obtain ⟨S, hSi, hU'S, hBshad⟩ := mem_coordSection_tupleShadow_iff.mp hB
      exact ⟨S, hSi, hU'S, (coordSection_coordCompress i ℱ S) ▸ hBshad⟩
    let cand : Finset (Fin d → Finset (Fin n)) :=
      ((coordCompress r i ℱ).image fun T ↦ Function.update T i ∅).filter fun S ↦
        ∀ j ≠ i, U' j ∈ ∂ ({S j} : Finset (Finset (Fin n)))
    have mkCand : ∀ {S : Fin d → Finset (Fin n)}, S i = ∅ →
        (∀ j ≠ i, U' j ∈ ∂ ({S j} : Finset (Finset (Fin n)))) →
        (∃ A, A ∈ colexInitSeg n r #(coordSection ℱ i S)) → S ∈ cand := by
      rintro S hSi hU'S ⟨A, hA⟩
      have hmem : Function.update S i A ∈ coordCompress r i ℱ :=
        mem_coordSection.mp ((coordSection_coordCompress i ℱ S).symm ▸ hA)
      refine mem_filter.mpr ⟨mem_image.mpr ⟨Function.update S i A, hmem, funext fun j ↦ ?_⟩, hU'S⟩
      by_cases hji : j = i
      · subst hji; simp [hSi]
      · simp [Function.update_of_ne hji]
    have hcand_ne : cand.Nonempty := by
      obtain ⟨B, hB⟩ := hne
      obtain ⟨S, hSi, hU'S, hBshad⟩ := hS_exists B hB
      obtain ⟨A, hA, -⟩ := mem_shadow_iff.mp hBshad
      exact ⟨S, mkCand hSi hU'S ⟨A, hA⟩⟩
    obtain ⟨S₀, hS₀, hS₀_max⟩ := exists_max_image cand (fun S ↦ #(coordSection ℱ i S)) hcand_ne
    have hS₀_agree : ∀ j ≠ i, U' j ∈ ∂ ({S₀ j} : Finset (Finset (Fin n))) :=
      (mem_filter.mp hS₀).2
    have hsub : coordSection (tupleShadow (coordCompress r i ℱ)) i U' ⊆
        ∂ (colexInitSeg n r #(coordSection ℱ i S₀)) := fun B hB ↦ by
      obtain ⟨S, hSi, hU'S, hBshad⟩ := hS_exists B hB
      obtain ⟨A, hA, -⟩ := mem_shadow_iff.mp hBshad
      exact shadow_mono (colexInitSeg_mono (hS₀_max S (mkCand hSi hU'S ⟨A, hA⟩))) hBshad
    have hsec_sub : ∂ (coordSection ℱ i S₀) ⊆ coordSection (tupleShadow ℱ) i U' := fun B hB ↦
      mem_coordSection_tupleShadow_iff.mpr ⟨Function.update S₀ i ∅, Function.update_self i ∅ S₀,
        fun j hj ↦ by simpa [Function.update_of_ne hj] using hS₀_agree j hj,
        by rwa [coordSection_congr fun j hj ↦ Function.update_of_ne hj ∅ S₀]⟩
    have hS₀_sized : (coordSection ℱ i S₀ : Set (Finset (Fin n))).Sized r := fun A hA ↦ by
      simpa using isTupleSized_iff.mp hℱ (mem_coordSection.mp hA) i
    have hkk := kruskalKatonaNat_le_card_shadow hS₀_sized
    rw [kruskalKatonaNat_def] at hkk
    exact (card_le_card hsub).trans (hkk.trans (card_le_card hsec_sub))
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _

/-- The projection off coordinate `i` of `tupleShadow (coordCompress r i ℱ)` is contained in
that of `tupleShadow ℱ`. -/
theorem image_update_empty_tupleShadow_subset {n d r : ℕ} (i : Fin d)
    {ℱ : Finset (Fin d → Finset (Fin n))} (hℱ : IsTupleSized ℱ r) :
    (tupleShadow (coordCompress r i ℱ)).image (fun T ↦ Function.update T i ∅) ⊆
      (tupleShadow ℱ).image (fun T ↦ Function.update T i ∅) := by
  intro U' hU'
  obtain ⟨T, hT, rfl⟩ := mem_image.mp hU'
  have hT_sec :
      T i ∈ coordSection (tupleShadow (coordCompress r i ℱ)) i (Function.update T i ∅) := by
    rw [mem_coordSection]
    have heq : Function.update (Function.update T i ∅) i (T i) = T := funext fun j ↦
      if hji : j = i then by subst hji; simp else by simp [hji]
    rwa [heq]
  obtain ⟨B, hB⟩ := card_pos.mp ((card_pos.mpr ⟨T i, hT_sec⟩).trans_le
    (card_coordSection_tupleShadow_coordCompress_le i hℱ _))
  refine mem_image.mpr ⟨Function.update (Function.update T i ∅) i B, mem_coordSection.mp hB,
    funext fun j ↦ if hji : j = i then by subst hji; simp else by simp [hji]⟩

/-- Elementary `1`-section compression does not increase multidimensional shadow cardinality. -/
theorem card_tupleShadow_coordCompress_le {n d r : ℕ} (i : Fin d)
    {ℱ : Finset (Fin d → Finset (Fin n))} (hℱ : IsTupleSized ℱ r) :
    #(tupleShadow (coordCompress r i ℱ)) ≤ #(tupleShadow ℱ) := by
  rw [card_eq_sum_coordSection (tupleShadow (coordCompress r i ℱ)) i,
    card_eq_sum_coordSection (tupleShadow ℱ) i]
  exact (sum_le_sum fun U' _ ↦ card_coordSection_tupleShadow_coordCompress_le i hℱ U').trans
    (sum_le_sum_of_subset (image_update_empty_tupleShadow_subset i hℱ))

private lemma sum_rank_colexInitSeg_lt {n r : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : (𝒜 : Set (Finset (Fin n))).Sized r) (hnot : ¬ Colex.IsInitSeg 𝒜 r) :
    ∑ A ∈ colexInitSeg n r #𝒜, (colexRankPNat n r A : ℕ) <
      ∑ A ∈ 𝒜, (colexRankPNat n r A : ℕ) := by
  classical
  let W : Finset (Fin n) → ℕ := fun A ↦ (colexRankPNat n r A : ℕ)
  set 𝒞 := colexInitSeg n r #𝒜
  have hle : #𝒜 ≤ n.choose r := by
    have hsub : 𝒜 ⊆ (univ : Finset (Fin n)).powersetCard r := fun B hB ↦
      mem_powersetCard_univ.mpr (h𝒜 hB)
    simpa [card_powersetCard] using card_le_card hsub
  have hcard_eq : #𝒞 = #𝒜 := card_colexInitSeg_of_le hle
  have hne_diff : (𝒞 \ 𝒜).Nonempty := by
    by_contra he
    have hsub : 𝒞 ⊆ 𝒜 := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp he)
    exact hnot ((eq_of_subset_of_card_le hsub hcard_eq.ge) ▸ isInitSeg_colexInitSeg n r #𝒜)
  have hsub_eq : #(𝒞 \ 𝒜) = #(𝒜 \ 𝒞) := by
    have h1 := card_sdiff_add_card_inter 𝒞 𝒜
    have h2 := card_sdiff_add_card_inter 𝒜 𝒞
    rw [inter_comm] at h2; omega
  have hBne : (𝒜 \ 𝒞).Nonempty := card_pos.mp (by rw [← hsub_eq]; exact card_pos.mpr hne_diff)
  obtain ⟨A₀, hA₀, hmax⟩ := exists_max_image (𝒞 \ 𝒜) W hne_diff
  obtain ⟨B₀, hB₀, hmin⟩ := exists_min_image (𝒜 \ 𝒞) W hBne
  have hlt_AB : W A₀ < W B₀ := by
    rw [mem_sdiff] at hA₀ hB₀
    have hAr : #A₀ = r := (mem_colexInitSeg.mp hA₀.1).1
    have hBr : #B₀ = r := h𝒜 hB₀.1
    have hnot_le : ¬ toColex B₀ ≤ toColex A₀ := fun hle' ↦ by
      rcases hle'.eq_or_lt with heq | hlt
      · exact hA₀.2 (toColex_inj.mp heq ▸ hB₀.1)
      · exact hB₀.2 ((isInitSeg_colexInitSeg n r #𝒜).2 hA₀.1 ⟨hlt, hBr⟩)
    exact (colexRankPNat_lt_iff hAr).mpr (not_le.mp hnot_le)
  have hsum_split : ∀ (X Y : Finset (Finset (Fin n))),
      (∑ A ∈ X, W A) = (∑ A ∈ X \ Y, W A) + (∑ A ∈ X ∩ Y, W A) := fun X Y ↦ by
    rw [← sum_sdiff (inter_subset_left (s₁ := X) (s₂ := Y)), inter_comm]
    have heq : X \ (Y ∩ X) = X \ Y := by ext a; simp
    rw [heq]
  rw [hsum_split 𝒞 𝒜, hsum_split 𝒜 𝒞, inter_comm 𝒜 𝒞, Nat.add_lt_add_iff_right]
  calc
    ∑ A ∈ 𝒞 \ 𝒜, W A ≤ #(𝒞 \ 𝒜) * W A₀ := by
      simpa [Nat.nsmul_eq_mul] using sum_le_card_nsmul (𝒞 \ 𝒜) W (W A₀) hmax
    _ < #(𝒜 \ 𝒞) * W B₀ := by
      rw [hsub_eq]; exact Nat.mul_lt_mul_of_pos_left hlt_AB (card_pos.mpr hBne)
    _ ≤ ∑ B ∈ 𝒜 \ 𝒞, W B := by
      simpa [Nat.nsmul_eq_mul] using card_nsmul_le_sum (𝒜 \ 𝒞) W (W B₀) hmin

/-- Total coordinatewise colexicographic rank weight of a `d`-dimensional family on `Fin n`. -/
def tupleWeight (n r d : ℕ) (ℱ : Finset (Fin d → Finset (Fin n))) : ℕ :=
  ∑ T ∈ ℱ, ∑ j : Fin d, (colexRankPNat n r (T j) : ℕ)

/-- Definitional unfolding of `tupleWeight`. -/
theorem tupleWeight_def (n r d : ℕ) (ℱ : Finset (Fin d → Finset (Fin n))) :
    tupleWeight n r d ℱ = ∑ T ∈ ℱ, ∑ j : Fin d, (colexRankPNat n r (T j) : ℕ) := by
  rfl

/-- Elementary `1`-section compression along `i` strictly decreases `tupleWeight` when some
`1`-section along `i` is not a colexicographic initial segment. -/
theorem tupleWeight_coordCompress_lt {n d r : ℕ} (i : Fin d)
    {ℱ : Finset (Fin d → Finset (Fin n))} (hℱ : IsTupleSized ℱ r)
    (hnot : ∃ S : Fin d → Finset (Fin n), ¬ Colex.IsInitSeg (coordSection ℱ i S) r) :
    tupleWeight n r d (coordCompress r i ℱ) < tupleWeight n r d ℱ := by
  classical
  rw [tupleWeight_def, tupleWeight_def]
  let W : Finset (Fin n) → ℕ := fun A ↦ (colexRankPNat n r A : ℕ)
  have hsec_le : ∀ S : Fin d → Finset (Fin n),
      (∑ A ∈ coordSection (coordCompress r i ℱ) i S, W A) ≤
        ∑ A ∈ coordSection ℱ i S, W A := fun S ↦ by
    rw [coordSection_coordCompress i ℱ S]
    have h𝒜_sz : (coordSection ℱ i S : Set (Finset (Fin n))).Sized r := fun A hA ↦ by
      simpa using isTupleSized_iff.mp hℱ (mem_coordSection.mp hA) i
    by_cases his : Colex.IsInitSeg (coordSection ℱ i S) r
    · rw [← isInitSeg_iff_eq_colexInitSeg.mp his]
    · exact (sum_rank_colexInitSeg_lt h𝒜_sz his).le
  have hsum_decomp : ∀ (𝒢 : Finset (Fin d → Finset (Fin n))),
      (∑ T ∈ 𝒢, ∑ j : Fin d, W (T j)) =
        ∑ S ∈ 𝒢.image (fun T ↦ Function.update T i ∅),
          ((∑ A ∈ coordSection 𝒢 i S, W A) +
            #(coordSection 𝒢 i S) * ∑ j ∈ univ.erase i, W (S j)) := fun 𝒢 ↦ by
    conv_lhs => rw [coordSection_biUnion_eq 𝒢 i, sum_biUnion (coordSection_pairwiseDisjoint 𝒢 i)]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [sum_image fun A₁ _ A₂ _ h ↦ by simpa using congrArg (fun f ↦ f i) h]
    have hsplit_j : ∀ A : Finset (Fin n),
        (∑ j : Fin d, W (Function.update S i A j)) =
          W A + ∑ j ∈ univ.erase i, W (S j) := fun A ↦ by
      rw [← Finset.add_sum_erase univ (fun j ↦ W (Function.update S i A j)) (mem_univ i)]
      simp only [Function.update_self, add_right_inj]
      exact sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (mem_erase.mp hj).1]
    simp_rw [hsplit_j, sum_add_distrib, sum_const, Nat.nsmul_eq_mul]
  rw [hsum_decomp (coordCompress r i ℱ), hsum_decomp ℱ, image_update_empty_coordCompress i hℱ]
  obtain ⟨S₀, hS₀_not⟩ := hnot
  have hS₀_ne : (coordSection ℱ i S₀).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty.mp hne] at hS₀_not
    exact hS₀_not Colex.isInitSeg_empty
  refine sum_lt_sum (fun S _ ↦ ?_) ?_
  · rw [coordSection_coordCompress i ℱ S,
      card_colexInitSeg_of_le (card_coordSection_le_choose hℱ i S),
      ← coordSection_coordCompress i ℱ S]
    exact Nat.add_le_add_right (hsec_le S) _
  · obtain ⟨A₀, hA₀⟩ := hS₀_ne
    refine ⟨Function.update S₀ i ∅, mem_image.mpr ⟨Function.update S₀ i A₀,
      mem_coordSection.mp hA₀, funext fun j ↦
        if hji : j = i then by subst hji; simp else by simp [hji]⟩, ?_⟩
    have hcongr_c : coordSection (coordCompress r i ℱ) i (Function.update S₀ i ∅) =
        coordSection (coordCompress r i ℱ) i S₀ :=
      coordSection_congr fun j hj ↦ Function.update_of_ne hj ∅ S₀
    have hcongr_f : coordSection ℱ i (Function.update S₀ i ∅) = coordSection ℱ i S₀ :=
      coordSection_congr fun j hj ↦ Function.update_of_ne hj ∅ S₀
    have hS₀_sz : (coordSection ℱ i S₀ : Set (Finset (Fin n))).Sized r := fun A hA ↦ by
      simpa using isTupleSized_iff.mp hℱ (mem_coordSection.mp hA) i
    rw [hcongr_c, hcongr_f, coordSection_coordCompress i ℱ S₀,
      card_colexInitSeg_of_le (card_coordSection_le_choose hℱ i S₀)]
    exact Nat.add_lt_add_right (sum_rank_colexInitSeg_lt hS₀_sz hS₀_not) _

/-- Every `r`-uniform `d`-dimensional family `ℱ` on `Fin n` can be compressed to a
colexicographically monotone `r`-uniform family `ℱ₀` of the same cardinality and at most equal
multidimensional shadow cardinality. -/
theorem tupleCompression_exists {n d r : ℕ}
    (ℱ : Finset (Fin d → Finset (Fin n))) (hℱ : IsTupleSized ℱ r) :
    ∃ ℱ₀ : Finset (Fin d → Finset (Fin n)),
      IsTupleSized ℱ₀ r ∧ IsTupleColexMonotone ℱ₀ r ∧
      #ℱ₀ = #ℱ ∧ #(tupleShadow ℱ₀) ≤ #(tupleShadow ℱ) := by
  classical
  have hrec : ∀ (w : ℕ) (𝒢 : Finset (Fin d → Finset (Fin n))),
      tupleWeight n r d 𝒢 = w → IsTupleSized 𝒢 r →
      ∃ ℱ₀ : Finset (Fin d → Finset (Fin n)),
        IsTupleSized ℱ₀ r ∧ IsTupleColexMonotone ℱ₀ r ∧
        #ℱ₀ = #𝒢 ∧ #(tupleShadow ℱ₀) ≤ #(tupleShadow 𝒢) := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro 𝒢 hw h𝒢
      by_cases hmono : IsTupleColexMonotone 𝒢 r
      · exact ⟨𝒢, h𝒢, hmono, rfl, le_rfl⟩
      · rw [isTupleColexMonotone_def] at hmono
        push Not at hmono
        obtain ⟨i, S, hS⟩ := hmono
        let 𝒢' := coordCompress r i 𝒢
        have hw_lt : tupleWeight n r d 𝒢' < w :=
          hw ▸ tupleWeight_coordCompress_lt i h𝒢 ⟨S, hS⟩
        obtain ⟨ℱ₀, hℱ₀_sz, hℱ₀_mono, hℱ₀_card, hℱ₀_shad⟩ :=
          ih (tupleWeight n r d 𝒢') hw_lt 𝒢' rfl (isTupleSized_coordCompress i h𝒢)
        exact ⟨ℱ₀, hℱ₀_sz, hℱ₀_mono, hℱ₀_card.trans (card_coordCompress i h𝒢),
          hℱ₀_shad.trans (card_tupleShadow_coordCompress_le i h𝒢)⟩
  exact hrec (tupleWeight n r d ℱ) ℱ rfl hℱ

end TupleCompression

end Papers.arxiv_1009_2375
