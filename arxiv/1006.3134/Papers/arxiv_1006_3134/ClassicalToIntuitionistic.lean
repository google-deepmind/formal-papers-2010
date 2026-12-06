module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaustuv Chaudhuri, "Classical and
   Intuitionistic Subexponential Logics are Equally Expressive", arXiv:1006.3134v1,
   https://arxiv.org/abs/1006.3134. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1006_3134.ClassicalToIntuitionisticBase

/-!
# Focal Adequacy of Classical in Intuitionistic Subexponential Logic (Theorem 12, Section 4.1)

This module completes Section 4.1 of the paper (`main.tex:1095-1234`): it lifts the focused-phase
bijections of `ClassicalToIntuitionisticBase` to an exact synthetic-rule bijection
(`cSynthRuleEquivI`), proves Theorem 12 (`cslToIslFocallyAdequate`) and its open-derivation,
closed-proof, and raw-calculus adequacy consequences, instantiates Corollary 13 for MALL, CLL/ILL,
and CL/IL (`main.tex:1215-1227`), and provides compiling counterexamples under standard Lean axioms
showing why the naive extension `(!_z p)^= = !_z p` breaks both focal adequacy (MALL) and global
adequacy (CLL).

## Main results

- `cslToIslFocallyAdequate`: Theorem 12 (`main.tex:1095-1098`) on full polarised syntax.
- `cslToIslLiteralRuleEquiv`: literal Definition 10 synthetic-rule bijection on strictly
  polarity-switching sequents.
- `cslToIslOpenDerivEquiv`, `cslToIslOpenDerivLeavesRel`, `cslToIslSynthProofEquiv`,
  `cslToIsl_globallyAdequate`, `cslToIsl_rawProof_iff`: adequacy hierarchy for Theorem 12.
- `mallCslToIslFocallyAdequate`, `cllCslToIslFocallyAdequate`, `clCslToIslFocallyAdequate`:
  Corollary 13 (`main.tex:1215-1222`).
- `naiveBangPos_fails_focal_adequacy_mall`, `naiveBangPos_fails_global_adequacy_cll`: compiling
  counterexamples for the naive extension `(!_z p)^= = !_z p`.
- `mall_cslToIsl_strict_witness`: concrete non-degenerate witness on a strictly polarity-switching
  MALL theorem.
-/

public section

namespace Papers.arxiv_1006_3134

universe u v w

/-! ### Synthetic rule bijection and Theorem 12 (`main.tex:1095-1227`) -/

section MainTheorem

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

/-- Decode a negative selection from `encLPList Γ` back into a negative selection from `Γ`. -/
private def selNegFromEncLP {z : sig.Z} :
    ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)}
      {N' : INeg sig.Z (CslToIslPA PA NA) (CslToIslNA NA)} {r},
      Select (z, INPlus.neg N') (encLPList sig Γ) r →
      Σ (N : CNeg sig.Z PA NA) (Γ' : List (sig.Z × CNPlus sig.Z PA NA)),
        Select (z, CNPlus.neg N) Γ Γ' ×
          PLift (N' = c2iNeg (encLF sig N)) × PLift (r = encLPList sig Γ')
  | [], _, _, s => nomatch s
  | (_, .neg N) :: Γ, _, _, .here _ => ⟨N, Γ, .here Γ, ⟨rfl⟩, ⟨rfl⟩⟩
  | (z', .patom q) :: _, _, _, .there _ s =>
      let res := selNegFromEncLP s
      ⟨res.1, (z', .patom q) :: res.2.1, .there _ res.2.2.1, res.2.2.2.1,
        ⟨congrArg (Prod.map id (encLP sig) (z', .patom q) :: ·) res.2.2.2.2.down⟩⟩
  | (z', .neg M) :: _, _, _, .there _ s =>
      let res := selNegFromEncLP s
      ⟨res.1, (z', .neg M) :: res.2.1, .there _ res.2.2.1, res.2.2.2.1,
        ⟨congrArg (Prod.map id (encLP sig) (z', .neg M) :: ·) res.2.2.2.2.down⟩⟩

private theorem selNegFromEncLP_map {z : sig.Z} {N : CNeg sig.Z PA NA} :
    ∀ {Γ Γ' : List (sig.Z × CNPlus sig.Z PA NA)} (s : Select (z, CNPlus.neg N) Γ Γ'),
      selNegFromEncLP (s.map (Prod.map id (encLP sig))) = ⟨N, Γ', s, ⟨rfl⟩, ⟨rfl⟩⟩
  | [], _, s => nomatch s
  | _ :: _, _, .here _ => rfl
  | (z', .patom q) :: _, _, .there _ s => by
      have ih := selNegFromEncLP_map s
      have hDef : selNegFromEncLP
          ((Select.there (z', CNPlus.patom q) s).map (Prod.map id (encLP sig))) =
        let res := selNegFromEncLP (s.map (Prod.map id (encLP sig)))
        ⟨res.1, (z', .patom q) :: res.2.1, .there _ res.2.2.1, res.2.2.2.1,
          ⟨congrArg (Prod.map id (encLP sig) (z', .patom q) :: ·) res.2.2.2.2.down⟩⟩ := rfl
      rw [hDef, ih]
  | (z', .neg M) :: _, _, .there _ s => by
      have ih := selNegFromEncLP_map s
      have hDef : selNegFromEncLP
          ((Select.there (z', CNPlus.neg M) s).map (Prod.map id (encLP sig))) =
        let res := selNegFromEncLP (s.map (Prod.map id (encLP sig)))
        ⟨res.1, (z', .neg M) :: res.2.1, .there _ res.2.2.1, res.2.2.2.1,
          ⟨congrArg (Prod.map id (encLP sig) (z', .neg M) :: ·) res.2.2.2.2.down⟩⟩ := rfl
      rw [hDef, ih]

private theorem selNegFromEncLP_roundtrip {z : sig.Z} :
    ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)}
      {N' : INeg sig.Z (CslToIslPA PA NA) (CslToIslNA NA)} {r}
      (s : Select (z, INPlus.neg N') (encLPList sig Γ) r),
      let res := selNegFromEncLP s
      (⟨c2iNeg (encLF sig res.1), encLPList sig res.2.1,
        res.2.2.1.map (Prod.map id (encLP sig))⟩ :
        Σ M l', Select (z, INPlus.neg M) (encLPList sig Γ) l') = ⟨N', r, s⟩
  | [], _, _, s => nomatch s
  | (_, .neg _) :: _, _, _, .here _ => rfl
  | (z', .patom q) :: Γ, N', _, .there _ s => by
      have ih := selNegFromEncLP_roundtrip s
      change (let res := selNegFromEncLP s
        (⟨c2iNeg (encLF sig res.1), encLPList sig ((z', CNPlus.patom q) :: res.2.1),
          (Select.there (z', CNPlus.patom q) res.2.2.1).map (Prod.map id (encLP sig))⟩ :
          Σ M l', Select (z, INPlus.neg M) (encLPList sig ((z', .patom q) :: Γ)) l')) = _
      rcases hq : selNegFromEncLP s with ⟨N, Γ', s', ⟨hN⟩, ⟨hEq⟩⟩
      rw [hq] at ih
      have ih' : (⟨c2iNeg (encLF sig N), encLPList sig Γ',
          s'.map (Prod.map id (encLP sig))⟩ :
          Σ M l', Select (z, INPlus.neg M) (encLPList sig Γ) l') = ⟨N', _, s⟩ := ih
      cases ih'
      rfl
  | (z', .neg M) :: Γ, N', _, .there _ s => by
      have ih := selNegFromEncLP_roundtrip s
      change (let res := selNegFromEncLP s
        (⟨c2iNeg (encLF sig res.1), encLPList sig ((z', CNPlus.neg M) :: res.2.1),
          (Select.there (z', CNPlus.neg M) res.2.2.1).map (Prod.map id (encLP sig))⟩ :
          Σ M' l', Select (z, INPlus.neg M') (encLPList sig ((z', .neg M) :: Γ)) l')) = _
      rcases hq : selNegFromEncLP s with ⟨N, Γ', s', ⟨hN⟩, ⟨hEq⟩⟩
      rw [hq] at ih
      have ih' : (⟨c2iNeg (encLF sig N), encLPList sig Γ',
          s'.map (Prod.map id (encLP sig))⟩ :
          Σ M' l', Select (z, INPlus.neg M') (encLPList sig Γ) l') = ⟨N', _, s⟩ := ih
      cases ih'
      rfl

/-- Decode a negative selection from `encRPList Δ` back into a positive selection from `Δ`. -/
private def selNegFromEncRP {z : sig.Z} :
    ∀ {Δ : List (sig.Z × CPMinus sig.Z PA NA)}
      {N' : INeg sig.Z (CslToIslPA PA NA) (CslToIslNA NA)} {r},
      Select (z, INPlus.neg N') (encRPList sig Δ) r →
      Σ (P : CPos sig.Z PA NA) (Δ' : List (sig.Z × CPMinus sig.Z PA NA)),
        Select (z, CPMinus.pos P) Δ Δ' ×
          PLift (N' = c2iNeg (encRF sig P)) × PLift (r = encRPList sig Δ')
  | [], _, _, s => nomatch s
  | (_, .pos P) :: Δ, _, _, .here _ => ⟨P, Δ, .here Δ, ⟨rfl⟩, ⟨rfl⟩⟩
  | (z', .natom m) :: _, _, _, .there _ s =>
      let res := selNegFromEncRP s
      ⟨res.1, (z', .natom m) :: res.2.1, .there _ res.2.2.1, res.2.2.2.1,
        ⟨congrArg (Prod.map id (encRP sig) (z', .natom m) :: ·) res.2.2.2.2.down⟩⟩
  | (z', .pos Q) :: _, _, _, .there _ s =>
      let res := selNegFromEncRP s
      ⟨res.1, (z', .pos Q) :: res.2.1, .there _ res.2.2.1, res.2.2.2.1,
        ⟨congrArg (Prod.map id (encRP sig) (z', .pos Q) :: ·) res.2.2.2.2.down⟩⟩

private theorem selNegFromEncRP_map {z : sig.Z} {P : CPos sig.Z PA NA} :
    ∀ {Δ Δ' : List (sig.Z × CPMinus sig.Z PA NA)} (s : Select (z, CPMinus.pos P) Δ Δ'),
      selNegFromEncRP (s.map (Prod.map id (encRP sig))) = ⟨P, Δ', s, ⟨rfl⟩, ⟨rfl⟩⟩
  | [], _, s => nomatch s
  | _ :: _, _, .here _ => rfl
  | (z', .natom m) :: _, _, .there _ s => by
      have ih := selNegFromEncRP_map s
      have hDef : selNegFromEncRP
          ((Select.there (z', CPMinus.natom m) s).map (Prod.map id (encRP sig))) =
        let res := selNegFromEncRP (s.map (Prod.map id (encRP sig)))
        ⟨res.1, (z', .natom m) :: res.2.1, .there _ res.2.2.1, res.2.2.2.1,
          ⟨congrArg (Prod.map id (encRP sig) (z', .natom m) :: ·) res.2.2.2.2.down⟩⟩ := rfl
      rw [hDef, ih]
  | (z', .pos Q) :: _, _, .there _ s => by
      have ih := selNegFromEncRP_map s
      have hDef : selNegFromEncRP
          ((Select.there (z', CPMinus.pos Q) s).map (Prod.map id (encRP sig))) =
        let res := selNegFromEncRP (s.map (Prod.map id (encRP sig)))
        ⟨res.1, (z', .pos Q) :: res.2.1, .there _ res.2.2.1, res.2.2.2.1,
          ⟨congrArg (Prod.map id (encRP sig) (z', .pos Q) :: ·) res.2.2.2.2.down⟩⟩ := rfl
      rw [hDef, ih]

private theorem selNegFromEncRP_roundtrip {z : sig.Z} :
    ∀ {Δ : List (sig.Z × CPMinus sig.Z PA NA)}
      {N' : INeg sig.Z (CslToIslPA PA NA) (CslToIslNA NA)} {r}
      (s : Select (z, INPlus.neg N') (encRPList sig Δ) r),
      let res := selNegFromEncRP s
      (⟨c2iNeg (encRF sig res.1), encRPList sig res.2.1,
        res.2.2.1.map (Prod.map id (encRP sig))⟩ :
        Σ M l', Select (z, INPlus.neg M) (encRPList sig Δ) l') = ⟨N', r, s⟩
  | [], _, _, s => nomatch s
  | (_, .pos _) :: _, _, _, .here _ => rfl
  | (z', .natom m) :: Δ, N', _, .there _ s => by
      have ih := selNegFromEncRP_roundtrip s
      change (let res := selNegFromEncRP s
        (⟨c2iNeg (encRF sig res.1), encRPList sig ((z', CPMinus.natom m) :: res.2.1),
          (Select.there (z', CPMinus.natom m) res.2.2.1).map (Prod.map id (encRP sig))⟩ :
          Σ M l', Select (z, INPlus.neg M) (encRPList sig ((z', .natom m) :: Δ)) l')) = _
      rcases hq : selNegFromEncRP s with ⟨P, Δ', s', ⟨hP⟩, ⟨hEq⟩⟩
      rw [hq] at ih
      have ih' : (⟨c2iNeg (encRF sig P), encRPList sig Δ',
          s'.map (Prod.map id (encRP sig))⟩ :
          Σ M l', Select (z, INPlus.neg M) (encRPList sig Δ) l') = ⟨N', _, s⟩ := ih
      cases ih'
      rfl
  | (z', .pos Q) :: Δ, N', _, .there _ s => by
      have ih := selNegFromEncRP_roundtrip s
      change (let res := selNegFromEncRP s
        (⟨c2iNeg (encRF sig res.1), encRPList sig ((z', CPMinus.pos Q) :: res.2.1),
          (Select.there (z', CPMinus.pos Q) res.2.2.1).map (Prod.map id (encRP sig))⟩ :
          Σ M l', Select (z, INPlus.neg M) (encRPList sig ((z', .pos Q) :: Δ)) l')) = _
      rcases hq : selNegFromEncRP s with ⟨P, Δ', s', ⟨hP⟩, ⟨hEq⟩⟩
      rw [hq] at ih
      have ih' : (⟨c2iNeg (encRF sig P), encRPList sig Δ',
          s'.map (Prod.map id (encRP sig))⟩ :
          Σ M l', Select (z, INPlus.neg M) (encRPList sig Δ) l') = ⟨N', _, s⟩ := ih
      cases ih'
      rfl

/-- Decode a negative membership in `encLPList Γ` back into a negative membership in `Γ`. -/
private def memNegFromEncLP {z : sig.Z} :
    ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)}
      {N' : INeg sig.Z (CslToIslPA PA NA) (CslToIslNA NA)},
      MemT (z, INPlus.neg N') (encLPList sig Γ) →
      Σ (N : CNeg sig.Z PA NA), MemT (z, CNPlus.neg N) Γ × PLift (N' = c2iNeg (encLF sig N))
  | [], _, m => nomatch m
  | (_, .neg N) :: Γ, _, .here _ => ⟨N, .here Γ, ⟨rfl⟩⟩
  | (z', .patom q) :: _, _, .there _ m =>
      let res := memNegFromEncLP m
      ⟨res.1, .there (z', .patom q) res.2.1, res.2.2⟩
  | (z', .neg M) :: _, _, .there _ m =>
      let res := memNegFromEncLP m
      ⟨res.1, .there (z', .neg M) res.2.1, res.2.2⟩

private theorem memNegFromEncLP_map {z : sig.Z} {N : CNeg sig.Z PA NA} :
    ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} (m : MemT (z, CNPlus.neg N) Γ),
      memNegFromEncLP (m.map (Prod.map id (encLP sig))) = ⟨N, m, ⟨rfl⟩⟩
  | [], m => nomatch m
  | _ :: _, .here _ => rfl
  | (z', .patom q) :: _, .there _ m => by
      have ih := memNegFromEncLP_map m
      have hDef : memNegFromEncLP
          ((MemT.there (z', CNPlus.patom q) m).map (Prod.map id (encLP sig))) =
        let res := memNegFromEncLP (m.map (Prod.map id (encLP sig)))
        ⟨res.1, .there (z', .patom q) res.2.1, res.2.2⟩ := rfl
      rw [hDef, ih]
  | (z', .neg M) :: _, .there _ m => by
      have ih := memNegFromEncLP_map m
      have hDef : memNegFromEncLP
          ((MemT.there (z', CNPlus.neg M) m).map (Prod.map id (encLP sig))) =
        let res := memNegFromEncLP (m.map (Prod.map id (encLP sig)))
        ⟨res.1, .there (z', .neg M) res.2.1, res.2.2⟩ := rfl
      rw [hDef, ih]

private theorem memNegFromEncLP_roundtrip {z : sig.Z} :
    ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)}
      {N' : INeg sig.Z (CslToIslPA PA NA) (CslToIslNA NA)}
      (m : MemT (z, INPlus.neg N') (encLPList sig Γ)),
      let res := memNegFromEncLP m
      (⟨c2iNeg (encLF sig res.1), res.2.1.map (Prod.map id (encLP sig))⟩ :
        Σ M, MemT (z, INPlus.neg M) (encLPList sig Γ)) = ⟨N', m⟩
  | [], _, m => nomatch m
  | (_, .neg _) :: _, _, .here _ => rfl
  | (z', .patom q) :: Γ, N', .there _ m => by
      have ih := memNegFromEncLP_roundtrip m
      change (let res := memNegFromEncLP m
        (⟨c2iNeg (encLF sig res.1),
          (MemT.there (z', CNPlus.patom q) res.2.1).map (Prod.map id (encLP sig))⟩ :
          Σ M, MemT (z, INPlus.neg M) (encLPList sig ((z', .patom q) :: Γ)))) = _
      rcases hq : memNegFromEncLP m with ⟨N, m', ⟨hN⟩⟩
      rw [hq] at ih
      have ih' : (⟨c2iNeg (encLF sig N), m'.map (Prod.map id (encLP sig))⟩ :
          Σ M, MemT (z, INPlus.neg M) (encLPList sig Γ)) = ⟨N', m⟩ := ih
      cases ih'
      rfl
  | (z', .neg M) :: Γ, N', .there _ m => by
      have ih := memNegFromEncLP_roundtrip m
      change (let res := memNegFromEncLP m
        (⟨c2iNeg (encLF sig res.1),
          (MemT.there (z', CNPlus.neg M) res.2.1).map (Prod.map id (encLP sig))⟩ :
          Σ M', MemT (z, INPlus.neg M') (encLPList sig ((z', .neg M) :: Γ)))) = _
      rcases hq : memNegFromEncLP m with ⟨N, m', ⟨hN⟩⟩
      rw [hq] at ih
      have ih' : (⟨c2iNeg (encLF sig N), m'.map (Prod.map id (encLP sig))⟩ :
          Σ M', MemT (z, INPlus.neg M') (encLPList sig Γ)) = ⟨N', m⟩ := ih
      cases ih'
      rfl

/-- Decode a negative membership in `encRPList Δ` back into a positive membership in `Δ`. -/
private def memNegFromEncRP {z : sig.Z} :
    ∀ {Δ : List (sig.Z × CPMinus sig.Z PA NA)}
      {N' : INeg sig.Z (CslToIslPA PA NA) (CslToIslNA NA)},
      MemT (z, INPlus.neg N') (encRPList sig Δ) →
      Σ (P : CPos sig.Z PA NA), MemT (z, CPMinus.pos P) Δ × PLift (N' = c2iNeg (encRF sig P))
  | [], _, m => nomatch m
  | (_, .pos P) :: Δ, _, .here _ => ⟨P, .here Δ, ⟨rfl⟩⟩
  | (z', .natom m₀) :: _, _, .there _ m =>
      let res := memNegFromEncRP m
      ⟨res.1, .there (z', .natom m₀) res.2.1, res.2.2⟩
  | (z', .pos Q) :: _, _, .there _ m =>
      let res := memNegFromEncRP m
      ⟨res.1, .there (z', .pos Q) res.2.1, res.2.2⟩

private theorem memNegFromEncRP_map {z : sig.Z} {P : CPos sig.Z PA NA} :
    ∀ {Δ : List (sig.Z × CPMinus sig.Z PA NA)} (m : MemT (z, CPMinus.pos P) Δ),
      memNegFromEncRP (m.map (Prod.map id (encRP sig))) = ⟨P, m, ⟨rfl⟩⟩
  | [], m => nomatch m
  | _ :: _, .here _ => rfl
  | (z', .natom m₀) :: _, .there _ m => by
      have ih := memNegFromEncRP_map m
      have hDef : memNegFromEncRP
          ((MemT.there (z', CPMinus.natom m₀) m).map (Prod.map id (encRP sig))) =
        let res := memNegFromEncRP (m.map (Prod.map id (encRP sig)))
        ⟨res.1, .there (z', .natom m₀) res.2.1, res.2.2⟩ := rfl
      rw [hDef, ih]
  | (z', .pos Q) :: _, .there _ m => by
      have ih := memNegFromEncRP_map m
      have hDef : memNegFromEncRP
          ((MemT.there (z', CPMinus.pos Q) m).map (Prod.map id (encRP sig))) =
        let res := memNegFromEncRP (m.map (Prod.map id (encRP sig)))
        ⟨res.1, .there (z', .pos Q) res.2.1, res.2.2⟩ := rfl
      rw [hDef, ih]

private theorem memNegFromEncRP_roundtrip {z : sig.Z} :
    ∀ {Δ : List (sig.Z × CPMinus sig.Z PA NA)}
      {N' : INeg sig.Z (CslToIslPA PA NA) (CslToIslNA NA)}
      (m : MemT (z, INPlus.neg N') (encRPList sig Δ)),
      let res := memNegFromEncRP m
      (⟨c2iNeg (encRF sig res.1), res.2.1.map (Prod.map id (encRP sig))⟩ :
        Σ M, MemT (z, INPlus.neg M) (encRPList sig Δ)) = ⟨N', m⟩
  | [], _, m => nomatch m
  | (_, .pos _) :: _, _, .here _ => rfl
  | (z', .natom m₀) :: Δ, N', .there _ m => by
      have ih := memNegFromEncRP_roundtrip m
      change (let res := memNegFromEncRP m
        (⟨c2iNeg (encRF sig res.1),
          (MemT.there (z', CPMinus.natom m₀) res.2.1).map (Prod.map id (encRP sig))⟩ :
          Σ M, MemT (z, INPlus.neg M) (encRPList sig ((z', .natom m₀) :: Δ)))) = _
      rcases hq : memNegFromEncRP m with ⟨P, m', ⟨hP⟩⟩
      rw [hq] at ih
      have ih' : (⟨c2iNeg (encRF sig P), m'.map (Prod.map id (encRP sig))⟩ :
          Σ M, MemT (z, INPlus.neg M) (encRPList sig Δ)) = ⟨N', m⟩ := ih
      cases ih'
      rfl
  | (z', .pos Q) :: Δ, N', .there _ m => by
      have ih := memNegFromEncRP_roundtrip m
      change (let res := memNegFromEncRP m
        (⟨c2iNeg (encRF sig res.1),
          (MemT.there (z', CPMinus.pos Q) res.2.1).map (Prod.map id (encRP sig))⟩ :
          Σ M, MemT (z, INPlus.neg M) (encRPList sig ((z', .pos Q) :: Δ)))) = _
      rcases hq : memNegFromEncRP m with ⟨P, m', ⟨hP⟩⟩
      rw [hq] at ih
      have ih' : (⟨c2iNeg (encRF sig P), m'.map (Prod.map id (encRP sig))⟩ :
          Σ M, MemT (z, INPlus.neg M) (encRPList sig Δ)) = ⟨N', m⟩ := ih
      cases ih'
      rfl

private def castIFocusL
    {ψ₁ ψ₂ : List (sig.Z × INPlus sig.Z (CslToIslPA PA NA) (CslToIslNA NA))}
    {N₁ N₂ : INeg sig.Z (CslToIslPA PA NA) (CslToIslNA NA)}
    {r : sig.Z × IPMinus sig.Z (CslToIslPA PA NA) (CslToIslNA NA)}
    (hψ : ψ₁ = ψ₂) (hN : N₁ = N₂) (d : IFocusL sig ψ₁ N₁ r) : IFocusL sig ψ₂ N₂ r := by
  cases hψ; cases hN; exact d

/-- Forward map from classical synthetic rules on `S` to intuitionistic synthetic rules on
`encCslToIslNeutral sig S`. -/
@[expose] public noncomputable def cSynthRuleToI {S : CNeutral sig PA NA} :
    CSynthRule sig S → ISynthRule sig (encCslToIslNeutral sig S)
  | .rdr (Γ := Γ) sel hr d =>
      .rdl (selectAppendRight (encLPList sig Γ) (sel.map (Prod.map id (encRP sig)))) hr
        (iNegFocusLEquiv.symm (cFocusRToI d))
  | .udr (Γ := Γ) mem hu d =>
      .udl (memAppendRight (encLPList sig Γ) (mem.map (Prod.map id (encRP sig)))) hu
        (iNegFocusLEquiv.symm (cFocusRToI d))
  | .rdl (Δ := Δ) sel hr d =>
      .rdl (selectAppendLeft (encRPList sig Δ) (sel.map (Prod.map id (encLP sig)))) hr
        (iNegFocusLEquiv.symm (cFocusLToI d))
  | .udl (Δ := Δ) mem hu d =>
      .udl (memAppendLeft (encRPList sig Δ) (mem.map (Prod.map id (encLP sig)))) hu
        (iNegFocusLEquiv.symm (cFocusLToI d))

private noncomputable def iSynthRuleToC_aux
    (Γ : List (sig.Z × CNPlus sig.Z PA NA)) (Δ : List (sig.Z × CPMinus sig.Z PA NA)) :
    ISynthRule sig ⟨encLPList sig Γ ++ encRPList sig Δ, (sig.lin, .natom none)⟩ →
      CSynthRule sig ⟨Γ, Δ⟩
  | .rdl (z := z) (N := N') sel hr d =>
      match hApp : Select.appendEquiv (z, INPlus.neg N')
          (encLPList sig Γ) (encRPList sig Δ) ⟨_, sel⟩ with
      | .inl ⟨rL, sL⟩ =>
          let res := selNegFromEncLP sL
          have h1 := Select.appendEquiv_left_rest (encLPList sig Γ) (encRPList sig Δ)
            ⟨_, sel⟩ ⟨rL, sL⟩ hApp
          have hEqR : _ = encLPList sig res.2.1 ++ encRPList sig Δ :=
            h1.trans (congrArg (· ++ encRPList sig Δ) res.2.2.2.2.down)
          let d' : IFocusL sig (encLPList sig res.2.1 ++ encRPList sig Δ)
              (c2iNeg (encLF sig res.1)) (sig.lin, .natom none) :=
            castIFocusL hEqR res.2.2.2.1.down d
          .rdl res.2.2.1 hr (iFocusLToC res.1 (iNegFocusLEquiv d'))
      | .inr ⟨rR, sR⟩ =>
          let res := selNegFromEncRP sR
          have h1 := Select.appendEquiv_right_rest (encLPList sig Γ) (encRPList sig Δ)
            ⟨_, sel⟩ ⟨rR, sR⟩ hApp
          have hEqR : _ = encLPList sig Γ ++ encRPList sig res.2.1 :=
            h1.trans (congrArg (encLPList sig Γ ++ ·) res.2.2.2.2.down)
          let d' : IFocusL sig (encLPList sig Γ ++ encRPList sig res.2.1)
              (c2iNeg (encRF sig res.1)) (sig.lin, .natom none) :=
            castIFocusL hEqR res.2.2.2.1.down d
          .rdr res.2.2.1 hr (iFocusRToC res.1 (iNegFocusLEquiv d'))
  | .udl (z := z) (N := N') mem hu d =>
      match MemT.appendEquiv (z, INPlus.neg N') (encLPList sig Γ) (encRPList sig Δ) mem with
      | .inl mL =>
          let res := memNegFromEncLP mL
          let d' : IFocusL sig (encLPList sig Γ ++ encRPList sig Δ)
              (c2iNeg (encLF sig res.1)) (sig.lin, .natom none) :=
            castIFocusL rfl res.2.2.down d
          .udl res.2.1 hu (iFocusLToC res.1 (iNegFocusLEquiv d'))
      | .inr mR =>
          let res := memNegFromEncRP mR
          let d' : IFocusL sig (encLPList sig Γ ++ encRPList sig Δ)
              (c2iNeg (encRF sig res.1)) (sig.lin, .natom none) :=
            castIFocusL rfl res.2.2.down d
          .udr res.2.1 hu (iFocusRToC res.1 (iNegFocusLEquiv d'))

/-- Backward map from intuitionistic synthetic rules on `encCslToIslNeutral sig S` to classical
synthetic rules on `S`. -/
public noncomputable def iSynthRuleToC :
    {S : CNeutral sig PA NA} → ISynthRule sig (encCslToIslNeutral sig S) → CSynthRule sig S
  | ⟨Γ, Δ⟩, r => iSynthRuleToC_aux Γ Δ r

private theorem selectAppendEquiv_left {α : Type u} {x : α} {l₁ l₁' : List α} (l₂ : List α)
    (s : Select x l₁ l₁') :
    Select.appendEquiv x l₁ l₂ ⟨l₁' ++ l₂, selectAppendLeft l₂ s⟩ = .inl ⟨l₁', s⟩ := by
  rw [← selectAppendBwd_inl]
  exact Select.appendFwd_appendBwd l₁ l₂ (.inl ⟨l₁', s⟩)

private theorem selectAppendEquiv_right {α : Type u} {x : α} (l₁ : List α) {l₂ l₂' : List α}
    (s : Select x l₂ l₂') :
    Select.appendEquiv x l₁ l₂ ⟨l₁ ++ l₂', selectAppendRight l₁ s⟩ = .inr ⟨l₂', s⟩ := by
  rw [← selectAppendBwd_inr]
  exact Select.appendFwd_appendBwd l₁ l₂ (.inr ⟨l₂', s⟩)

private theorem memAppendEquiv_left {α : Type u} {x : α} {l₁ : List α} (l₂ : List α)
    (m : MemT x l₁) :
    MemT.appendEquiv x l₁ l₂ (memAppendLeft l₂ m) = .inl m := by
  rw [← memAppendBwd_inl]
  exact MemT.appendFwd_appendBwd l₁ l₂ (.inl m)

private theorem memAppendEquiv_right {α : Type u} {x : α} (l₁ : List α) {l₂ : List α}
    (m : MemT x l₂) :
    MemT.appendEquiv x l₁ l₂ (memAppendRight l₁ m) = .inr m := by
  rw [← memAppendBwd_inr]
  exact MemT.appendFwd_appendBwd l₁ l₂ (.inr m)

private theorem c2i_left_inv_rdr_aux {Γ : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ Δ' : List (sig.Z × CPMinus sig.Z PA NA)} {r : sig.Z} {P : CPos sig.Z PA NA}
    {sel : Select (r, CPMinus.pos P) Δ Δ'} {hr : r ∉ sig.unr} {d : CFocusR sig Γ P Δ'}
    (res : Σ P' Δ₁', Select (r, CPMinus.pos P') Δ Δ₁' ×
      PLift (c2iNeg (encRF sig P) = c2iNeg (encRF sig P')) ×
      PLift (encRPList sig Δ' = encRPList sig Δ₁'))
    (hRes : res = ⟨P, Δ', sel, ⟨rfl⟩, ⟨rfl⟩⟩)
    (hEqR : encLPList sig Γ ++ encRPList sig Δ' = encLPList sig Γ ++ encRPList sig res.2.1) :
    CSynthRule.rdr res.2.2.1 hr
      (iFocusRToC res.1 (iNegFocusLEquiv (castIFocusL hEqR res.2.2.2.1.down
        (iNegFocusLEquiv.symm (cFocusRToI d))))) = CSynthRule.rdr sel hr d := by
  subst hRes
  simp only [castIFocusL, iNegFocusLEquiv.apply_symm_apply, iFocusRToC_cFocusRToI]

private theorem c2i_left_inv_udr_aux {Γ : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ : List (sig.Z × CPMinus sig.Z PA NA)} {u : sig.Z} {P : CPos sig.Z PA NA}
    {mem : MemT (u, CPMinus.pos P) Δ} {hu : u ∈ sig.unr} {d : CFocusR sig Γ P Δ}
    (res : Σ P', MemT (u, CPMinus.pos P') Δ ×
      PLift (c2iNeg (encRF sig P) = c2iNeg (encRF sig P')))
    (hRes : res = ⟨P, mem, ⟨rfl⟩⟩) :
    CSynthRule.udr res.2.1 hu
      (iFocusRToC res.1 (iNegFocusLEquiv (castIFocusL rfl res.2.2.down
        (iNegFocusLEquiv.symm (cFocusRToI d))))) = CSynthRule.udr mem hu d := by
  subst hRes
  simp only [castIFocusL, iNegFocusLEquiv.apply_symm_apply, iFocusRToC_cFocusRToI]

private theorem c2i_left_inv_rdl_aux {Γ Γ' : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ : List (sig.Z × CPMinus sig.Z PA NA)} {r : sig.Z} {N : CNeg sig.Z PA NA}
    {sel : Select (r, CNPlus.neg N) Γ Γ'} {hr : r ∉ sig.unr} {d : CFocusL sig Γ' N Δ}
    (res : Σ N' Γ₁', Select (r, CNPlus.neg N') Γ Γ₁' ×
      PLift (c2iNeg (encLF sig N) = c2iNeg (encLF sig N')) ×
      PLift (encLPList sig Γ' = encLPList sig Γ₁'))
    (hRes : res = ⟨N, Γ', sel, ⟨rfl⟩, ⟨rfl⟩⟩)
    (hEqR : encLPList sig Γ' ++ encRPList sig Δ = encLPList sig res.2.1 ++ encRPList sig Δ) :
    CSynthRule.rdl res.2.2.1 hr
      (iFocusLToC res.1 (iNegFocusLEquiv (castIFocusL hEqR res.2.2.2.1.down
        (iNegFocusLEquiv.symm (cFocusLToI d))))) = CSynthRule.rdl sel hr d := by
  subst hRes
  simp only [castIFocusL, iNegFocusLEquiv.apply_symm_apply, iFocusLToC_cFocusLToI]

private theorem c2i_left_inv_udl_aux {Γ : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ : List (sig.Z × CPMinus sig.Z PA NA)} {u : sig.Z} {N : CNeg sig.Z PA NA}
    {mem : MemT (u, CNPlus.neg N) Γ} {hu : u ∈ sig.unr} {d : CFocusL sig Γ N Δ}
    (res : Σ N', MemT (u, CNPlus.neg N') Γ ×
      PLift (c2iNeg (encLF sig N) = c2iNeg (encLF sig N')))
    (hRes : res = ⟨N, mem, ⟨rfl⟩⟩) :
    CSynthRule.udl res.2.1 hu
      (iFocusLToC res.1 (iNegFocusLEquiv (castIFocusL rfl res.2.2.down
        (iNegFocusLEquiv.symm (cFocusLToI d))))) = CSynthRule.udl mem hu d := by
  subst hRes
  simp only [castIFocusL, iNegFocusLEquiv.apply_symm_apply, iFocusLToC_cFocusLToI]

/-- Left inverse for `cSynthRuleToI` / `iSynthRuleToC`. -/
public theorem iSynthRuleToC_cSynthRuleToI {S : CNeutral sig PA NA} (r : CSynthRule sig S) :
    iSynthRuleToC (cSynthRuleToI r) = r := by
  cases r with
  | @rdr Γ Δ Δ' r P sel hr d =>
      let s : Select (r, INPlus.neg (c2iNeg (encRF sig P)))
          (encRPList sig Δ) (encRPList sig Δ') := sel.map (Prod.map id (encRP sig))
      change iSynthRuleToC_aux Γ Δ
        (.rdl (selectAppendRight (encLPList sig Γ) s) hr
          (iNegFocusLEquiv.symm (cFocusRToI d))) = _
      rw [iSynthRuleToC_aux]
      have hApp : Select.appendEquiv (r, INPlus.neg (c2iNeg (encRF sig P)))
          (encLPList sig Γ) (encRPList sig Δ)
          ⟨encLPList sig Γ ++ encRPList sig Δ', selectAppendRight (encLPList sig Γ) s⟩ =
          .inr ⟨encRPList sig Δ', s⟩ := selectAppendEquiv_right (encLPList sig Γ) s
      split
      · rename_i rL sL hEq; rw [hApp] at hEq; cases hEq
      · rename_i rR sR hEq
        rw [hApp] at hEq; cases hEq
        exact c2i_left_inv_rdr_aux (selNegFromEncRP s) (selNegFromEncRP_map sel) _
  | @udr Γ Δ u P mem hu d =>
      let m : MemT (u, INPlus.neg (c2iNeg (encRF sig P))) (encRPList sig Δ) :=
        mem.map (Prod.map id (encRP sig))
      change iSynthRuleToC_aux Γ Δ
        (.udl (memAppendRight (encLPList sig Γ) m) hu
          (iNegFocusLEquiv.symm (cFocusRToI d))) = _
      rw [iSynthRuleToC_aux]
      have hApp : MemT.appendEquiv (u, INPlus.neg (c2iNeg (encRF sig P)))
          (encLPList sig Γ) (encRPList sig Δ) (memAppendRight (encLPList sig Γ) m) = .inr m :=
        memAppendEquiv_right (encLPList sig Γ) m
      rw [hApp]
      exact c2i_left_inv_udr_aux (memNegFromEncRP m) (memNegFromEncRP_map mem)
  | @rdl Γ Γ' Δ r N sel hr d =>
      let s : Select (r, INPlus.neg (c2iNeg (encLF sig N)))
          (encLPList sig Γ) (encLPList sig Γ') := sel.map (Prod.map id (encLP sig))
      change iSynthRuleToC_aux Γ Δ
        (.rdl (selectAppendLeft (encRPList sig Δ) s) hr
          (iNegFocusLEquiv.symm (cFocusLToI d))) = _
      rw [iSynthRuleToC_aux]
      have hApp : Select.appendEquiv (r, INPlus.neg (c2iNeg (encLF sig N)))
          (encLPList sig Γ) (encRPList sig Δ)
          ⟨encLPList sig Γ' ++ encRPList sig Δ, selectAppendLeft (encRPList sig Δ) s⟩ =
          .inl ⟨encLPList sig Γ', s⟩ := selectAppendEquiv_left (encRPList sig Δ) s
      split
      · rename_i rL sL hEq
        rw [hApp] at hEq; cases hEq
        exact c2i_left_inv_rdl_aux (selNegFromEncLP s) (selNegFromEncLP_map sel) _
      · rename_i rR sR hEq; rw [hApp] at hEq; cases hEq
  | @udl Γ Δ u N mem hu d =>
      let m : MemT (u, INPlus.neg (c2iNeg (encLF sig N))) (encLPList sig Γ) :=
        mem.map (Prod.map id (encLP sig))
      change iSynthRuleToC_aux Γ Δ
        (.udl (memAppendLeft (encRPList sig Δ) m) hu
          (iNegFocusLEquiv.symm (cFocusLToI d))) = _
      rw [iSynthRuleToC_aux]
      have hApp : MemT.appendEquiv (u, INPlus.neg (c2iNeg (encLF sig N)))
          (encLPList sig Γ) (encRPList sig Δ) (memAppendLeft (encRPList sig Δ) m) = .inl m :=
        memAppendEquiv_left (encRPList sig Δ) m
      rw [hApp]
      exact c2i_left_inv_udl_aux (memNegFromEncLP m) (memNegFromEncLP_map mem)

private theorem c2i_rdl_inl_aux {Γ : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ : List (sig.Z × CPMinus sig.Z PA NA)} {z : sig.Z} {hr : z ∉ sig.unr}
    {N' : INeg sig.Z (CslToIslPA PA NA) (CslToIslNA NA)}
    {Γ' rL : List (sig.Z × INPlus sig.Z (CslToIslPA PA NA) (CslToIslNA NA))}
    {sel : Select (z, INPlus.neg N') (encLPList sig Γ ++ encRPList sig Δ) Γ'}
    {sL : Select (z, INPlus.neg N') (encLPList sig Γ) rL}
    {d : IFocusL sig Γ' N' (sig.lin, IPMinus.natom none)}
    (h1 : (⟨rL ++ encRPList sig Δ, selectAppendLeft (encRPList sig Δ) sL⟩ :
      Σ l, Select (z, INPlus.neg N') (encLPList sig Γ ++ encRPList sig Δ) l) = ⟨Γ', sel⟩)
    (res : Σ N Γ₁, Select (z, CNPlus.neg N) Γ Γ₁ × PLift (N' = c2iNeg (encLF sig N)) ×
      PLift (rL = encLPList sig Γ₁))
    (h2 : (⟨c2iNeg (encLF sig res.1), encLPList sig res.2.1,
      res.2.2.1.map (Prod.map id (encLP sig))⟩ :
      Σ M l', Select (z, INPlus.neg M) (encLPList sig Γ) l') = ⟨N', rL, sL⟩)
    (hEqR : Γ' = encLPList sig res.2.1 ++ encRPList sig Δ) :
    ISynthRule.rdl
      (selectAppendLeft (encRPList sig Δ) (res.2.2.1.map (Prod.map id (encLP sig)))) hr
      (iNegFocusLEquiv.symm (cFocusLToI (iFocusLToC res.1 (iNegFocusLEquiv
        (castIFocusL hEqR res.2.2.2.1.down d))))) = ISynthRule.rdl sel hr d := by
  rcases res with ⟨N, Γ₁, s', ⟨hN⟩, ⟨hEq⟩⟩
  subst hN; subst hEq
  cases h2; cases h1
  simp only [castIFocusL, cFocusLToI_iFocusLToC, iNegFocusLEquiv.symm_apply_apply]

private theorem c2i_rdl_inr_aux {Γ : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ : List (sig.Z × CPMinus sig.Z PA NA)} {z : sig.Z} {hr : z ∉ sig.unr}
    {N' : INeg sig.Z (CslToIslPA PA NA) (CslToIslNA NA)}
    {Γ' rR : List (sig.Z × INPlus sig.Z (CslToIslPA PA NA) (CslToIslNA NA))}
    {sel : Select (z, INPlus.neg N') (encLPList sig Γ ++ encRPList sig Δ) Γ'}
    {sR : Select (z, INPlus.neg N') (encRPList sig Δ) rR}
    {d : IFocusL sig Γ' N' (sig.lin, IPMinus.natom none)}
    (h1 : (⟨encLPList sig Γ ++ rR, selectAppendRight (encLPList sig Γ) sR⟩ :
      Σ l, Select (z, INPlus.neg N') (encLPList sig Γ ++ encRPList sig Δ) l) = ⟨Γ', sel⟩)
    (res : Σ P Δ₁, Select (z, CPMinus.pos P) Δ Δ₁ × PLift (N' = c2iNeg (encRF sig P)) ×
      PLift (rR = encRPList sig Δ₁))
    (h2 : (⟨c2iNeg (encRF sig res.1), encRPList sig res.2.1,
      res.2.2.1.map (Prod.map id (encRP sig))⟩ :
      Σ M l', Select (z, INPlus.neg M) (encRPList sig Δ) l') = ⟨N', rR, sR⟩)
    (hEqR : Γ' = encLPList sig Γ ++ encRPList sig res.2.1) :
    ISynthRule.rdl
      (selectAppendRight (encLPList sig Γ) (res.2.2.1.map (Prod.map id (encRP sig)))) hr
      (iNegFocusLEquiv.symm (cFocusRToI (iFocusRToC res.1 (iNegFocusLEquiv
        (castIFocusL hEqR res.2.2.2.1.down d))))) = ISynthRule.rdl sel hr d := by
  rcases res with ⟨P, Δ₁, s', ⟨hP⟩, ⟨hEq⟩⟩
  subst hP; subst hEq
  cases h2; cases h1
  simp only [castIFocusL, cFocusRToI_iFocusRToC, iNegFocusLEquiv.symm_apply_apply]

private theorem c2i_udl_inl_aux {Γ : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ : List (sig.Z × CPMinus sig.Z PA NA)} {z : sig.Z} {hu : z ∈ sig.unr}
    {N' : INeg sig.Z (CslToIslPA PA NA) (CslToIslNA NA)}
    {mem : MemT (z, INPlus.neg N') (encLPList sig Γ ++ encRPList sig Δ)}
    {mL : MemT (z, INPlus.neg N') (encLPList sig Γ)}
    {d : IFocusL sig (encLPList sig Γ ++ encRPList sig Δ) N' (sig.lin, IPMinus.natom none)}
    (h1 : memAppendLeft (encRPList sig Δ) mL = mem)
    (res : Σ N, MemT (z, CNPlus.neg N) Γ × PLift (N' = c2iNeg (encLF sig N)))
    (h2 : (⟨c2iNeg (encLF sig res.1), res.2.1.map (Prod.map id (encLP sig))⟩ :
      Σ M, MemT (z, INPlus.neg M) (encLPList sig Γ)) = ⟨N', mL⟩) :
    ISynthRule.udl (memAppendLeft (encRPList sig Δ) (res.2.1.map (Prod.map id (encLP sig)))) hu
      (iNegFocusLEquiv.symm (cFocusLToI (iFocusLToC res.1 (iNegFocusLEquiv
        (castIFocusL rfl res.2.2.down d))))) = ISynthRule.udl mem hu d := by
  rcases res with ⟨N, m', ⟨hN⟩⟩
  subst hN; cases h2; cases h1
  simp only [castIFocusL, cFocusLToI_iFocusLToC, iNegFocusLEquiv.symm_apply_apply]

private theorem c2i_udl_inr_aux {Γ : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ : List (sig.Z × CPMinus sig.Z PA NA)} {z : sig.Z} {hu : z ∈ sig.unr}
    {N' : INeg sig.Z (CslToIslPA PA NA) (CslToIslNA NA)}
    {mem : MemT (z, INPlus.neg N') (encLPList sig Γ ++ encRPList sig Δ)}
    {mR : MemT (z, INPlus.neg N') (encRPList sig Δ)}
    {d : IFocusL sig (encLPList sig Γ ++ encRPList sig Δ) N' (sig.lin, IPMinus.natom none)}
    (h1 : memAppendRight (encLPList sig Γ) mR = mem)
    (res : Σ P, MemT (z, CPMinus.pos P) Δ × PLift (N' = c2iNeg (encRF sig P)))
    (h2 : (⟨c2iNeg (encRF sig res.1), res.2.1.map (Prod.map id (encRP sig))⟩ :
      Σ M, MemT (z, INPlus.neg M) (encRPList sig Δ)) = ⟨N', mR⟩) :
    ISynthRule.udl (memAppendRight (encLPList sig Γ) (res.2.1.map (Prod.map id (encRP sig)))) hu
      (iNegFocusLEquiv.symm (cFocusRToI (iFocusRToC res.1 (iNegFocusLEquiv
        (castIFocusL rfl res.2.2.down d))))) = ISynthRule.udl mem hu d := by
  rcases res with ⟨P, m', ⟨hP⟩⟩
  subst hP; cases h2; cases h1
  simp only [castIFocusL, cFocusRToI_iFocusRToC, iNegFocusLEquiv.symm_apply_apply]

private theorem cSynthRuleToI_iSynthRuleToC_aux
    (Γ : List (sig.Z × CNPlus sig.Z PA NA)) (Δ : List (sig.Z × CPMinus sig.Z PA NA))
    (r : ISynthRule sig ⟨encLPList sig Γ ++ encRPList sig Δ, (sig.lin, .natom none)⟩) :
    cSynthRuleToI (S := ⟨Γ, Δ⟩) (iSynthRuleToC_aux Γ Δ r) = r := by
  cases r with
  | rdl sel hr d =>
      rename_i Γ' z N'
      rw [iSynthRuleToC_aux]
      split
      · rename_i rL sL hApp
        rw [cSynthRuleToI]
        have h1 := Select.appendBwd_appendFwd (encLPList sig Γ) (encRPList sig Δ) ⟨_, sel⟩
        change Select.appendBwd (encLPList sig Γ) (encRPList sig Δ)
          (Select.appendEquiv (z, INPlus.neg N') (encLPList sig Γ) (encRPList sig Δ) ⟨_, sel⟩) =
          ⟨_, sel⟩ at h1
        rw [hApp, selectAppendBwd_inl] at h1
        exact c2i_rdl_inl_aux h1 (selNegFromEncLP sL) (selNegFromEncLP_roundtrip sL) _
      · rename_i rR sR hApp
        rw [cSynthRuleToI]
        have h1 := Select.appendBwd_appendFwd (encLPList sig Γ) (encRPList sig Δ) ⟨_, sel⟩
        change Select.appendBwd (encLPList sig Γ) (encRPList sig Δ)
          (Select.appendEquiv (z, INPlus.neg N') (encLPList sig Γ) (encRPList sig Δ) ⟨_, sel⟩) =
          ⟨_, sel⟩ at h1
        rw [hApp, selectAppendBwd_inr] at h1
        exact c2i_rdl_inr_aux h1 (selNegFromEncRP sR) (selNegFromEncRP_roundtrip sR) _
  | udl mem hu d =>
      rename_i z N'
      rw [iSynthRuleToC_aux]
      cases hApp : MemT.appendEquiv (z, INPlus.neg N') (encLPList sig Γ) (encRPList sig Δ) mem with
      | inl mL =>
          rw [cSynthRuleToI]
          have h1 := MemT.appendBwd_appendFwd (encLPList sig Γ) (encRPList sig Δ) mem
          change MemT.appendBwd (encLPList sig Γ) (encRPList sig Δ)
            (MemT.appendEquiv (z, INPlus.neg N') (encLPList sig Γ) (encRPList sig Δ) mem) =
            mem at h1
          rw [hApp, memAppendBwd_inl] at h1
          exact c2i_udl_inl_aux h1 (memNegFromEncLP mL) (memNegFromEncLP_roundtrip mL)
      | inr mR =>
          rw [cSynthRuleToI]
          have h1 := MemT.appendBwd_appendFwd (encLPList sig Γ) (encRPList sig Δ) mem
          change MemT.appendBwd (encLPList sig Γ) (encRPList sig Δ)
            (MemT.appendEquiv (z, INPlus.neg N') (encLPList sig Γ) (encRPList sig Δ) mem) =
            mem at h1
          rw [hApp, memAppendBwd_inr] at h1
          exact c2i_udl_inr_aux h1 (memNegFromEncRP mR) (memNegFromEncRP_roundtrip mR)

/-- Right inverse for `cSynthRuleToI` / `iSynthRuleToC`. -/
public theorem cSynthRuleToI_iSynthRuleToC {S : CNeutral sig PA NA}
    (r : ISynthRule sig (encCslToIslNeutral sig S)) :
    cSynthRuleToI (iSynthRuleToC r) = r := by
  rcases S with ⟨Γ, Δ⟩
  exact cSynthRuleToI_iSynthRuleToC_aux Γ Δ r

/-- Synthetic rule bijection between classical neutral sequents and their intuitionistic encodings
(Theorem 12, `main.tex:1095-1210`). -/
public noncomputable def cSynthRuleEquivI (S : CNeutral sig PA NA) :
    CSynthRule sig S ≃ ISynthRule sig (encCslToIslNeutral sig S) where
  toFun := cSynthRuleToI
  invFun := iSynthRuleToC
  left_inv := iSynthRuleToC_cSynthRuleToI
  right_inv := cSynthRuleToI_iSynthRuleToC

/-- Premise-list correspondence for `cSynthRuleEquivI` up to tracked passive permutation
`INeutralPermT`. -/
public noncomputable def cSynthRuleEquivIPremRel {S : CNeutral sig PA NA} (r : CSynthRule sig S) :
    Forall₂T INeutralPermT
      (r.premises.map (encCslToIslNeutral sig))
      (cSynthRuleEquivI S r).premises := by
  rcases S with ⟨Γ, Δ⟩
  cases r with
  | rdr sel hr d =>
      change Forall₂T INeutralPermT (d.premises.map (encCslToIslNeutral sig))
        (iNegFocusLEquiv.symm (cFocusRToI d)).premises
      rw [← iNegFocusLEquiv_premises, iNegFocusLEquiv.apply_symm_apply]
      exact cFocusRToIPremRel d
  | udr mem hu d =>
      change Forall₂T INeutralPermT (d.premises.map (encCslToIslNeutral sig))
        (iNegFocusLEquiv.symm (cFocusRToI d)).premises
      rw [← iNegFocusLEquiv_premises, iNegFocusLEquiv.apply_symm_apply]
      exact cFocusRToIPremRel d
  | rdl sel hr d =>
      change Forall₂T INeutralPermT (d.premises.map (encCslToIslNeutral sig))
        (iNegFocusLEquiv.symm (cFocusLToI d)).premises
      rw [← iNegFocusLEquiv_premises, iNegFocusLEquiv.apply_symm_apply]
      exact cFocusLToIPremRel d
  | udl mem hu d =>
      change Forall₂T INeutralPermT (d.premises.map (encCslToIslNeutral sig))
        (iNegFocusLEquiv.symm (cFocusLToI d)).premises
      rw [← iNegFocusLEquiv_premises, iNegFocusLEquiv.apply_symm_apply]
      exact cFocusLToIPremRel d

/-- **Theorem 12** (`main.tex:1095-1098`): the CSL-to-ISL encoding is focally
adequate for every subexponential signature `sig` and every formula of the full polarised classical
syntax. -/
public noncomputable def cslToIslFocallyAdequate (sig : SubexpSig.{u})
    {PA : Type v} {NA : Type w} :
    FocallyAdequate (CSynthRule sig) CSynthRule.premises (ISynthRule sig) ISynthRule.premises
      (encCslToIslNeutral sig (PA := PA) (NA := NA)) INeutralPermT where
  ruleEquiv := cSynthRuleEquivI
  premRel := cSynthRuleEquivIPremRel

/-- Literal Definition 10 focal adequacy (`main.tex:1038-1098`): on every strictly
polarity-switching classical neutral sequent `S`, `litCslToIslNeutral sig S` has an exact
synthetic-rule bijection with `S`. -/
public noncomputable def cslToIslLiteralRuleEquiv (sig : SubexpSig.{u}) {PA : Type v}
    {NA : Type w} {S : CNeutral sig PA NA} (hS : S.IsStrictlyPolar) :
    CSynthRule sig S ≃ ISynthRule sig (litCslToIslNeutral sig S) :=
  (encCslToIslNeutral_eq_lit_of_strict sig hS) ▸ cSynthRuleEquivI S

/-- Open-derivation bijection induced by Theorem 12 (`main.tex:1095-1098`) via focal adequacy
(Definition 2, `main.tex:364-368`): partial classical synthetic derivations of `S` are in exact
bijection with partial intuitionistic synthetic derivations of `encCslToIslNeutral sig S`. -/
public noncomputable def cslToIslOpenDerivEquiv (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (S : CNeutral sig PA NA) :
    CSynthPartialDeriv sig S ≃ ISynthPartialDeriv sig (encCslToIslNeutral sig S) :=
  focallyAdequateOpenDerivEquiv (α := PUnit.{1}) (cslToIslFocallyAdequate sig)
    (tr := iSynthRulePermEquiv)
    (trPrem := iSynthRulePermEquivPremRel)
    (rRefl := fun T ↦ (PermT.refl T.left, ⟨rfl⟩))
    (rTrans := fun p q ↦ (PermT.trans p.1 q.1, ⟨p.2.down.trans q.2.down⟩))
    S

/-- Open-leaf preservation for `cslToIslOpenDerivEquiv`: the leaves of a translated partial
derivation match the encoded source leaves up to `INeutralPermT`. -/
public noncomputable def cslToIslOpenDerivLeavesRel (sig : SubexpSig.{u}) {PA : Type v}
    {NA : Type w} {S : CNeutral sig PA NA} (d : CSynthPartialDeriv sig S) :
    Forall₂T INeutralPermT
      (d.leaves.map (encCslToIslNeutral sig))
      (cslToIslOpenDerivEquiv sig S d).leaves :=
  focallyAdequateOpenLeavesRel (cslToIslFocallyAdequate sig)
    (tr := iSynthRulePermEquiv)
    (trPrem := iSynthRulePermEquivPremRel)
    (rTrans := fun p q ↦ (PermT.trans p.1 q.1, ⟨p.2.down.trans q.2.down⟩))
    (PermT.refl (encCslToIslNeutral sig S).left, ⟨rfl⟩) d

/-- Full adequacy (Definition 1, `main.tex:338-340`) on closed synthetic proofs induced by
Theorem 12 (`main.tex:1095-1098`). -/
public noncomputable def cslToIslSynthProofEquiv (sig : SubexpSig.{u})
    {PA : Type v} {NA : Type w} :
    Adequate (CSynthProof sig) (ISynthProof sig)
      (encCslToIslNeutral sig (PA := PA) (NA := NA)) :=
  focallyAdequateSynthProofEquiv (cslToIslFocallyAdequate sig)
    (tr := iSynthRulePermEquiv)
    (trPrem := iSynthRulePermEquivPremRel)
    (rRefl := fun T ↦ (PermT.refl T.left, ⟨rfl⟩))
    (rTrans := fun p q ↦ (PermT.trans p.1 q.1, ⟨p.2.down.trans q.2.down⟩))

/-- Global adequacy (Definition 1, `main.tex:335-337`) on synthetic proofs induced by
Theorem 12 (`main.tex:1095-1098`). -/
public theorem cslToIsl_globallyAdequate (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
    GloballyAdequate (CSynthProof sig) (ISynthProof sig)
      (encCslToIslNeutral sig (PA := PA) (NA := NA)) :=
  focallyAdequate_globallyAdequate (cslToIslFocallyAdequate sig)
    (tr := iSynthRulePermEquiv)
    (trPrem := iSynthRulePermEquivPremRel)
    (rRefl := fun T ↦ (PermT.refl T.left, ⟨rfl⟩))
    (rTrans := fun p q ↦ (PermT.trans p.1 q.1, ⟨p.2.down.trans q.2.down⟩))

/-- Global adequacy at the level of raw Figure 1 `CProof` and Figure 2 `IProof` derivations. -/
public theorem cslToIsl_rawProof_iff (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (S : CNeutral sig PA NA) :
    Nonempty (CProof sig (.neutral S)) ↔
      Nonempty (IProof sig (.neutral (encCslToIslNeutral sig S))) :=
  (cProof_nonempty_iff_cSynthProof S).trans
    ((cslToIsl_globallyAdequate sig S).trans
      (iProof_nonempty_iff_iSynthProof (encCslToIslNeutral sig S)).symm)

/-! ### Familiar-instance Corollary 13 (`main.tex:1215-1227`) -/

open SubexpSig in
/-- **Corollary 13** (part 1, `main.tex:1215-1222`): there is a focally adequate encoding of
classical MALL in intuitionistic MALL. -/
public noncomputable def mallCslToIslFocallyAdequate {PA : Type v} {NA : Type w} :
    FocallyAdequate (CSynthRule mallSig) CSynthRule.premises
      (ISynthRule mallSig) ISynthRule.premises
      (encCslToIslNeutral mallSig (PA := PA) (NA := NA)) INeutralPermT :=
  cslToIslFocallyAdequate mallSig

open SubexpSig in
/-- **Corollary 13** (part 2, `main.tex:1215-1222`): there is a focally adequate encoding of CLL
in ILL. -/
public noncomputable def cllCslToIslFocallyAdequate {PA : Type v} {NA : Type w} :
    FocallyAdequate (CSynthRule llSig) CSynthRule.premises
      (ISynthRule llSig) ISynthRule.premises
      (encCslToIslNeutral llSig (PA := PA) (NA := NA)) INeutralPermT :=
  cslToIslFocallyAdequate llSig

open SubexpSig in
/-- **Corollary 13** (part 3, `main.tex:1215-1222`): there is a focally adequate encoding of CL
in IL. -/
public noncomputable def clCslToIslFocallyAdequate {PA : Type v} {NA : Type w} :
    FocallyAdequate (CSynthRule clSig) CSynthRule.premises
      (ISynthRule clSig) ISynthRule.premises
      (encCslToIslNeutral clSig (PA := PA) (NA := NA)) INeutralPermT :=
  cslToIslFocallyAdequate clSig

end MainTheorem

/-! ### Counterexamples for the naive extension `(!_z p)^= = !_z p` and non-degenerate witnesses -/

section Counterexamples

open SubexpSig

/-- Counterexample showing that extending Definition 10 (`main.tex:1038-1066`) naively via
`(!_z p)^= = !_z p` breaks focal adequacy even in MALL (`mallSig`): for
`S = (· ; · ⊢ · ; l : !_l p)`, every classical synthetic rule has a premise whose literal encoding
has RHS `l : k`, whereas every intuitionistic synthetic rule of `litCslToIslNeutral mallSig S` has
a premise with RHS `l : p` (so no `INeutralPermT` can relate them). -/
public theorem naiveBangPos_fails_focal_adequacy_mall :
    let S : CNeutral mallSig Nat Nat := ⟨[], [(mallSig.lin, .pos (.bang mallSig.lin (.patom 0)))]⟩
    (∃ r : CSynthRule mallSig S, ∀ S' ∈ r.premises,
      (litCslToIslNeutral mallSig S').right = (mallSig.lin, .natom none)) ∧
    (∀ r' : ISynthRule mallSig (litCslToIslNeutral mallSig S),
      ∃ T' ∈ r'.premises, T'.right = (mallSig.lin, .pos (.atom (.inl 0)))) := by
  dsimp only
  constructor
  · refine ⟨.rdr (.here []) (fun h ↦ h) (.bangR (fun _ h ↦ nomatch h)
      (fun _ h ↦ nomatch h)), ?_⟩
    intro S' hS'
    have hEq : S' = ⟨[], [(mallSig.lin, .pos (.atom 0))]⟩ := List.mem_singleton.mp hS'
    subst hEq
    rfl
  · intro r'
    cases r' with
    | rdl sel _ d =>
        cases sel with
        | here =>
            cases d with
            | impL sp d₁ d₂ =>
                cases sp
                cases d₂ with
                | nl _ =>
                    cases d₁ with
                    | bangR _ =>
                        refine ⟨⟨[], (mallSig.lin, .pos (.atom (.inl 0)))⟩, ?_, rfl⟩
                        exact List.mem_singleton.mpr rfl
        | there _ s => exact nomatch s
    | udl _ hu _ => exact False.elim hu

private def naiveCllF1 : llSig.Z × INPlus llSig.Z (CslToIslPA Nat Nat) (CslToIslNA Nat) :=
  (.unr, .neg (c2iNeg (.bang .unr (.patom (.inl 0)))))

private def naiveCllF2 : llSig.Z × INPlus llSig.Z (CslToIslPA Nat Nat) (CslToIslNA Nat) :=
  (.unr, .neg (c2iNeg (.bang .lin (.neg (c2iNeg (.tens (.atom (.inl 0)) .one))))))

private def naiveCllAtom : llSig.Z × INPlus llSig.Z (CslToIslPA Nat Nat) (CslToIslNA Nat) :=
  (.lin, .patom (.inl 0))

private def IsNaiveCllCtx
    (Γ : List (llSig.Z × INPlus llSig.Z (CslToIslPA Nat Nat) (CslToIslNA Nat))) : Prop :=
  ∀ x ∈ Γ, x = naiveCllF1 ∨ x = naiveCllF2 ∨ x = naiveCllAtom

private theorem no_naiveCll_focusR_atom
    {Γ : List (llSig.Z × INPlus llSig.Z (CslToIslPA Nat Nat) (CslToIslNA Nat))}
    (hCtx : ∀ x ∈ Γ, x = naiveCllF1 ∨ x = naiveCllF2) :
    IFocusR llSig Γ (.atom (.inl 0)) → False
  | .pr sel _ => by rcases hCtx _ sel.mem with h | h <;> cases h

private theorem no_naiveCll_focusL_c2iNeg
    {Γ : List (llSig.Z × INPlus llSig.Z (CslToIslPA Nat Nat) (CslToIslNA Nat))}
    {P : IPos llSig.Z (CslToIslPA Nat Nat) (CslToIslNA Nat)} :
    IFocusL llSig Γ (c2iNeg P) (llSig.lin, .pos (.atom (.inl 0))) → False
  | .impL _ _ f₂ => nomatch f₂

private theorem no_naiveCll_neutral_atom
    {Γ : List (llSig.Z × INPlus llSig.Z (CslToIslPA Nat Nat) (CslToIslNA Nat))}
    (hCtx : ∀ x ∈ Γ, x = naiveCllF1 ∨ x = naiveCllF2)
    (d : ISynthProof llSig ⟨Γ, (llSig.lin, .pos (.atom (.inl 0)))⟩) : False := by
  cases d with
  | leaf h => exact nomatch h
  | step r _ =>
      cases r with
      | dr f => exact no_naiveCll_focusR_atom hCtx f
      | rdl sel hr _ =>
          rcases hCtx _ sel.mem with h | h
          · cases h; exact hr rfl
          · cases h; exact hr rfl
      | udl mem _ f =>
          rcases hCtx _ mem.mem with h | h
          · cases h; exact no_naiveCll_focusL_c2iNeg f
          · cases h; exact no_naiveCll_focusL_c2iNeg f

mutual
  private def iSynthDepth {S : INeutral llSig (CslToIslPA Nat Nat) (CslToIslNA Nat)} :
      SynthOpenDeriv (ISynthRule llSig) ISynthRule.premises (fun _ ↦ PEmpty.{1}) S → ℕ
    | .leaf _ => 0
    | .step _ cs => iSynthListDepth cs + 1

  private def iSynthListDepth
      {Ss : List (INeutral llSig (CslToIslPA Nat Nat) (CslToIslNA Nat))} :
      SynthOpenDerivList (ISynthRule llSig) ISynthRule.premises (fun _ ↦ PEmpty.{1}) Ss → ℕ
    | .nil => 0
    | .cons hd tl => max (iSynthDepth hd) (iSynthListDepth tl)
end

private theorem no_naiveCll_synth_aux :
    ∀ n {S : INeutral llSig (CslToIslPA Nat Nat) (CslToIslNA Nat)}
      (d : SynthOpenDeriv (ISynthRule llSig) ISynthRule.premises (fun _ ↦ PEmpty.{1}) S),
      iSynthDepth d ≤ n → IsNaiveCllCtx S.left → S.right = (llSig.lin, .natom none) → False
  | 0, _, .leaf h, _, _, _ => nomatch h
  | 0, _, .step _ _, hle, _, _ => Nat.not_succ_le_zero _ hle
  | n + 1, _, .leaf h, _, _, _ => nomatch h
  | n + 1, ⟨Γ, rhs⟩, .step r cs, hle, hCtx, hRhs => by
      dsimp only at hCtx hRhs
      subst hRhs
      cases r with
      | rdl sel hr _ =>
          rcases hCtx _ sel.mem with h | h | h
          · cases h; exact hr rfl
          · cases h; exact hr rfl
          · cases h
      | udl mem _ f =>
          rcases hCtx _ mem.mem with h | h | h
          · cases h
            cases f with
            | impL sp f₁ f₂ =>
                cases f₂ with
                | nl h₂ =>
                    have hSp := ctxSplit_eq_allLeft_of_allUnrRight sp h₂
                    have hΓ₁ := congrArg Sigma.fst hSp
                    dsimp only at hΓ₁
                    cases hΓ₁
                    cases f₁ with
                    | bangR hSide =>
                        have hOnly : ∀ x ∈ Γ, x = naiveCllF1 ∨ x = naiveCllF2 := by
                          intro x hx
                          rcases hCtx x hx with rfl | rfl | rfl
                          · exact Or.inl rfl
                          · exact Or.inr rfl
                          · exact False.elim (hSide naiveCllAtom hx)
                        cases cs with
                        | cons hd _ =>
                            have hd' : ISynthProof llSig
                                ⟨Γ, (llSig.lin, .pos (.atom (.inl 0)))⟩ := by
                              simpa only [List.append_nil] using hd
                            exact no_naiveCll_neutral_atom hOnly hd'
          · cases h
            cases f with
            | impL sp f₁ f₂ =>
                cases f₂ with
                | nl h₂ =>
                    have hSp := ctxSplit_eq_allLeft_of_allUnrRight sp h₂
                    have hΓ₁ := congrArg Sigma.fst hSp
                    dsimp only at hΓ₁
                    cases hΓ₁
                    cases f₁ with
                    | bangR _ =>
                        cases cs with
                        | cons hd tl =>
                            have hle' : iSynthDepth hd ≤ n :=
                              Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ hle)
                            have hCtx' : IsNaiveCllCtx (Γ ++ [naiveCllAtom]) := by
                              intro x hx
                              rcases List.mem_append.mp hx with hx | hx
                              · exact hCtx x hx
                              · rcases List.mem_singleton.mp hx with rfl
                                exact Or.inr (Or.inr rfl)
                            exact no_naiveCll_synth_aux n hd hle' hCtx' rfl
          · cases h

private theorem no_naiveCll_synth
    {S : INeutral llSig (CslToIslPA Nat Nat) (CslToIslNA Nat)}
    (d : SynthOpenDeriv (ISynthRule llSig) ISynthRule.premises (fun _ ↦ PEmpty.{1}) S)
    (hCtx : IsNaiveCllCtx S.left) (hRhs : S.right = (llSig.lin, .natom none)) : False :=
  no_naiveCll_synth_aux (iSynthDepth d) d (Nat.le_refl _) hCtx hRhs

/-- Counterexample showing that extending Definition 10 (`main.tex:1038-1066`) naively via
`(!_z p)^= = !_z p` breaks global adequacy / provability in CLL (`llSig`): the sequent
`· ; · ⊢ · ; u : !_u p, u : !_l (p ⊸ ⊥)` is derivable in classical CLL (and its repaired
`encCslToIslNeutral` encoding is derivable in intuitionistic CLL), whereas its literal naive
encoding `litCslToIslNeutral llSig S` is unprovable in intuitionistic CLL. -/
public theorem naiveBangPos_fails_global_adequacy_cll :
    let S : CNeutral llSig Nat Nat :=
      ⟨[], [(.unr, .pos (.bang .unr (.patom 0))),
            (.unr, .pos (.bang .lin (.neg (.imp (.atom 0) .bot))))]⟩
    Nonempty (CProof llSig (.neutral S)) ∧
    Nonempty (IProof llSig (.neutral (encCslToIslNeutral llSig S))) ∧
    IsEmpty (IProof llSig (.neutral (litCslToIslNeutral llSig S))) := by
  let S : CNeutral llSig Nat Nat :=
    ⟨[], [(.unr, .pos (.bang .unr (.patom 0))),
          (.unr, .pos (.bang .lin (.neg (.imp (.atom 0) .bot))))]⟩
  have hC : Nonempty (CProof llSig (.neutral S)) := by
    refine ⟨.udr (.here _) rfl (.bangR (fun _ h ↦ nomatch h) ?_ ?_)⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · trivial
      · rcases List.mem_singleton.mp hy with rfl
        trivial
    · refine .arPos (.here []) (.activeDone
        (.udr (.there _ (.here _)) rfl (.bangR (fun _ h ↦ nomatch h) ?_ ?_)))
      · intro y _; trivial
      · refine .impR (.here []) (.alPos (.here []) (.botR (.here []) (.activeDone
          (.rdr (.there _ (.there _ (.here []))) (fun h ↦ by cases h)
            (.pr (.here []) AllUnr.nil ?_)))))
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · rfl
        · rcases List.mem_singleton.mp hy with rfl
          rfl
  refine ⟨hC, (cslToIsl_rawProof_iff llSig S).mp hC, ⟨fun d ↦ ?_⟩⟩
  have hS := (iProof_nonempty_iff_iSynthProof (litCslToIslNeutral llSig S)).mp ⟨d⟩
  refine hS.elim fun sp ↦ no_naiveCll_synth sp ?_ rfl
  intro x hx
  change x ∈ [naiveCllF1, naiveCllF2] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact Or.inl rfl
  · rcases List.mem_singleton.mp hx with rfl
    exact Or.inr (Or.inl rfl)

/-- Concrete non-degenerate witness on a strictly polarity-switching classical theorem in MALL:
`l : n ; · ⊢ · ; l : !_l n` is provable in both classical MALL and its literal Definition 11
(`main.tex:1070-1087`) intuitionistic MALL encoding via `cslToIsl_globallyAdequate`. -/
public theorem mall_cslToIsl_strict_witness :
    let S : CNeutral mallSig Nat Nat :=
      ⟨[(mallSig.lin, .neg (.atom 0))],
       [(mallSig.lin, .pos (.bang mallSig.lin (.neg (.atom 0))))]⟩
    S.IsStrictlyPolar ∧
    Nonempty (CSynthProof mallSig S) ∧
    Nonempty (ISynthProof mallSig (litCslToIslNeutral mallSig S)) := by
  let S : CNeutral mallSig Nat Nat :=
    ⟨[(mallSig.lin, .neg (.atom 0))],
     [(mallSig.lin, .pos (.bang mallSig.lin (.neg (.atom 0))))]⟩
  have hStr : S.IsStrictlyPolar := by
    refine ⟨?_, ?_⟩
    · intro x hx; rcases List.mem_singleton.mp hx with rfl; trivial
    · intro y hy; rcases List.mem_singleton.mp hy with rfl; trivial
  have hC : Nonempty (CSynthProof mallSig S) := by
    refine ⟨.step (.rdr (.here []) (fun h ↦ h) (.bangR (fun _ _ ↦ trivial)
      (fun _ h ↦ nomatch h))) (.cons ?_ .nil)⟩
    exact .step (.rdl (.here []) (fun h ↦ h)
      (.nl (.here []) AllUnr.nil AllUnr.nil)) .nil
  refine ⟨hStr, hC, ?_⟩
  rw [← encCslToIslNeutral_eq_lit_of_strict mallSig hStr]
  exact (cslToIsl_globallyAdequate mallSig S).mp hC

end Counterexamples

end Papers.arxiv_1006_3134
