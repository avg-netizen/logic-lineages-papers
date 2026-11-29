module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOrdinaryImageTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBagImageProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePropositionalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Retain an actual ordinary constructor exchange or its deterministic image equality.
Frozen target SHA-256 `74716df209947a38de003d2b1b32cdedee486379dac01dcaa4d66b5dd73dc785`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOrdinaryImageProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenSparsePairStrict)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1 (exact_MatrixProjectedOrdinary)
open Paper16AccessibilityMilestoneRawDepthChildProofV1 (exact_PackedRawFieldBound)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeFieldLinksTargetsV1 (comparedDeclaration)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsProofV1 (exact_OpenExchangeTermParts)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1 (exact_SparseConsCongruence)
open Paper16AccessibilityMilestoneStructuralStackExchangePropositionalProofV1
  (exact_ExchangeDisjunctionLeft exact_ExchangeDisjunctionRight exact_ExchangeDisjunctionMap)
open Paper16AccessibilityMilestoneStructuralStackExchangeBagImageProofV1 (exact_OpenExchangeBagImage)
open Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageTargetsV1 (rawExchangeImage)
open Paper16AccessibilityMilestoneStructuralStackExchangeOrdinaryImageTargetsV1
open SourceComputabilityFormulaSupportProof (numeral)

theorem exact_OpenExchangeOrdinaryImage : OpenExchangeOrdinaryImage := by
  intro H Dec bound B α Γ input depth h k args args' l r X Y source target out out'
    old mappedL mappedR earlier
  refine ⟨exact_MatrixProjectedOrdinary bound B α Γ input depth h args l mappedL,
    exact_MatrixProjectedOrdinary bound B α Γ input depth k args' r mappedR,?_⟩
  let heads := programGraph H (suc z) ![h,k]
  let declared := programGraph (comparedDeclaration Dec) (suc z) ![h,k]
  let bags := programGraph rawExchangeBag (suc z) ![args,args']
  let atHead := heads ⊓ (declared ⊓ bags)
  let atArgs := eqn h k ⊓ programGraph Y (suc z) ![args,args']
  let outGraph := programGraph X (suc z) ![out,out']
  let goal := rawExchangeImage X out out'
  have stage := (exact_OpenExchangeTermParts H Dec rawExchangeBag 4 2 B α Γ [h,args] [k,args']
    (by decide) rfl rfl).mp old
  have afterHead : D B (atHead :: Γ) goal := by
    let Δ := atHead :: Γ
    let move {p : Formula α} (x : D B Γ p) : D B Δ p :=
      x.map (Derivation.weakening (fun _ q => List.mem_cons_of_mem _ q))
    let known : Derivation B Δ atHead := .hypothesis List.mem_cons_self
    obtain ⟨perm⟩ := exact_OpenExchangeBagImage bound B α Δ input depth args args' l r
      ⟨.conjunctionRight (.conjunctionRight known)⟩ (move mappedL) (move mappedR)
    have program : D B Δ outGraph :=
      (exact_OpenExchangeTermParts H Dec rawExchangeBag 4 2 B α Δ [h,l] [k,r] (by decide) rfl rfl).mpr
        (exact_ExchangeDisjunctionLeft B α Δ _ (eqn h k ⊓ programGraph Y (suc z) ![l,r])
          ⟨.conjunctionIntroduction (.conjunctionLeft known)
            (.conjunctionIntroduction (.conjunctionLeft (.conjunctionRight known)) perm)⟩)
    exact exact_ExchangeDisjunctionRight B α Δ (eqn out out') outGraph program
  have afterArgs : D B (atArgs :: Γ) goal := by
    let Δ := atArgs :: Γ
    let move {p : Formula α} (x : D B Γ p) : D B Δ p :=
      x.map (Derivation.weakening (fun _ q => List.mem_cons_of_mem _ q))
    let known : Derivation B Δ atArgs := .hypothesis List.mem_cons_self
    have less := exact_OpenSparsePairStrict B α Δ args args' source target
      (exact_PackedRawFieldBound B α Δ (numeral 4) [h,args] args (by simp))
      (exact_PackedRawFieldBound B α Δ (numeral 4) [k,args'] args' (by simp))
    have claim := earlier Δ (fun _ q => List.mem_cons_of_mem _ q) less
      ⟨.conjunctionRight known⟩ (move mappedL) (move mappedR)
    apply exact_ExchangeDisjunctionMap B α Δ (eqn l r) (programGraph Y (suc z) ![l,r]) (eqn out out') outGraph _ _ claim
    · let Ω := eqn l r :: Δ
      have inner := exact_SparseConsCongruence B α Ω l r z z ⟨.hypothesis List.mem_cons_self⟩ ⟨refl z⟩
      have body := exact_SparseConsCongruence B α Ω h k (rawCons l z) (rawCons r z)
        ⟨Derivation.weakening (fun _ q => List.mem_cons_of_mem _ q) (.conjunctionLeft known)⟩ inner
      exact exact_SparseConsCongruence B α Ω (numeral 4) (numeral 4) _ _ ⟨refl (numeral 4)⟩ body
    · let Ω := programGraph Y (suc z) ![l,r] :: Δ
      exact (exact_OpenExchangeTermParts H Dec rawExchangeBag 4 2 B α Ω [h,l] [k,r]
        (by decide) rfl rfl).mpr (exact_ExchangeDisjunctionRight B α Ω
          (heads ⊓ (declared ⊓ programGraph rawExchangeBag (suc z) ![l,r])) _
          ⟨.conjunctionIntroduction
            (Derivation.weakening (fun _ q => List.mem_cons_of_mem _ q) (.conjunctionLeft known))
            (.hypothesis List.mem_cons_self)⟩)
  obtain ⟨choose⟩ := stage
  obtain ⟨hCase⟩ := afterHead
  obtain ⟨aCase⟩ := afterArgs
  exact ⟨disjunctionElimination choose (.implicationIntroduction hCase) (.implicationIntroduction aCase)⟩

#print axioms exact_OpenExchangeOrdinaryImage

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOrdinaryImageProofV1
