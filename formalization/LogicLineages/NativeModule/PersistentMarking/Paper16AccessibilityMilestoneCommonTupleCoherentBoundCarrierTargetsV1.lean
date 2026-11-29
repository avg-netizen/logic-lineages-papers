module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleBoundLeafTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundObserverTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneTypedRowsTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBoundNeutralTargetsV2

/-! The exact predecessor carrier on the selected arithmetic programs. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentBoundCarrierTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteScalar finiteCodes)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralRankForwardRowsProof (OpenRankTypeGuards)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast MemoSelectedReports)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalProbeTargets (typeCode)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open NumberedWindowScalarAlgorithm (Settings)
open SourceComputabilityFormulaSupportProof (numeral)
open Paper16AccessibilityMilestoneBoundNeutralTargetsV2 (boundSource)
open Paper16AccessibilityMilestoneStructuralStackBoundObserverTargetsV1 (boundObserver)
open Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1 (boundFrontWindow)
open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1 (finiteResultBase)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (typedOn carrierOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (variableFrontWindow)

open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1 (coherentBase)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (finiteTypeProgram lexicalBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)

def CoherentBoundCarrierInContext : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (s : Settings) (X inner : Program 2) (F Decl DA R HV V M : Program 1),
    let tv := A.typeGuard
    let T := finiteTypeProgram s tv
    let Pl := typedTermPrograms s F Decl DA R tv HV
    let Tg := selectedBiAuxType s T tv
    let baseM := namedMeasureBase M
    let former := finiteResultBase s (variableFrontWindow Tg (boundFrontWindow Tg inner))
    let base := coherentBase former (lexicalBase Pl)
    let C := measuredStrictCover V tv baseM
    let Q := joinedAuxiliaryWindow s base Tg V tv baseM
    let Base := joinedBiAuxBase s X base Tg V tv baseM
    let E := recursiveTypedMemo Base
    A.scalar = finiteScalar (addressScalar A.contextGuard tv Q A.least) (finiteCodes W) →
    A.least = memoFilteredLeast C Base s →
    s.types = finiteCodes W →
    OpenRankTypeGuards W Tg tv →
    MemoSelectedReports C s Base →
    Preserves E boundObserver →
    ∀ (c : Nat), CarrierTypingCases A c →
      ∀ (ρ : Ty) (α : Type) (Γ : List (Formula α)) (ctx i parsed : OTerm α),
      let ty := (numeral (typeCode (formulaType ρ)) : OTerm α)
      let raw := namedTerm 1 ty i
      let q := addressTerm ctx ty raw
      D A.presentation c Γ (literalMembership (finiteCodes W) ty) →
      D A.presentation c Γ (unary parser (suc parsed) ctx) →
      D A.presentation c Γ (unary A.contextGuard (suc z) ctx) →
      D A.presentation c Γ (programGraph slotCheck (suc z) ![i,ctx,ty]) →
      D A.presentation c Γ (unary V (suc z) raw) →
      D A.presentation c Γ (carrierOn A c q) ∧
      D A.presentation c Γ (typedOn A ρ q) ∧
      D A.presentation c Γ (atom boundSource q) ∧
      D A.presentation c Γ (windowAt Q ctx ty raw) ∧
      D A.presentation c Γ (programGraph A.least (suc raw) ![ctx,ty,raw])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentBoundCarrierTargetsV1
