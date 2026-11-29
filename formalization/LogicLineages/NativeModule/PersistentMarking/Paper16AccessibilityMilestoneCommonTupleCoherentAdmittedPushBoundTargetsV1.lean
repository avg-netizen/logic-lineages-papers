module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleBoundLeafTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVariableFrontSyntaxTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundCoordinatesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1

/-! The selected addressed stack satisfies the complete original pushed-bound row. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentAdmittedPushBoundTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverSelectedValidityTargets (selectedValidity)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralRankForwardRowsProof (OpenRankTypeGuards)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (MemoSelectedReports memoFilteredLeast)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1 (finiteResultBase)
open Paper16AccessibilityMilestoneStructuralStackBoundObserverTargetsV1 (boundObserver)
open Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1 (boundSyntax)
open Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1 (boundFrontWindow)
open Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1 (admittedStack)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (pushed instantiated typedOn carrierOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (variableFrontWindow)
open Paper16AccessibilityMilestoneVariableFrontSyntaxTargetsV2 (variableFrontSyntax)

open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1 (coherentBase)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (finiteTypeProgram lexicalBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)

def CoherentAdmittedPushBound : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (s : Settings) (X inner seed : Program 2) (F Decl DA R HV V₀ M head : Program 1) (argument : Program 2),
    let tv := A.typeGuard
    let T := finiteTypeProgram s tv
    let Pl := typedTermPrograms s F Decl DA R tv HV
    let Tg := selectedBiAuxType s T tv
    let V := variableFrontSyntax tv (selectedValidity (boundSyntax tv V₀))
    let baseM := namedMeasureBase M
    let former := finiteResultBase s (variableFrontWindow Tg (boundFrontWindow Tg inner))
    let base := coherentBase former (lexicalBase Pl)
    let C := measuredStrictCover V tv baseM
    let Q := joinedAuxiliaryWindow s base Tg V tv baseM
    let Base := joinedBiAuxBase s X base Tg V tv baseM
    let E := recursiveTypedMemo Base
    let P := admittedStack A.scalar A.contextGuard A.least seed head argument
    A.scalar = finiteScalar (addressScalar A.contextGuard tv Q A.least) (finiteCodes W) →
    A.least = memoFilteredLeast C Base s →
    s.types = finiteCodes W →
    OpenRankTypeGuards W Tg tv →
    MemoSelectedReports C s Base →
    Preserves E boundObserver →
    ∀ (c : Nat), CarrierTypingCases A c →
    ∀ (σ ρ : Ty), σ ∈ K → ρ ∈ K →
      ∀ (α : Type) (Γ : List (Formula α)) (u e stack b w : OTerm α) (goal : Formula α),
    D A.presentation c Γ (pushed P (formulaType σ) u e stack) →
    D A.presentation c Γ (carrierOn A c b) →
    D A.presentation c Γ (atom P.bound b) →
    D A.presentation c Γ (typedOn A ρ b) →
    D A.presentation c Γ (instantiated P stack b w) →
    (ρ = σ → D A.presentation c (eqn w u :: Γ) goal) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (b' : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (carrierOn A c b') →
      D A.presentation c Δ (atom P.bound b') →
      D A.presentation c Δ (typedOn A ρ b') →
      D A.presentation c Δ (instantiated P (e.relabel j) b' (w.relabel j)) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentAdmittedPushBoundTargetsV1
