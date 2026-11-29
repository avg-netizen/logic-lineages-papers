module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSlotTargetsV1

/-! A typed bound carrier retains its selected lexical coordinate and its physical slot. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentBoundCoordinatesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteScalar finiteCodes)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalProbeTargets (typeCode)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open NumberedWindowScalarAlgorithm (Settings)
open SourceComputabilityFormulaSupportProof (numeral)
open Paper16AccessibilityMilestoneBoundNeutralTargetsV2 (boundSource)
open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1 (finiteResultBase)
open Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1 (boundFrontWindow)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (typedOn carrierOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (variableFrontWindow)

def ScalarCoordinateReports : Prop :=
  ∀ (cv tv : Program 1) (Q L : Program 3) (codes : List Nat)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q ctx ty raw : OTerm α),
    Nonempty (Derivation B Γ (unary (finiteScalar (addressScalar cv tv Q L) codes) (suc z) q)) →
    Nonempty (Derivation B Γ (addressReport q ctx ty raw)) →
    Nonempty (Derivation B Γ (unary cv (suc z) ctx)) ∧
    Nonempty (Derivation B Γ (windowAt Q ctx ty raw)) ∧
    Nonempty (Derivation B Γ (programGraph L (suc raw) ![ctx,ty,raw]))

open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1 (coherentBase)

def CoherentBoundCoordinateCases : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W) (c : Nat)
    (s : Settings) (inner lexical : Program 2) (T V M : Program 1)
    (ρ : Ty) (α : Type) (Γ : List (Formula α)) (b : OTerm α) (goal : Formula α),
    let Tg := selectedBiAuxType s T A.typeGuard
    let base := coherentBase (finiteResultBase s (variableFrontWindow Tg (boundFrontWindow Tg inner))) lexical
    let Q := joinedAuxiliaryWindow s base Tg V A.typeGuard M
    A.scalar = finiteScalar (addressScalar A.contextGuard A.typeGuard Q A.least) (finiteCodes W) →
    D A.presentation c Γ (carrierOn A c b) →
    D A.presentation c Γ (typedOn A ρ b) →
    D A.presentation c Γ (atom boundSource b) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (ctx idx : OTerm β),
      let ty := (numeral (typeCode (formulaType ρ)) : OTerm β)
      let raw := namedTerm 1 ty idx
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D A.presentation c Δ (eqn (b.relabel j) (addressTerm ctx ty raw)) →
      D A.presentation c Δ (addressReport (b.relabel j) ctx ty raw) →
      D A.presentation c Δ (programGraph slotCheck (suc z) ![idx,ctx,ty]) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentBoundCoordinatesTargetsV1
