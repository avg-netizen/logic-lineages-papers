module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackScalarFrameTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoLeastLawsProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypeMembershipTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnFixedPointProof

/-! Rebuild the actual selected scalar at a typed raw image. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackDestinationScalarTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteScalar)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast MemoSelectedReports)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn leastOnGraph)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (WindowEndpoints)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

def ScalarAtImageLeast : Prop :=
  ∀ (s : Settings) (cv tv : Program 1) (C Q : Program 3) (Base : Program 4) (codes : List Nat),
    let E := recursiveTypedMemo Base
    let L := memoFilteredLeast C Base s
    let i := finiteScalar (addressScalar cv tv Q L) codes
    WindowEndpoints Q E →
    Preserves E (packedLeastOn C E s) →
    MemoSelectedReports C s Base →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (dst ty image selected : OTerm α),
      G B Γ cv (suc z) ![dst] →
      G B Γ tv (suc z) ![ty] →
      Nonempty (Derivation B Γ (literalMembership codes ty)) →
      Nonempty (Derivation B Γ (windowAt Q dst ty image)) →
      Nonempty (Derivation B Γ (leastOnGraph C E s dst ty image selected)) →
      G B Γ i (suc z) ![addressTerm dst ty selected] ∧
      G B Γ L (suc selected) ![dst,ty,image] ∧
      G B Γ L (suc selected) ![dst,ty,selected]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackDestinationScalarTargetsV1
