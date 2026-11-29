module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxRootLeafDefinitions
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramRawIntroTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalLiteralAuxFallback (sourceIsAux)
open NumberedWindowInternalLiteralAuxRootLeaf (functionLambdaHeader)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2 (betaPayload)

/-- Lift the actual tag-six root leaf into the same physical typed raw
checker used by the selected window. The four endpoint windows are
the actual typed reports on the unchanged source and target. -/
def BetaRawRootIntro : Prop :=
  ∀ (C : Program 3) (s : Settings) (rawBase base : Program 2) (leaf : Nat → Program 3)
      (other : Program 3) (rawT V T : Program 1) (B : Positive (Fin 1))
      (α : Type) (Γ : List (Formula α)) (ctx ty q r : OTerm α),
    let tape : Fin 3 → OTerm α := ![q,betaPayload,r]
    let A := coveredMemoWindow C s rawBase rawT V
    let Z := strictSealedWindow C s base T
    D B Γ (bit sourceIsAux tape) →
    D B Γ (bit (leaf 6) tape) →
    D B Γ (bit functionLambdaHeader tape) →
    D B Γ (unary V (suc z) q) →
    D B Γ (unary V (suc z) r) →
    D B Γ (windowAt A ctx ty q) → D B Γ (windowAt A ctx ty r) →
    D B Γ (windowAt Z ctx ty q) → D B Γ (windowAt Z ctx ty r) →
    D B Γ (programGraph (guardedRaw (strictDualRaw C s leaf other rawBase base rawT V T))
      (suc z) ![ctx,ty,q,rootWitnessTerm betaPayload,r])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramRawIntroTargetsV1
