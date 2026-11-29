module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictDualChildProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalLiteralAuxFallback (sourceIsAux)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)

/-- Rule 6 with no fields, before wrapping it in the raw root selector. -/
def betaPayload {α : Type} : OTerm α :=
  rawCons (numeral 6) z

/-- The accepted installed step with the literal beta selector exposes the
actual beta rule on the same source and raw output. -/
def LiteralBetaRootLeaf : Prop :=
  ∀ (C : Program 3) (s : Settings) (U rawBase base : Program 2)
      (leaf : Nat → Program 3) (other : Program 3) (rawT V T i cv tv : Program 1)
      (L : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty q r : OTerm α),
    let w := rootWitnessTerm (betaPayload : OTerm α)
    let betaLeaf := withBetaLeaf V U leaf
    let raw := rawWithTarget i cv tv (guardedRaw
      (strictDualRaw C s betaLeaf other rawBase base rawT V T)) L
    D B Γ (bit sourceIsAux ![q,betaPayload,r]) →
    D B Γ (programGraph raw (suc z) ![ctx,ty,q,w,r]) →
    D B Γ (bit (betaLeaf 6) ![q,betaPayload,r])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2
