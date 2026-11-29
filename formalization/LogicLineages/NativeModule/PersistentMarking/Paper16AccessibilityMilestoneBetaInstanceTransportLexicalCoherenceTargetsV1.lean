module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open LogicLineages.ComputabilityKnowledge GorbowPRProgram GorbowVerifierNormalization
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalAuxWindowMemoTargets (IntrinsicWindowCalibrated)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)

def intrinsicAgreement (old lexical : Program 2) : Program 2 :=
  .composition equalityTest ![old,lexical]

/-- Same original reported output, with the lexical seed observed at the
same address and result. -/
def coherentBase (old lexical : Program 2) : Program 2 :=
  branch (normalize (intrinsicAgreement old lexical)) (constantZero 2) old

def CoherentBaseFit : Prop :=
  ∀ (s : Settings) (old lexical : Program 2),
    IntrinsicWindowCalibrated s old → IntrinsicWindowCalibrated s lexical →
    IntrinsicWindowCalibrated s (coherentBase old lexical)

def OpenCoherentBase : Prop :=
  ∀ (old lexical : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx raw ty : OTerm α),
    D B Γ (graph2 (coherentBase old lexical) (suc ty) ctx raw) ↔
    D B Γ (graph2 old (suc ty) ctx raw) ∧ D B Γ (graph2 lexical (suc ty) ctx raw)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1
