module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLexicalSourceTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverTypeLeafIntrinsicTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalChosenAuxMeasureCombineDefinitions
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLambdaFormationTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge GorbowPRProgram GorbowVerifierNormalization
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowAnnotationAlgorithm (arrow)
open NumberedWindowFieldAlgorithm (unpackNode)
open NumberedWindowInternalAuxWindowMemoTargets
  (intrinsicType intrinsicWindow typeGuard IntrinsicWindowCalibrated)
open NumberedWindowInternalAuxWindowStepTargets (TypeGuardCalibrated)
open NumberedWindowInternalSettingsGrammarGuardNumericTargets (GrammarTypeInclusion)
open NumberedWindowInternalSparseTypedRawTargets (packedWindow)
open NumberedWindowInternalSparsePathEnvelope (applyUnary field)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFactoredAuxOwnCoverTargets (typesTerm)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalCoverTypeLeafIntrinsicTargets (onRaw leafTypeTest)
open NumberedWindowInternalChosenAuxMeasureCombine (callOne)
open NumberedWindowInternalCoverLambdaLexicalWindowTargets (lambdaOldBody lambdaArrowCode lambdaLexicalResult)
open NumberedWindowInternalCoverNumberedTypeWindowTargets (numberedTypeWindow)
open NumberedWindowInternalAuxWindowOpenTargets (windowGraph)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)

def windowTypeTerm (s : Settings) (α : Type) : OTerm α := numeral (Encodable.encode s.window.1)

def windowTypeMember (s : Settings) : Program 1 :=
  .composition scratchMember ![literal 1 (Encodable.encode s.window.1),.projection 0]

def lambdaFormationDomain (s : Settings) (T : Program 1) : Program 2 :=
  conjunction (onRaw (leafTypeTest s)) (onRaw (applyUnary T (field 0)))

def lambdaFormationArrow (s : Settings) (base : Program 2) (T : Program 1) : Program 2 :=
  callOne (windowTypeMember s) (lambdaArrowCode s base T)

def lambdaFormationResult (s : Settings) (base : Program 2) (T : Program 1) : Program 2 :=
  branch (normalize (lambdaFormationArrow s base T)) (constantZero 2) (lambdaLexicalResult s base T)

def lambdaFormationBody (s : Settings) (base : Program 2) (T : Program 1) : Program 2 :=
  branch (lambdaOldBody s base T) (constantZero 2) (lambdaFormationResult s base T)

/-- On the literal lambda branch, check its original domain in both
type tables, its body at the original pushed context, and the rebuilt
arrow's membership. The original base remains the other branch. -/
def lambdaFormationBase (s : Settings) (base : Program 2) (T : Program 1) : Program 2 :=
  branch (onRaw (header 2 2)) base
    (branch (normalize (lambdaFormationDomain s T)) (constantZero 2) (lambdaFormationBody s base T))

def LiteralLambdaWindowEquation : Prop :=
  ∀ (s : Settings) (ctx raw dom body : Nat),
    unpackNode raw = some (2,[dom,body]) →
    let cod := intrinsicType body
    let result := arrow dom cod
    intrinsicWindow s ctx raw =
      if typeGuard s dom && s.window.1.contains result &&
          packedWindow s (pair dom ctx+1) cod body
        then result + 1 else 0

def LambdaFormationBaseFit : Prop :=
  ∀ (s : Settings) (base : Program 2) (T : Program 1), GrammarTypeInclusion s →
    IntrinsicWindowCalibrated s base → TypeGuardCalibrated s T →
    IntrinsicWindowCalibrated s (lambdaFormationBase s base T)

def OpenLambdaFormationAtBase : Prop :=
  ∀ (s : Settings) (base : Program 2) (T : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx dom cod body : OTerm α),
    D B Γ (memberGraph (typesTerm s α) dom) →
    D B Γ (unary T (suc z) dom) →
    D B Γ (memberGraph (windowTypeTerm s α) (rawCons dom cod)) →
    D B Γ (windowGraph (numberedTypeWindow s base T) (rawCons dom ctx) cod body) →
    D B Γ (programGraph (lambdaFormationBase s base T) (suc (rawCons dom cod)) ![ctx,lambdaTerm dom body])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLambdaFormationTargetsV2
