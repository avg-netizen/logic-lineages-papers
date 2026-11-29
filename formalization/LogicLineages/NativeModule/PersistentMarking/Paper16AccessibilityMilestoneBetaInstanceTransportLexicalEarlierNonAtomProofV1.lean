module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierNonAtomTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverInstallNonAuxWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLexicalBaseCutProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTapeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierNonAtomProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open NumberedWindowInternalSparseRawRunRootTapeProof (rejectLeft)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept)
open LogicLineages.ComputabilityKnowledge GorbowPRProgram GorbowVerifierNormalization
open NumberedWindowScalarAlgorithm (Settings)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody makeUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalCoverTypeLeafIntrinsicTargets (onRaw leafIntrinsicBase leafTypeTest)
open NumberedWindowInternalCoverNamedResultTargets (namedResultAt namedResultBase namedPositiveResult)
open NumberedWindowInternalCoverNamedLeafIntrinsicTargets (namedGrammarAt namedGrammarBase grammarGuard)
open NumberedWindowInternalCoverLexicalBoundWindowTargets (lexicalBoundBase lexicalGuard)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalCoverHeadWindowTargets
  (grammarHeadAt headBaseAt grammarHeadBase headPositive storedHeadInGrammar)
open NumberedWindowInternalCoverNumberedTypeWindowTargets
  (numberedTypeBase numberedTypeGuard numberedGrammarType numberedTypeWindow)
open NumberedWindowInternalCoverFittedInductionDispatchTargets (fittedWindowBase)
open NumberedWindowInternalSettingsGrammarGuardDefinitions (grammarTypeAt refitGuard)
open NumberedWindowInternalCoverInstallNonAuxWindowProof (exact_OpenCoverInstallNonAuxWindow)
open NumberedWindowInternalAuxWindowOpenTargets (windowGraph)
open NumberedWindowInternalCoverLambdaLexicalBaseCutProof (liftRawReport)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (exact_OpenLiteralOtherTag)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (contextParsed variableWindowValue)
open Paper16AccessibilityMilestoneStructuralStackBottomFrontTargetsV2 (bottomFrontWindow)
open Paper16AccessibilityMilestoneStructuralStackNullaryFrontTargetsV1
  (nullaryHead nullaryHeadBase emptyField closedContextCall)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierNonAtomTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem skipHeader (tag actual arity : Nat) (fields : List (OTerm α))
    (different : actual ≠ tag) (ctx out : OTerm α) (P Q : Program 2)
    (kept : D B Γ (programGraph P out ![ctx,rawCons (numeral actual) (packedBody fields)])) :
    D B Γ (programGraph (branch (onRaw (header tag arity)) P Q) out
      ![ctx,rawCons (numeral actual) (packedBody fields)]) :=
  zeroBranchIntro (onRaw (header tag arity)) P Q out ![ctx,_]
    (liftRawReport (header tag arity) ctx _ z (exact_OpenLiteralOtherTag tag actual arity fields different))
    kept

private theorem putGuard (P : Program 2) (C : Program 1) (ctx raw out : OTerm α)
    (allowed : D B Γ (unary C (suc z) raw))
    (kept : D B Γ (programGraph P out ![ctx,raw])) :
    D B Γ (programGraph (branch (normalize (onRaw C)) (constantZero 2) P) out ![ctx,raw]) :=
  successorBranchIntro (normalize (onRaw C)) (constantZero 2) P out z ![ctx,raw]
    (normalizeAccept (onRaw C) ![ctx,raw] (liftRawReport C ctx raw (suc z) allowed)) kept

private theorem keepNonAtom (s : Settings) (P : Program 2)
    (tag : Nat) (fields : List (OTerm α)) (ctx out : OTerm α)
    (notFree : tag ≠ 0) (notBound : tag ≠ 1) (notType : tag ≠ 3)
    (held : D B Γ (programGraph P out ![ctx,rawCons (numeral tag) (packedBody fields)])) :
    D B Γ (programGraph (fittedWindowBase s P) out ![ctx,rawCons (numeral tag) (packedBody fields)]) := by
  have namedBound := skipHeader 1 tag 2 fields notBound ctx out P (namedPositiveResult P) held
  have named : D B Γ (programGraph (namedResultBase P) out ![ctx,_]) :=
    skipHeader 0 tag 2 fields notFree ctx out (namedResultAt true P)
      (namedPositiveResult (namedResultAt true P)) namedBound
  have lexical : D B Γ (programGraph (lexicalBoundBase (namedResultBase P)) out ![ctx,_]) :=
    skipHeader 1 tag 2 fields notBound ctx out (namedResultBase P)
      (branch (normalize lexicalGuard) (constantZero 2) (namedResultBase P)) named
  let L := lexicalBoundBase (namedResultBase P)
  have boundGrammar : D B Γ (programGraph (namedGrammarAt true s L) out ![ctx,_]) :=
    skipHeader 1 tag 2 fields notBound ctx out L (grammarGuard s L) lexical
  have namedGrammar : D B Γ (programGraph (namedGrammarBase s L) out ![ctx,_]) :=
    skipHeader 0 tag 2 fields notFree ctx out (namedGrammarAt true s L)
      (grammarGuard s (namedGrammarAt true s L)) boundGrammar
  let N := namedGrammarBase s L
  exact skipHeader 3 tag 1 fields notType ctx out N
    (branch (normalize (onRaw (leafTypeTest s))) (constantZero 2) N) namedGrammar

private theorem installNonAtom (s : Settings) (base : Program 2) (T : Program 1)
    (tag : Nat) (fields : List (OTerm α)) (ctx result : OTerm α) (nonaux : tag ≠ 6)
    (held : D B Γ (programGraph (earlierFitted s base) (suc result)
      ![ctx,rawCons (numeral tag) (packedBody fields)])) :
    D B Γ (windowGraph (numberedTypeWindow s base T) ctx result
      (rawCons (numeral tag) (packedBody fields))) :=
  exact_OpenCoverInstallNonAuxWindow (earlierFitted s base) (refitGuard s T) B α Γ ctx
    (pairTerm (numeral tag) (packedBody fields)) result
    (exact_OpenLiteralOtherTag 6 tag 4 fields nonaux) held

set_option maxHeartbeats 430000 in
theorem exact_OpenEarlierLambdaWindow : OpenEarlierLambdaWindow := by
  intro s seed T B α Γ ctx dom child result held
  let fields := [dom,child]
  let raw := lambdaTerm dom child
  let out := suc result
  let P := bottomFrontWindow T seed
  let E := earlierSeed seed T
  have bottom : D B Γ (programGraph P out ![ctx,raw]) :=
    skipHeader 3 2 1 fields (by decide) ctx out seed (variableWindowValue T) held
  let both := conjunction (emptyField 3) (emptyField 4)
  have not4 : D B Γ (unary (header 4 2) z raw) :=
    exact_OpenLiteralOtherTag 4 2 2 fields (by decide)
  have not5 : D B Γ (unary (header 5 5) z raw) :=
    exact_OpenLiteralOtherTag 5 2 5 fields (by decide)
  have noNullary : D B Γ (unary nullaryHead z raw) :=
    zeroBranchIntro (header 4 2) (conjunction (header 5 5) both) (emptyField 1)
      z ![raw] not4 (rejectLeft (header 5 5) both ![raw] not5)
  have base : D B Γ (programGraph E out ![ctx,raw]) :=
    zeroBranchIntro (onRaw nullaryHead) P (branch contextParsed (constantZero 2) (closedContextCall P))
      out ![ctx,raw] (liftRawReport nullaryHead ctx raw z noNullary) bottom
  let N := numberedTypeBase s E
  have numbered : D B Γ (programGraph N out ![ctx,raw]) :=
    skipHeader 5 2 5 fields (by decide) ctx out E (numberedTypeGuard s E) base
  have head5 : D B Γ (programGraph (headBaseAt true s N) out ![ctx,raw]) :=
    skipHeader 5 2 5 fields (by decide) ctx out N (headPositive s N) numbered
  have head4 : D B Γ (programGraph (grammarHeadBase s N) out ![ctx,raw]) :=
    skipHeader 4 2 2 fields (by decide) ctx out (headBaseAt true s N)
      (headPositive s (headBaseAt true s N)) head5
  exact installNonAtom s E T 2 fields ctx result (by decide)
    (keepNonAtom s (grammarHeadBase s N) 2 fields ctx out (by decide) (by decide) (by decide) head4)

set_option maxHeartbeats 430000 in
theorem exact_OpenEarlierOrdinaryWindow : OpenEarlierOrdinaryWindow := by
  intro s base T B α Γ ctx head args result held member
  let fields := [head,args]
  let raw := ordinaryKey head args
  let out := suc result
  let N := numberedTypeBase s base
  let H := headBaseAt true s N
  have key : D B Γ (unary (literal 1 4) (numeral 4) raw) := literalGraph 4 ![raw]
  have shape := packedNode (literal 1 4) (numeral 4) fields key
  have numbered : D B Γ (programGraph N out ![ctx,raw]) :=
    skipHeader 5 4 5 fields (by decide) ctx out base (numberedTypeGuard s base) held
  have no5 : D B Γ (programGraph H out ![ctx,raw]) :=
    skipHeader 5 4 5 fields (by decide) ctx out N (headPositive s N) numbered
  have named : D B Γ (unary (storedHeadInGrammar s) (suc z) raw) :=
    makeUnary (grammarHeadAt s) (field 0) (suc z) raw head member shape.2.1
  have accepted : D B Γ (programGraph (headPositive s H) out ![ctx,raw]) :=
    putGuard H (storedHeadInGrammar s) ctx raw out named no5
  have heads : D B Γ (programGraph (grammarHeadBase s N) out ![ctx,raw]) :=
    successorBranchIntro (onRaw (header 4 2)) H (headPositive s H) out z ![ctx,raw]
      (liftRawReport (header 4 2) ctx raw (suc z) shape.1) accepted
  exact installNonAtom s base T 4 fields ctx result (by decide)
    (keepNonAtom s (grammarHeadBase s N) 4 fields ctx out (by decide) (by decide) (by decide) heads)

set_option maxHeartbeats 480000 in
theorem exact_OpenEarlierNumberedWindow : OpenEarlierNumberedWindow := by
  intro s base T B α Γ ctx head ty k l r result held member grammar
  let fields := [head,ty,k,l,r]
  let raw := numberedTerm head ty k l r
  let out := suc result
  let N := numberedTypeBase s base
  let H := headBaseAt true s N
  have key : D B Γ (unary (literal 1 5) (numeral 5) raw) := literalGraph 5 ![raw]
  have shape := packedNode (literal 1 5) (numeral 5) fields key
  have matched : D B Γ (programGraph (onRaw (header 5 5)) (suc z) ![ctx,raw]) :=
    liftRawReport (header 5 5) ctx raw (suc z) shape.1
  have allowed : D B Γ (unary (numberedGrammarType s) (suc z) raw) :=
    makeUnary (grammarTypeAt s) (field 1) (suc z) raw ty grammar shape.2.2.1
  have checked : D B Γ (programGraph (numberedTypeGuard s base) out ![ctx,raw]) :=
    putGuard base (numberedGrammarType s) ctx raw out allowed held
  have numbered : D B Γ (programGraph N out ![ctx,raw]) :=
    successorBranchIntro (onRaw (header 5 5)) base (numberedTypeGuard s base)
      out z ![ctx,raw] matched checked
  have named : D B Γ (unary (storedHeadInGrammar s) (suc z) raw) :=
    makeUnary (grammarHeadAt s) (field 0) (suc z) raw head member shape.2.1
  have accepted : D B Γ (programGraph (headPositive s N) out ![ctx,raw]) :=
    putGuard N (storedHeadInGrammar s) ctx raw out named numbered
  have rightHead : D B Γ (programGraph H out ![ctx,raw]) :=
    successorBranchIntro (onRaw (header 5 5)) N (headPositive s N) out z ![ctx,raw] matched accepted
  have heads : D B Γ (programGraph (grammarHeadBase s N) out ![ctx,raw]) :=
    skipHeader 4 5 2 fields (by decide) ctx out H (headPositive s H) rightHead
  exact installNonAtom s base T 5 fields ctx result (by decide)
    (keepNonAtom s (grammarHeadBase s N) 5 fields ctx out (by decide) (by decide) (by decide) heads)

#print axioms exact_OpenEarlierLambdaWindow
#print axioms exact_OpenEarlierOrdinaryWindow
#print axioms exact_OpenEarlierNumberedWindow

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierNonAtomProofV1
