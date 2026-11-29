module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLambdaFormationTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLexicalShapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLexicalBaseCutProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxWindowOpenQueryProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLambdaFormationOpenProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue successorValue)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open LogicLineages.ComputabilityKnowledge GorbowPRProgram GorbowVerifierNormalization
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelope (field applyUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc rawCons unary)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalCoverTypeLeafIntrinsicTargets (onRaw leafTypeTest)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverAuxApplicationsTargets (binary)
open NumberedWindowInternalChosenAuxMeasureCombine (callOne)
open NumberedWindowInternalCoverLambdaLexicalShapeProof (actualLambdaLexicalShape)
open NumberedWindowInternalCoverLambdaLexicalBaseCutProof (liftRawReport)
open NumberedWindowInternalAuxWindowOpenQueryProof (exact_OpenIntrinsicQuery)
open NumberedWindowInternalCoverLambdaLexicalWindowTargets
open Paper16AccessibilityMilestoneBetaTargetProgramLambdaFormationTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem oneValue {n : Nat} (P : Program 1) (Q : Program n)
    (out val : OTerm α) (xs : Fin n → OTerm α)
    (p : D B Γ (unary P out val)) (q : D B Γ (programGraph Q val xs)) :
    D B Γ (programGraph (callOne P Q) out xs) := by
  apply compositionValue P (fun _ : Fin 1 => Q) out xs ![val] p
  intro i
  obtain rfl := Fin.eq_zero i
  exact q

private theorem twoValue (P l r : Program 2) (out x y : OTerm α)
    (xs : Fin 2 → OTerm α)
    (p : D B Γ (programGraph P out ![x,y]))
    (left : D B Γ (programGraph l x xs)) (right : D B Γ (programGraph r y xs)) :
    D B Γ (programGraph (binary P l r) out xs) := by
  apply compositionValue P (Fin.cons l (Fin.cons r Fin.elim0)) out xs ![x,y] p
  intro i
  exact Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)) i

private theorem memberValue (code : Nat) (term : OTerm α)
    (mem : D B Γ (memberGraph (numeral code) term)) :
    D B Γ (unary (.composition scratchMember ![literal 1 code,.projection 0]) (suc z) term) := by
  apply compositionValue scratchMember ![literal 1 code,.projection 0] (suc z) ![term] ![numeral code,term] mem
  intro i
  exact Fin.cases (literalGraph code ![term])
    (Fin.cases (projectionValue 0 ![term]) (fun j => Fin.elim0 j)) i

set_option maxHeartbeats 400000 in
theorem exact_OpenLambdaFormationAtBase : OpenLambdaFormationAtBase := by
  intro s base T B α Γ ctx dom cod child inGrammar domType arrowMember childWindow
  let raw := lambdaTerm dom child
  let xs : Fin 2 → OTerm α := ![ctx,raw]
  let pushed := rawCons dom ctx
  let arr := rawCons dom cod
  let F := precedingIntrinsic s base T
  have shape := actualLambdaLexicalShape (body := B) (Γ := Γ) dom child
  have domRead := liftRawReport (field 0) ctx raw dom shape.domainRead
  have childRead := liftRawReport (field 1) ctx raw child shape.childRead
  have ctxRead : D B Γ (programGraph (.projection 0) ctx xs) := projectionValue 0 xs
  have push : D B Γ (programGraph lambdaLexicalPush pushed xs) :=
    twoValue fieldCons (onRaw (field 0)) (.projection 0) pushed dom ctx xs
      (consGraph dom ctx) domRead ctxRead
  have old : D B Γ (programGraph F (suc cod) ![pushed,child]) :=
    (exact_OpenIntrinsicQuery F B α Γ pushed cod child).mp childWindow
  have bodyRead : D B Γ (programGraph (lambdaOldBody s base T) (suc cod) xs) :=
    twoValue F lambdaLexicalPush (onRaw (field 1)) (suc cod) pushed child xs old push childRead
  have domGrammar := memberValue (Encodable.encode s.types) dom inGrammar
  have grammarRead : D B Γ (unary (leafTypeTest s) (suc z) raw) :=
    oneValue _ (field 0) (suc z) dom ![raw] domGrammar shape.domainRead
  have typeRead : D B Γ (unary (applyUnary T (field 0)) (suc z) raw) :=
    oneValue T (field 0) (suc z) dom ![raw] domType shape.domainRead
  have grammarOnRaw := liftRawReport (leafTypeTest s) ctx raw (suc z) grammarRead
  have typeOnRaw := liftRawReport (applyUnary T (field 0)) ctx raw (suc z) typeRead
  have domains : D B Γ (programGraph (lambdaFormationDomain s T) (suc z) xs) :=
    conjunctionAccept (onRaw (leafTypeTest s)) (onRaw (applyUnary T (field 0))) xs grammarOnRaw typeOnRaw
  have lowered := oneValue predecessor (lambdaOldBody s base T) cod (suc cod) xs
    (predecessorSuccessor cod) bodyRead
  have arrowCode : D B Γ (programGraph (lambdaArrowCode s base T) arr xs) :=
    twoValue fieldCons (onRaw (field 0)) (callOne predecessor (lambdaOldBody s base T))
      arr dom cod xs (consGraph dom cod) domRead lowered
  have arrowTest : D B Γ (programGraph (lambdaFormationArrow s base T) (suc z) xs) :=
    oneValue (windowTypeMember s) (lambdaArrowCode s base T) (suc z) arr xs
      (memberValue (Encodable.encode s.window.1) arr arrowMember) arrowCode
  have arrowReturn : D B Γ (programGraph (lambdaLexicalResult s base T) (suc arr) xs) :=
    oneValue .succ (lambdaArrowCode s base T) (suc arr) arr xs (successorValue ![arr]) arrowCode
  have result : D B Γ (programGraph (lambdaFormationResult s base T) (suc arr) xs) :=
    successorBranchIntro (normalize (lambdaFormationArrow s base T)) (constantZero 2) _ (suc arr) z xs
      (normalizeAccept (lambdaFormationArrow s base T) xs arrowTest) arrowReturn
  have withBody : D B Γ (programGraph (lambdaFormationBody s base T) (suc arr) xs) :=
    successorBranchIntro (lambdaOldBody s base T) (constantZero 2) _ (suc arr) cod xs bodyRead result
  have checkedDomain := successorBranchIntro (normalize (lambdaFormationDomain s T)) (constantZero 2)
    (lambdaFormationBody s base T) (suc arr) z xs (normalizeAccept (lambdaFormationDomain s T) xs domains) withBody
  have headerFound := liftRawReport (header 2 2) ctx raw (suc z) shape.lambdaYes
  exact successorBranchIntro (onRaw (header 2 2)) base _ (suc arr) z xs headerFound checkedDomain

#print axioms exact_OpenLambdaFormationAtBase

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLambdaFormationOpenProofV1
