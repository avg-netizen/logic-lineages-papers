module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAtomTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanProof

/-! Frozen target SHA-256 b14844156f2f93824fdd0ac269269785311b795cffe0a150b71458a325f23bae. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAtomProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCases)
open ID1Completion.InternalControlGraphSupportProof (outputTransport programRename)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanProof (lessOfAcceptance)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelope (applyUnary field)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
  (inputsRename unaryRename makeUnary moveReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2 (atEndpointValue)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (atEndpoint Accepted)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markInput labelOutput)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem binaryRead (P left right : Program 2) (xs : Fin 2 → OTerm α) (a b : OTerm α)
    (whole : D B Γ (programGraph (.composition P ![left,right]) (suc z) xs))
    (l : D B Γ (programGraph left a xs)) (r : D B Γ (programGraph right b xs)) :
    D B Γ (Accepted P a b) := by
  apply compositionRecover P ![left,right] (suc z) xs ![a,b] whole
  exact fun i => Fin.cases l (Fin.cases r (fun j => Fin.elim0 j)) i

private theorem fixedField (xs : Fin 2 → OTerm α) (n m : Nat) (a b : OTerm α)
    (whole : D B Γ (programGraph (statEndpointEqual n m) (suc z) xs))
    (l : D B Γ (unary (field n) a (xs 0))) (r : D B Γ (unary (field m) b (xs 1))) :
    D B Γ (eqn a b) := by
  exact equalityOfAcceptance a b
    (binaryRead equalityTest (atEndpoint (field n) 0) (atEndpoint (field m) 1) xs a b
      whole (atEndpointValue _ 0 xs a l) (atEndpointValue _ 1 xs b r))

private theorem storedRead (Decl : Program 1) (q r f ty : OTerm α)
    (l : D B Γ (unary (field 0) f q)) (rr : D B Γ (unary (field 1) ty r))
    (accept : D B Γ (Accepted
      (.composition equalityTest ![atEndpoint (applyUnary Decl (field 0)) 0,atEndpoint (field 1) 1]) q r)) :
    D B Γ (unary Decl ty f) := by
  apply programCases Decl ![f] _
  intro β j Δ result keep actual
  rw [inputsRename] at actual
  rw [unaryRename]
  let xs : Fin 2 → OTerm β := ![q.relabel j,r.relabel j]
  have fKey := moveReport j Δ keep (field 0) f q l
  have tKey := moveReport j Δ keep (field 1) ty r rr
  have read := makeUnary Decl (field 0) result (q.relabel j) (f.relabel j) actual fKey
  have mask := renameInto accept j Δ keep
  simp only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel] at mask
  have equal := equalityOfAcceptance result (ty.relabel j)
    (binaryRead equalityTest (atEndpoint (applyUnary Decl (field 0)) 0) (atEndpoint (field 1) 1)
      xs result (ty.relabel j) mask
      (atEndpointValue _ 0 xs result read) (atEndpointValue _ 1 xs (ty.relabel j) tKey))
  exact outputTransport Decl result (ty.relabel j) ![f.relabel j] equal actual

theorem exact_StatAtomicOrdinaryFields : StatAtomicOrdinaryFields := by
  intro Decl B α Γ f bs g ty stamp target extra accepted
  let q := markInput f bs
  let r := labelOutput g ty stamp target extra
  let xs : Fin 2 → OTerm α := ![q,r]
  let reads := atEndpoint (applyUnary Decl (field 0)) 0
  let targetTy := atEndpoint (field 1) 1
  let ending := Program.composition equalityTest (![atEndpoint (field 4) 1,constantZero 2] : Fin 2 → Program 2)
  have fFields := (packedNode (body := B) (Γ := Γ) (literal 1 4) (numeral 4)
    [f,bs] (literalGraph 4 ![q])).2
  have rFields := (packedNode (body := B) (Γ := Γ) (literal 1 5) (numeral 5)
    [g,ty,stamp,target,extra] (literalGraph 5 ![r])).2
  have all := conjunctionRecover (atEndpoint (header 4 2) 0) _ xs accepted
  have pos := conjunctionRecover (atEndpoint (header 5 5) 1) _ xs (andR all)
  have head := conjunctionRecover (statEndpointEqual 0 0) _ xs (andR pos)
  have t := conjunctionRecover (.composition equalityTest ![reads,targetTy]) _ xs (andR head)
  have bag := conjunctionRecover (statEndpointEqual 1 3) ending xs (andR t)
  have empty := equalityOfAcceptance extra z
    (binaryRead equalityTest (atEndpoint (field 4) 1) (constantZero 2) xs extra z
      (andR bag) (atEndpointValue _ 1 xs extra rFields.2.2.2.2.1) (constantZeroValue xs))
  exact ⟨fixedField xs 0 0 f g (andL head) fFields.1 rFields.1,
    storedRead Decl q r f ty fFields.1 rFields.2.1 (andL t),
    fixedField xs 1 3 bs target (andL bag) fFields.2.1 rFields.2.2.2.1,empty⟩

theorem exact_StatAtomicNumberedFields : StatAtomicNumberedFields := by
  intro B α Γ f ty high bs es g written low target extra accepted
  let q := labelOutput f ty high bs es
  let r := labelOutput g written low target extra
  let xs : Fin 2 → OTerm α := ![q,r]
  let lowSelect := atEndpoint (field 2) 1
  let highSelect := atEndpoint (field 2) 0
  have a := (packedNode (body := B) (Γ := Γ) (literal 1 5) (numeral 5)
    [f,ty,high,bs,es] (literalGraph 5 ![q])).2
  have b := (packedNode (body := B) (Γ := Γ) (literal 1 5) (numeral 5)
    [g,written,low,target,extra] (literalGraph 5 ![r])).2
  have all := conjunctionRecover (atEndpoint (header 5 5) 0) _ xs accepted
  have pos := conjunctionRecover (atEndpoint (header 5 5) 1) _ xs (andR all)
  have head := conjunctionRecover (statEndpointEqual 0 0) _ xs (andR pos)
  have t := conjunctionRecover (statEndpointEqual 1 1) _ xs (andR head)
  have label := conjunctionRecover (.composition ltTest ![lowSelect,highSelect]) _ xs (andR t)
  have bags := conjunctionRecover (statEndpointEqual 3 3) (statEndpointEqual 4 4) xs (andR label)
  have less := lessOfAcceptance low high
    (binaryRead ltTest lowSelect highSelect xs low high (andL label)
      (atEndpointValue _ 1 xs low b.2.2.1) (atEndpointValue _ 0 xs high a.2.2.1))
  exact ⟨fixedField xs 0 0 f g (andL head) a.1 b.1,
    fixedField xs 1 1 ty written (andL t) a.2.1 b.2.1,less,
    fixedField xs 3 3 bs target (andL bags) a.2.2.2.1 b.2.2.2.1,
    fixedField xs 4 4 es extra (andR bags) a.2.2.2.2.1 b.2.2.2.2.1⟩

#print axioms exact_StatAtomicOrdinaryFields
#print axioms exact_StatAtomicNumberedFields

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAtomProofV1
