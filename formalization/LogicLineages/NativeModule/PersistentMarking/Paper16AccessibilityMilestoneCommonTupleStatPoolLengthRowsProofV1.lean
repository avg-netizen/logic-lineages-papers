module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendTransitionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalArithmeticProgramsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Frozen targetd8a8fdc34eba9f059f74aab8a3e9b7bf03734e8a30db47fdb608b897034a1f42.
The unit measure's left projection is exactly original list length. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthRowsProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (programCompositionCases)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue successorValue valueUnique outputTransport headTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalApplicationCertificateConstructors (graph2 pairOf leftOf rightOf)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (unaryValue binaryValue pairLeft)
open ID1Completion.InternalApplicationValidityStackAppendTransitionProof (pairZero pairOneZero)
open ID1Completion.InternalRawListRecursionProof (nilValue consValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans congSuc)
open ID1Completion.InternalAdditionLawsProof (add leftZero leftSuccessor)
open ID1Completion.InternalArithmeticPrograms (addition)
open ID1Completion.InternalArithmeticProgramsSupportProof (additionValue)
open ID1Completion.InternalPairing (pairing)
open ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransport (addOf)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalChosenAuxMeasureCombine (maximum)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open SourceComputabilityFormulaSupportProof (numeral)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3 (denseMeasureMerge)
open Paper16AccessibilityMilestoneCommonTupleStatPoolLengthTargetsV1
attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem stepLength (head count : OTerm α) :
    D B Γ (programGraph (.composition .succ (fun _ : Fin 1 => .projection (1 : Fin 2)))
      (suc count) ![head,count]) := by
  apply compositionValue .succ (fun _ : Fin 1 => .projection (1 : Fin 2)) (suc count)
    ![head,count] ![count] (successorValue ![count])
  intro i
  obtain rfl := Fin.eq_zero i
  exact projectionValue 1 ![head,count]

theorem exact_OpenPoolLengthNil : OpenPoolLengthNil := by
  intro B α Γ
  exact nilValue (constantZero 0) (.composition .succ (fun _ : Fin 1 => .projection (1 : Fin 2)))
    z Fin.elim0 (constantZeroValue Fin.elim0)
theorem exact_OpenPoolLengthCons : OpenPoolLengthCons := by
  intro B α Γ code head tail count cell prior
  exact consValue (constantZero 0) (.composition .succ (fun _ : Fin 1 => .projection (1 : Fin 2)))
    code head tail count (suc count) Fin.elim0 cell prior (stepLength head count)

theorem unitHeadLeft (head value : OTerm α) (held : D B Γ (unary unitWeight value head)) :
    D B Γ (unary ID1Completion.InternalUnpair.left (suc z) value) := by
  have fixed : D B Γ (unary unitWeight (suc (suc z)) head) := by
    change D B Γ (programGraph unitWeight (SourceComputabilityFormulaSupportProof.numeral 2) ![head])
    exact literalGraph 2 ![head]
  have same := valueUnique unitWeight value (suc (suc z)) ![head] held fixed
  have left : D B Γ (unary ID1Completion.InternalUnpair.left (suc z) (suc (suc z))) :=
    pairLeft (suc (suc z)) (suc z) z pairOneZero
  exact headTransport ID1Completion.InternalUnpair.left (suc z) (suc (suc z)) value Fin.elim0
    (same.map symm) left

theorem unitMergeLeft (a b result count : OTerm α)
    (first : D B Γ (unary ID1Completion.InternalUnpair.left (suc z) a))
    (last : D B Γ (unary ID1Completion.InternalUnpair.left count b))
    (merge : D B Γ (programGraph denseMeasureMerge result ![a,b])) :
    D B Γ (unary ID1Completion.InternalUnpair.left (suc count) result) := by
  let sum : Program 2 := addOf (leftOf (.projection 0)) (leftOf (.projection 1))
  let greatest : Program 2 := .composition maximum ![rightOf (.projection 0),rightOf (.projection 1)]
  apply programCompositionCases pairing (![sum,greatest] : Fin 2 → Program 2) result ![a,b] _ merge
  intro β j ys Δ keep paired reports
  rw [unaryRename,sucRelabel]
  let tape : Fin 2 → OTerm β := ![a.relabel j,b.relabel j]
  have l := renameInto first j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at l
  have r := renameInto last j Δ keep
  rw [unaryRename] at r
  have fromLeft := unaryValue ID1Completion.InternalUnpair.left (.projection 0) (suc z) (a.relabel j)
    tape l (projectionValue 0 tape)
  have fromRight := unaryValue ID1Completion.InternalUnpair.left (.projection 1) (count.relabel j) (b.relabel j)
    tape r (projectionValue 1 tape)
  have added : D B Δ (programGraph sum (add (suc z) (count.relabel j)) tape) :=
    binaryValue addition (leftOf (.projection 0)) (leftOf (.projection 1))
      (add (suc z) (count.relabel j)) (suc z) (count.relabel j) tape
      (additionValue (suc z) (count.relabel j)) fromLeft fromRight
  have eq : Derivation B Δ (eqn (add (suc z) (count.relabel j)) (suc (count.relabel j))) :=
    trans (leftSuccessor z (count.relabel j)) (congSuc (leftZero (count.relabel j)))
  have expected := outputTransport sum (add (suc z) (count.relabel j)) (suc (count.relabel j)) tape ⟨eq⟩ added
  have componentZero : (![sum,greatest] : Fin 2 → Program 2) 0 = sum := rfl
  have observed : D B Δ (programGraph sum (ys 0) tape) := by
    have selected := reports 0
    rw [componentZero,binaryInputsRename] at selected
    exact selected
  have same := valueUnique sum (ys 0) (suc (count.relabel j)) tape observed expected
  have vector : ys = Fin.cons (ys 0) (Fin.cons (ys 1) Fin.elim0) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun noIndex => Fin.elim0 noIndex)) i
  have pair : D B Δ (graph2 pairing (result.relabel j) (ys 0) (ys 1)) := by
    change D B Δ (programGraph pairing (result.relabel j) ![ys 0,ys 1])
    have view := congrArg (fun ts => D B Δ (programGraph pairing (result.relabel j) ts)) vector
    exact view.mp paired
  exact outputTransport ID1Completion.InternalUnpair.left (ys 0) (suc (count.relabel j))
    ![result.relabel j] same (pairLeft (result.relabel j) (ys 0) (ys 1) pair)
#print axioms exact_OpenPoolLengthNil
#print axioms exact_OpenPoolLengthCons
#print axioms unitHeadLeft
#print axioms unitMergeLeft
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthRowsProofV1
