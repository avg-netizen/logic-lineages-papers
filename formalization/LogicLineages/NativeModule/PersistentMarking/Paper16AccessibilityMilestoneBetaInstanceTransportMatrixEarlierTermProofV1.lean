module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEarlierTermTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEarlierTermProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue programRename successorValue valueUnique outputTransport)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc)
open ID1Completion.InternalOriginalOrderSyntaxProof (orderRename)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename inputsRename)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename quadInputsRename)
open NumberedWindowInternalAuxExchangeMemoStepTargets (unaryAfter)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph)
open NumberedWindowInternalLiteralTypedContextMemoProof (contextualTable selectedContextMemo)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1 (exact_MatrixEarlierLookup)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEarlierTermTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem reportFrom (bound : Program 3) (arg depth raw row projected : OTerm α)
    (selected : D B Γ (programGraph (selectedContextMemo (singletonMatrixStage bound)) row ![arg,depth,raw]))
    (head : D B Γ (unary cellHead projected row)) :
    D B Γ (programGraph (singletonMatrixValue bound) (suc projected) ![arg,depth,raw]) := by
  let s := selectedContextMemo (singletonMatrixStage bound)
  let p : Program 3 := .composition cellHead (fun _ : Fin 1 => s)
  let xs : Fin 3 → OTerm α := ![arg,depth,raw]
  have projectedAt : D B Γ (programGraph p projected xs) := by
    apply compositionValue cellHead (fun _ : Fin 1 => s) projected xs ![row] head
    intro i
    obtain rfl := Fin.eq_zero i
    exact selected
  apply compositionValue .succ (fun _ : Fin 1 => p) (suc projected) xs ![projected]
    (successorValue ![projected])
  intro i
  obtain rfl := Fin.eq_zero i
  exact projectedAt

private theorem headAt (bound : Program 3) (arg depth raw row out : OTerm α)
    (selected : D B Γ (programGraph (selectedContextMemo (singletonMatrixStage bound)) row ![arg,depth,raw]))
    (seen : D B Γ (programGraph (singletonMatrixValue bound) (suc out) ![arg,depth,raw])) :
    D B Γ (unary cellHead out row) := by
  apply programCases cellHead ![row] _
  intro β j Δ value keep first
  simp only [inputsRename] at first
  simp only [unaryRename]
  have present := renameInto selected j Δ keep
  simp only [programRename,tripleInputsRename] at present
  have wanted := renameInto seen j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel] at wanted
  let a := arg.relabel j
  let d := depth.relabel j
  let r := raw.relabel j
  let v := out.relabel j
  let w := row.relabel j
  have actual := reportFrom bound a d r w value present first
  have same := (valueUnique (singletonMatrixValue bound) (suc value) (suc v)
    ![a,d,r] actual wanted).map cancelSuc
  exact outputTransport cellHead value v ![w] same first

theorem exact_MatrixEarlierTermValue : MatrixEarlierTermValue := by
  intro bound dp rp B α Γ prior old input depth raw out R tape table lower depthAt rawAt observed
  dsimp only [tape] at depthAt rawAt ⊢
  let step := selectedContextMemo R
  apply programCases step ![input,depth,raw] _
  intro β j Δ row keep selected
  simp only [tripleInputsRename] at selected
  simp only [programRename,quadInputsRename,zRelabel]
  let p := prior.relabel j
  let h := old.relabel j
  let a := input.relabel j
  let d := depth.relabel j
  let r := raw.relabel j
  let u := out.relabel j
  let xs : Fin 4 → OTerm β := ![p,h,a,z]
  have seen := renameInto observed j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel] at seen
  have remembered := renameInto table j Δ keep
  simp only [contextualTable,programRename,tripleInputsRename,zRelabel] at remembered
  have dRead := renameInto depthAt j Δ keep
  simp only [programRename,quadInputsRename,zRelabel] at dRead
  have rRead := renameInto rawAt j Δ keep
  simp only [programRename,quadInputsRename,zRelabel] at rRead
  have earlier := renameInto lower j Δ keep
  simp only [orderRename,typedPairRename,sucRelabel] at earlier
  have first := headAt bound a d r row u selected seen
  have previous := (exact_MatrixEarlierLookup R dp rp B β Δ p h a d r row
    remembered earlier dRead rRead).mpr selected
  exact unaryGraph cellHead (matrixChildRow dp rp) u row xs first previous

#print axioms exact_MatrixEarlierTermValue

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEarlierTermProofV1
