module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramApplicationBindingTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralApplicationRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictForkRetapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictImageRetapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationFrontendOpenFormulaProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreCallProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenTapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralInheritedApplicationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramApplicationBindingProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (programRename compositionValue projectionValue outputTransport)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseApplicationFrontend (applicationGuard)
open NumberedWindowInternalSparseApplicationOutputCore (seed selectedLeast selectedClass outputAddress)
open NumberedWindowInternalSparseApplicationOutputCoreCallProof (selectGraph)
open NumberedWindowInternalSparseApplicationOutputCoreEmitterProof (objectTape seedGraph)
open NumberedWindowInternalAtomicApplicationShape (addressEmitter)
open NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof (addressGraph)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext rawDomain rawCodomain rawLeast)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralApplicationRowsProof (exact_OpenLiteralApplicationRows)
open NumberedWindowInternalLiteralInheritedApplicationProof (exact_OriginalApplicationAcceptedGraph)
open NumberedWindowInternalSparseAddressPositiveOpenTapeProof (slotIntro)
open NumberedWindowGuardedGraphTargets (atSlot)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp windowHop)
open Paper16AccessibilityMilestoneLambdaInvariantTargetsV2 (betaTarget)
open Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalTagArithmeticSupportProof (refl trans)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseApplicationFrontendTargets (parsedApplicationInputs)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparseApplicationFrontendOpenFormulaProof (inputsRename)
open NumberedWindowInternalLiteralStrictForkRetapeProof (exact_OpenStrictRetapeContext exact_OpenStrictArrowRetape)
open NumberedWindowInternalLiteralStrictImageRetapeProof (exact_OpenStrictRetapeTypeAndRaw)
open Paper16AccessibilityMilestoneBetaTargetProgramApplicationBindingTargetsV1

attribute [local irreducible] programGraph

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}


variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_ApplicationAddressFromAcceptance : ApplicationAddressFromAcceptance := by
  intro i L B α Γ x u t w held
  apply exact_OpenLiteralApplicationRows i L x u t
    (programGraph (applicationAddress L) t ![x,u,w]) held
  intro β j Δ ctx result dom cod fn arg k _ _ _ parsed least emitted
  simp only [programRename,tripleInputsRename]
  let xs : Fin 3 → OTerm β := ![x.relabel j,u.relabel j,w.relabel j]
  let v := objectTape ctx dom cod fn arg (w.relabel j)
  obtain ⟨input⟩ := parsed
  let fields := Derivation.conjunctionRight (Derivation.conjunctionRight
    (Derivation.conjunctionRight input))
  let f := Derivation.conjunctionLeft fields
  let uRow := Derivation.conjunctionLeft (Derivation.conjunctionRight fields)
  let fnType := Derivation.conjunctionLeft (Derivation.conjunctionRight
    (Derivation.conjunctionRight fields))
  have ctxAt : Nonempty (Derivation B Δ (programGraph (atSlot rawContext 0) ctx xs)) :=
    slotIntro rawContext 0 ctx xs ⟨Derivation.conjunctionLeft f⟩
  have domAt : Nonempty (Derivation B Δ (programGraph (atSlot rawDomain 0) dom xs)) :=
    slotIntro rawDomain 0 dom xs ⟨Derivation.conjunctionLeft fnType⟩
  have codAt : Nonempty (Derivation B Δ (programGraph (atSlot rawCodomain 0) cod xs)) :=
    slotIntro rawCodomain 0 cod xs ⟨Derivation.conjunctionRight fnType⟩
  have fnAt : Nonempty (Derivation B Δ (programGraph (atSlot rawLeast 0) fn xs)) :=
    slotIntro rawLeast 0 fn xs ⟨Derivation.conjunctionRight (Derivation.conjunctionRight f)⟩
  have argAt : Nonempty (Derivation B Δ (programGraph (atSlot rawLeast 1) arg xs)) :=
    slotIntro rawLeast 1 arg xs ⟨Derivation.conjunctionRight (Derivation.conjunctionRight uRow)⟩
  have selected := selectGraph L (suc k) ctx dom cod fn arg (w.relabel j) least
  have cls : Nonempty (Derivation B Δ (programGraph (selectedClass L) k v)) := by
    apply compositionValue predecessor (fun _ : Fin 1 => selectedLeast L) k v ![suc k]
      (predecessorSuccessor k)
    intro a
    obtain rfl := Fin.eq_zero a
    exact selected
  let address := addressTerm ctx cod k
  have output : Nonempty (Derivation B Δ (programGraph (outputAddress L) address v)) := by
    apply compositionValue addressEmitter ![.projection 0,.projection 2,selectedClass L]
      address v ![ctx,cod,k] (addressGraph ctx cod k)
    intro a
    exact Fin.cases (projectionValue 0 v)
      (Fin.cases (projectionValue 2 v) (Fin.cases cls (fun e => Fin.elim0 e))) a
  have proposed : Nonempty (Derivation B Δ
      (programGraph (applicationAddress L) address xs)) := by
    apply compositionValue (outputAddress L) applicationTape address xs v output
    intro a
    exact Fin.cases ctxAt (Fin.cases domAt (Fin.cases codAt (Fin.cases fnAt
      (Fin.cases argAt (Fin.cases (projectionValue 2 xs) (fun e => Fin.elim0 e)))))) a
  obtain ⟨e⟩ := emitted
  exact outputTransport (applicationAddress L) address (t.relabel j) xs ⟨symm e⟩ proposed

private theorem seedAtParsed (x u w ctx result dom cod fn arg : OTerm α)
    (parsed : D B Γ (parsedApplicationInputs x u ctx result dom cod fn arg)) :
    D B Γ (programGraph applicationSeed (auxiliaryTerm dom cod fn arg) ![x,u,w]) := by
  let xs : Fin 3 → OTerm α := ![x,u,w]
  obtain ⟨input⟩ := parsed
  let fields := Derivation.conjunctionRight (Derivation.conjunctionRight
    (Derivation.conjunctionRight input))
  let f := Derivation.conjunctionLeft fields
  let uRow := Derivation.conjunctionLeft (Derivation.conjunctionRight fields)
  let fnType := Derivation.conjunctionLeft (Derivation.conjunctionRight
    (Derivation.conjunctionRight fields))
  have ctxAt : D B Γ (programGraph (atSlot rawContext 0) ctx xs) :=
    slotIntro rawContext 0 ctx xs ⟨Derivation.conjunctionLeft f⟩
  have domAt : D B Γ (programGraph (atSlot rawDomain 0) dom xs) :=
    slotIntro rawDomain 0 dom xs ⟨Derivation.conjunctionLeft fnType⟩
  have codAt : D B Γ (programGraph (atSlot rawCodomain 0) cod xs) :=
    slotIntro rawCodomain 0 cod xs ⟨Derivation.conjunctionRight fnType⟩
  have fnAt : D B Γ (programGraph (atSlot rawLeast 0) fn xs) :=
    slotIntro rawLeast 0 fn xs ⟨Derivation.conjunctionRight (Derivation.conjunctionRight f)⟩
  have argAt : D B Γ (programGraph (atSlot rawLeast 1) arg xs) :=
    slotIntro rawLeast 1 arg xs ⟨Derivation.conjunctionRight (Derivation.conjunctionRight uRow)⟩
  apply compositionValue seed applicationTape (auxiliaryTerm dom cod fn arg) xs
    (objectTape ctx dom cod fn arg w) (seedGraph ctx dom cod fn arg w)
  intro i
  exact Fin.cases ctxAt (Fin.cases domAt (Fin.cases codAt (Fin.cases fnAt
    (Fin.cases argAt (Fin.cases (projectionValue 2 xs) (fun k => Fin.elim0 k)))))) i

theorem exact_ParsedBetaOperandReports : ParsedBetaOperandReports := by
  intro B α Γ x u ctx result dom cod fn arg held
  obtain ⟨parsed⟩ := held
  let okX := Derivation.conjunctionLeft parsed
  let withU := Derivation.conjunctionRight parsed
  let okU := Derivation.conjunctionLeft withU
  let fields := Derivation.conjunctionRight (Derivation.conjunctionRight withU)
  let source := Derivation.conjunctionLeft fields
  let more := Derivation.conjunctionRight fields
  let argument := Derivation.conjunctionLeft more
  let ending := Derivation.conjunctionRight more
  let arrow := Derivation.conjunctionLeft ending
  let equations := Derivation.conjunctionRight ending
  exact ⟨⟨Derivation.conjunctionIntroduction okX source⟩,
    ⟨Derivation.conjunctionIntroduction okU argument⟩,
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight equations)⟩,
    ⟨Derivation.conjunctionRight arrow⟩⟩

private theorem addressCongruence (c c' t t' selected : OTerm α)
    (contexts : D B Γ (eqn c c')) (types : D B Γ (eqn t t')) :
    D B Γ (eqn (addressTerm c t selected) (addressTerm c' t' selected)) := by
  let tail := rawCons selected z
  let tag : OTerm α := numeral 3
  have ts := exact_OpenStrictArrowRetape t tail t' tail types ⟨refl tail⟩
  have cs := exact_OpenStrictArrowRetape c (rawCons t tail) c' (rawCons t' tail) contexts ts
  exact exact_OpenStrictArrowRetape tag (rawCons c (rawCons t tail))
    tag (rawCons c' (rawCons t' tail)) ⟨refl tag⟩ cs

theorem exact_AcceptedApplicationAtParsed : AcceptedApplicationAtParsed := by
  intro i L B α Γ x u t ctx result dom cod fn arg goal parsed app finish
  apply exact_OpenLiteralApplicationRows i L x u t goal app
  intro β j Δ actualCtx actualResult actualDom actualCod actualFn actualArg chosen keep _ _ actual parent emitted
  let f := x.relabel j
  let a := u.relabel j
  let out := t.relabel j
  let c := ctx.relabel j
  let d := dom.relabel j
  let k := cod.relabel j
  let p := auxiliaryTerm actualDom actualCod actualFn actualArg
  let q := auxiliaryTerm d k (fn.relabel j) (arg.relabel j)
  have supplied := renameInto parsed j Δ keep
  rw [inputsRename] at supplied
  have known := exact_ParsedBetaOperandReports B β Δ f a actualCtx actualResult actualDom actualCod
    actualFn actualArg actual
  have given := exact_ParsedBetaOperandReports B β Δ f a c (result.relabel j) d k
    (fn.relabel j) (arg.relabel j) supplied
  obtain ⟨knownX⟩ := known.functionAddress
  obtain ⟨givenX⟩ := given.functionAddress
  have contextEq := valueUnique rawContext actualCtx c ![f]
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight knownX)⟩
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight givenX)⟩
  have typeEq := valueUnique rawCodomain actualCod k ![f] known.codomain given.codomain
  have seedEq := valueUnique applicationSeed p q ![f,a,out]
    (seedAtParsed f a out actualCtx actualResult actualDom actualCod actualFn actualArg actual)
    (seedAtParsed f a out c (result.relabel j) d k (fn.relabel j) (arg.relabel j) supplied)
  have context := exact_OpenStrictRetapeContext L actualCtx c actualCod p (suc chosen) contextEq parent
  have least := exact_OpenStrictRetapeTypeAndRaw L c actualCod k p q (suc chosen) typeEq seedEq context
  obtain ⟨original⟩ := emitted
  obtain ⟨equal⟩ := addressCongruence actualCtx c actualCod k chosen contextEq typeEq
  exact finish β j Δ chosen keep least ⟨trans original equal⟩

#print axioms exact_ParsedBetaOperandReports
#print axioms exact_ApplicationAddressFromAcceptance
#print axioms exact_AcceptedApplicationAtParsed

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramApplicationBindingProofV1

