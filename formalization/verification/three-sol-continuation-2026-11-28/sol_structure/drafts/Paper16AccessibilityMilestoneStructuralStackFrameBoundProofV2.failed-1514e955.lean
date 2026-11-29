module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameBoundTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof

/-! Exact bound instance branches over the checked lexical frames.
Target SHA-256 `cbc66af6970f7bd8f5bbf5c47c0798b39ca1d3be90e916ae5042afaeb8c2689a`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameBoundProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue recursionZeroValue outputTransport valueUnique)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans cancelSuc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalCoverAuxApplicationsTargets (binary)
open NumberedWindowInternalCoverLexicalSlotTargets
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralAtomicAddressReportProof (rebuildAddress)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell cellEquation)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorSeed)
open Paper16AccessibilityMilestoneStructuralStackCursorProofV1 (exact_CursorSeedNewest exact_CursorSeedOlder)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm frameInstanceCore)
open Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1
  (exact_FrameInstancePositive exact_FrameInstanceReports)
open Paper16AccessibilityMilestoneStructuralStackFrameBoundTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem zeroSlotType (entryTy source boundTy : OTerm α)
    (held : G B Γ slotCheck (suc z) ![z,rawCons entryTy source,boundTy]) :
    Nonempty (Derivation B Γ (eqn entryTy boundTy)) := by
  let ctx := rawCons entryTy source
  let tape : Fin 3 → OTerm α := ![z,ctx,boundTy]
  have known : G B Γ dropContext ctx ![z,ctx] :=
    recursionZeroValue (.projection 0) dropStep ctx ![ctx] (projectionValue 0 ![ctx])
  have onTape : G B Γ dropped ctx tape := by
    apply compositionValue dropContext
      (fun i : Fin 2 => .projection ((![0,1] : Fin 2 → Fin 3) i)) ctx tape ![z,ctx] known
    intro i
    exact Fin.cases (projectionValue 0 tape) (Fin.cases (projectionValue 1 tape) (fun j => Fin.elim0 j)) i
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) entryTy source
  have read : G B Γ atType entryTy tape := by
    apply compositionValue cellHead (fun _ : Fin 1 => dropped) entryTy tape ![ctx]
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩
    intro i
    obtain rfl := Fin.eq_zero i
    exact onTape
  obtain ⟨seen⟩ := conjunctionRecover inhabited (binary equalityTest atType (.projection 2)) tape held
  apply equalityOfAcceptance entryTy boundTy
  apply compositionRecover equalityTest ![atType,.projection 2] (suc z) tape ![entryTy,boundTy]
    ⟨Derivation.conjunctionRight seen⟩
  intro i
  exact Fin.cases read (Fin.cases (projectionValue 2 tape) (fun j => Fin.elim0 j)) i

private theorem consCongr (x y u v : OTerm α)
    (head : Nonempty (Derivation B Γ (eqn x u))) (tail : Nonempty (Derivation B Γ (eqn y v))) :
    Nonempty (Derivation B Γ (eqn (rawCons x y) (rawCons u v))) := by
  let cell := rawCons x y
  obtain ⟨reading⟩ := canonicalCell (body := B) (Γ := Γ) x y
  exact cellEquation cell u v ⟨Derivation.conjunctionLeft reading⟩
    (outputTransport cellHead x u ![cell] head ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight reading)⟩)
    (outputTransport cellTail y v ![cell] tail ⟨Derivation.conjunctionRight (Derivation.conjunctionRight reading)⟩)

private theorem rawFromReport (q ctx ty raw : OTerm α)
    (held : Nonempty (Derivation B Γ (addressReport q ctx ty raw))) : G B Γ rawLeast raw ![q] := by
  obtain ⟨held⟩ := held
  exact ⟨Derivation.conjunctionRight (Derivation.conjunctionRight (Derivation.conjunctionRight held))⟩

theorem exact_FramedNewestBound : FramedNewestBound := by
  intro scalar least seed B α Γ entryTy boundTy u b w source destination bare uRaw wContext wType wRaw
    src stack core slot boundReport inserted result self accepted
  let pushed := rawCons (rawCons entryTy u) bare
  have sameType := zeroSlotType entryTy source boundTy slot
  obtain ⟨same⟩ := sameType
  have rawEq : Nonempty (Derivation B Γ (eqn (boundTerm entryTy z) (boundTerm boundTy z))) := by
    exact consCongr (numeral 1) (rawCons entryTy (rawCons z z))
      (numeral 1) (rawCons boundTy (rawCons z z)) ⟨refl _⟩
      (consCongr entryTy (rawCons z z) boundTy (rawCons z z) sameType ⟨refl _⟩)
  have insertedKey := rawFromReport u destination entryTy uRaw inserted
  have cursor := (exact_CursorSeedNewest seed B α Γ entryTy u bare uRaw uRaw insertedKey).mpr ⟨refl _⟩
  have actual : G B Γ (cursorSeed seed) uRaw ![pushed,boundTerm boundTy z] := by
    apply inputsTransport (cursorSeed seed) uRaw ![pushed,boundTerm entryTy z] ![pushed,boundTerm boundTy z] _ cursor
    intro i
    exact Fin.cases (show Nonempty (Derivation B Γ (eqn pushed pushed)) from ⟨refl _⟩)
      (Fin.cases rawEq (fun j => Fin.elim0 j)) i
  have body := (exact_FrameInstancePositive scalar core B α Γ src destination pushed b w).mp accepted
  obtain ⟨_,actualContext,dstType,picked⟩ :=
    (exact_FrameInstanceReports least (cursorSeed seed) B α Γ src destination pushed b w
      src wContext boundTy wType (boundTerm boundTy z) wRaw uRaw boundReport result actual).mp body.1
  have comparable : G B Γ least (suc wRaw) ![destination,entryTy,uRaw] := by
    apply inputsTransport least (suc wRaw) ![destination,boundTy,uRaw] ![destination,entryTy,uRaw] _ picked
    intro i
    exact Fin.cases (show Nonempty (Derivation B Γ (eqn destination destination)) from ⟨refl _⟩)
      (Fin.cases (show Nonempty (Derivation B Γ (eqn boundTy entryTy)) from ⟨symm same⟩)
        (Fin.cases (show Nonempty (Derivation B Γ (eqn uRaw uRaw)) from ⟨refl _⟩) (fun j => Fin.elim0 j))) i
  have sameRaw := (valueUnique least (suc wRaw) (suc uRaw) ![destination,entryTy,uRaw]
    comparable self).map cancelSuc
  obtain ⟨wAtType⟩ := dstType
  obtain ⟨wAt⟩ := rebuildAddress w wContext wType wRaw destination entryTy uRaw
    result (actualContext.map symm) ⟨symm (trans same wAtType)⟩ sameRaw
  obtain ⟨uAt⟩ := rebuildAddress u destination entryTy uRaw destination entryTy uRaw
    inserted ⟨refl _⟩ ⟨refl _⟩ ⟨refl _⟩
  exact ⟨sameType,⟨trans wAt (symm uAt)⟩⟩

theorem exact_FramedOlderBoundCore : FramedOlderBoundCore := by
  intro least seed B α Γ entryTy ty u b predecessor w source destination bare idx wContext wType wRaw selected
    old pushedBare src stack core bReport predReport wReport run
  have oldRun := (exact_CursorSeedOlder seed B α Γ entryTy u bare ty idx selected).mp run
  have withPush := exact_FrameInstanceReports least (cursorSeed seed) B α Γ src destination pushedBare b w
    src wContext ty wType (boundTerm ty (suc idx)) wRaw selected bReport wReport run
  have withOld := exact_FrameInstanceReports least (cursorSeed seed) B α Γ source destination bare predecessor w
    source wContext ty wType (boundTerm ty idx) wRaw selected predReport wReport oldRun
  exact ⟨fun h => withOld.mpr ⟨⟨refl _⟩, (withPush.mp h).2⟩,
    fun h => withPush.mpr ⟨⟨refl _⟩, (withOld.mp h).2⟩⟩

#print axioms exact_FramedNewestBound
#print axioms exact_FramedOlderBoundCore

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameBoundProofV2
