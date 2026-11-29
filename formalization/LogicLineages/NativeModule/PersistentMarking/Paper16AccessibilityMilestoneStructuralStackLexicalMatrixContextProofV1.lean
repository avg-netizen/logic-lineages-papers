module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalMatrixContextTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! The original checked frame is held under any physically matched common prefix.
Frozen target SHA-256 `b1b0e5e4c7ecdd6c53772189b10b8284c096556897f5e630604b7b0c67a71779`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalMatrixContextProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (programRename compositionValue projectionValue)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThanSupportProof (zeroConstantValue)
open ID1Completion.InternalNumericIteration (repeatProgram repeatGraph)
open ID1Completion.InternalNumericIterationProof (frontSuccBackward)
open ID1Completion.InternalNumericIterationSupportProof (repeatZeroValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverAuxApplicationsTargets (binary)
open NumberedWindowInternalChosenAuxMeasureCombine (callOne)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (quadInputsRename)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1 (matrixContextAt)
open Paper16AccessibilityMilestoneStructuralStackLexicalMatrixContextTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem cellAt (head tail : OTerm α) :
    let raw := rawCons head tail
    G B Γ cellGood (suc z) ![raw] ∧ G B Γ cellHead head ![raw] ∧ G B Γ cellTail tail ![raw] := by
  obtain ⟨c⟩ := canonicalCell (body := B) (Γ := Γ) head tail
  exact ⟨⟨.conjunctionLeft c⟩, ⟨.conjunctionLeft (.conjunctionRight c)⟩,
    ⟨.conjunctionRight (.conjunctionRight c)⟩⟩

private theorem callReport {n : Nat} (P : Program 1) (Q : Program n)
    (raw out : OTerm α) (tape : Fin n → OTerm α)
    (outer : G B Γ P out ![raw]) (inner : G B Γ Q raw tape) :
    G B Γ (callOne P Q) out tape := by
  apply compositionValue P (fun _ : Fin 1 => Q) out tape ![raw] outer
  intro i
  obtain rfl := Fin.eq_zero i
  exact inner

private theorem callRead {n : Nat} (P : Program 1) (Q : Program n)
    (raw out : OTerm α) (tape : Fin n → OTerm α)
    (outer : G B Γ (callOne P Q) out tape) (inner : G B Γ Q raw tape) :
    G B Γ P out ![raw] := by
  apply compositionRecover P (fun _ : Fin 1 => Q) out tape ![raw] outer
  intro i
  obtain rfl := Fin.eq_zero i
  exact inner

theorem exact_PrefixStepPush : PrefixStepPush := by
  intro B α Γ dom src dst
  let s := rawCons dom src
  let t := rawCons dom dst
  let p := rawCons s t
  have reports := cellAt (B := B) (Γ := Γ) s t
  have sReport := cellAt (B := B) (Γ := Γ) dom src
  have tReport := cellAt (B := B) (Γ := Γ) dom dst
  let a := applyUnary cellHead cellHead
  let b := applyUnary cellHead cellTail
  have readS : G B Γ a dom ![p] := makeUnary cellHead cellHead dom p s sReport.2.1 reports.2.1
  have readT : G B Γ b dom ![p] := makeUnary cellHead cellTail dom p t tReport.2.1 reports.2.2
  have equal : G B Γ (binary equalityTest a b) (suc z) ![p] := by
    apply compositionValue equalityTest ![a,b] (suc z) ![p] ![dom,dom]
      (equalityOfEqual dom dom ⟨refl dom⟩)
    intro i
    exact Fin.cases readS (Fin.cases readT (fun j => Fin.elim0 j)) i
  let goodS := applyUnary cellGood cellHead
  let goodT := applyUnary cellGood cellTail
  have source : G B Γ goodS (suc z) ![p] :=
    makeUnary cellGood cellHead (suc z) p s sReport.1 reports.2.1
  have target : G B Γ goodT (suc z) ![p] :=
    makeUnary cellGood cellTail (suc z) p t tReport.1 reports.2.2
  have pairAccept : G B Γ prefixMatchTest (suc z) ![p] :=
    conjunctionAccept cellGood _ ![p] reports.1
      (conjunctionAccept goodS _ ![p] source (conjunctionAccept goodT _ ![p] target equal))
  have sn := makeUnary cellTail cellHead src p s sReport.2.2 reports.2.1
  have tn := makeUnary cellTail cellTail dst p t tReport.2.2 reports.2.2
  exact successorBranchIntro prefixMatchTest (constantZero 1) prefixDropPair
    (rawCons src dst) z ![p] pairAccept
    (consOfGraph (applyUnary cellTail cellHead) (applyUnary cellTail cellTail) src dst ![p] sn tn)

theorem exact_PrefixFrameRows : PrefixFrameRows := by
  intro scalar B α Γ entries src dst
  let p := rawCons src dst
  let tape : Fin 2 → OTerm α := ![entries,p]
  let raw := frameTerm src dst entries
  let s := callOne cellHead (.projection (1 : Fin 2))
  let t := callOne cellTail (.projection (1 : Fin 2))
  let good := callOne cellGood (.projection (1 : Fin 2))
  have v := cellAt (B := B) (Γ := Γ) src dst
  have h := callReport cellHead (.projection 1) p src tape v.2.1 (projectionValue 1 tape)
  have tail := callReport cellTail (.projection 1) p dst tape v.2.2 (projectionValue 1 tape)
  have code : G B Γ prefixFrameCode raw tape := by
    exact consOfGraph s _ src _ tape h
      (consOfGraph t _ dst _ tape tail
        (consOfGraph (.projection 0) (constantZero 2) entries z tape
          (projectionValue 0 tape) (zeroConstantValue tape)))
  let F := checkedFrame scalar
  constructor
  · intro actual
    obtain ⟨result⟩ := conjunctionRecover good (callOne F prefixFrameCode) tape actual
    exact callRead F prefixFrameCode raw (suc z) tape ⟨.conjunctionRight result⟩ code
  · intro checked
    have atGood := callReport cellGood (.projection 1) p (suc z) tape v.1 (projectionValue 1 tape)
    exact conjunctionAccept good (callOne F prefixFrameCode) tape atGood
      (callReport F prefixFrameCode raw (suc z) tape checked code)

theorem readPrefixState (entries depth src dst state : OTerm α) :
    G B Γ prefixState state ![entries,depth,src,dst] ↔
      Nonempty (Derivation B Γ (repeatGraph prefixStep state depth (rawCons src dst))) := by
  let tape : Fin 4 → OTerm α := ![entries,depth,src,dst]
  let init := rawCons src dst
  let args : Fin 2 → Program 4 := ![.projection 1,prefixInitial]
  have graph : G B Γ prefixInitial init tape :=
    consOfGraph (.projection 2) (.projection 3) src dst tape
      (projectionValue 2 tape) (projectionValue 3 tape)
  have inputs (i : Fin 2) : G B Γ (args i) ((![depth,init] : Fin 2 → OTerm α) i) tape :=
    Fin.cases (projectionValue 1 tape) (Fin.cases graph (fun j => Fin.elim0 j)) i
  exact ⟨fun h => compositionRecover (repeatProgram prefixStep) args state tape ![depth,init] h inputs,
    fun h => compositionValue (repeatProgram prefixStep) args state tape ![depth,init] h inputs⟩

theorem contextRows (scalar : Program 1) (entries depth src dst state : OTerm α)
    (read : G B Γ prefixState state ![entries,depth,src,dst]) :
    Nonempty (Derivation B Γ (matrixContextAt (stackLexicalContext scalar) entries depth src dst)) ↔
      G B Γ (prefixFrameGuard scalar) (suc z) ![entries,state] := by
  let tape : Fin 4 → OTerm α := ![entries,depth,src,dst]
  let args : Fin 2 → Program 4 := ![.projection 0,prefixState]
  have inputs (i : Fin 2) : G B Γ (args i) ((![entries,state] : Fin 2 → OTerm α) i) tape :=
    Fin.cases (projectionValue 0 tape) (Fin.cases read (fun j => Fin.elim0 j)) i
  exact ⟨fun h => compositionRecover (prefixFrameGuard scalar) args (suc z) tape ![entries,state] h inputs,
    fun h => compositionValue (prefixFrameGuard scalar) args (suc z) tape ![entries,state] h inputs⟩

theorem exact_StackLexicalContextInitial : StackLexicalContextInitial := by
  intro scalar B α Γ entries src dst checked
  let init := rawCons src dst
  have step := (readPrefixState (B := B) (Γ := Γ) entries z src dst init).mpr (repeatZeroValue prefixStep init)
  apply (contextRows scalar entries z src dst init step).mpr
  exact (exact_PrefixFrameRows scalar B α Γ entries src dst).mpr checked

theorem exact_StackLexicalContextPush : StackLexicalContextPush := by
  intro scalar B α Γ entries depth src dst dom checked
  let goal := matrixContextAt (stackLexicalContext scalar) entries (suc depth) (rawCons dom src) (rawCons dom dst)
  apply programCases prefixState ![entries,depth,src,dst] goal
  intro β j Δ state keep read
  simp only [quadInputsRename] at read
  have previous := renameInto checked j Δ keep
  simp only [matrixContextAt,programRename,quadInputsRename,sucRelabel,zRelabel] at previous
  let e := entries.relabel j
  let d := depth.relabel j
  let s := src.relabel j
  let t := dst.relabel j
  let x := dom.relabel j
  have oldFrame := (contextRows scalar e d s t state read).mp previous
  have oldRepeat := (readPrefixState e d s t state).mp read
  have pushed := frontSuccBackward prefixStep d state (rawCons (rawCons x s) (rawCons x t))
    (rawCons s t) (exact_PrefixStepPush B β Δ x s t) oldRepeat
  have current := (readPrefixState e (suc d) (rawCons x s) (rawCons x t) state).mpr pushed
  simp only [goal,matrixContextAt,programRename,quadInputsRename,sucRelabel,zRelabel,rawConsRename]
  exact (contextRows scalar e (suc d) (rawCons x s) (rawCons x t) state current).mpr oldFrame

#print axioms exact_PrefixStepPush
#print axioms exact_PrefixFrameRows
#print axioms exact_StackLexicalContextInitial
#print axioms exact_StackLexicalContextPush

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalMatrixContextProofV1
