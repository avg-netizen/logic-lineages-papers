module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLexicalSlotOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.SixSol20261112.Integration.GraphCongruenceProof

/-! Open stored-context equations at the target SHA-256
`2379aed47ffd6e75882973e8183469d1f80070520f7700d6e7f426d24a647e63`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero branch)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue conjunctionAccept conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCases)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual equalitySelf)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalNumericIteration (repeatStep repeatGraph repeatProgram)
open ID1Completion.InternalNumericIterationProof (frontSuccForward frontSuccBackward)
open ID1Completion.InternalNumericIterationSupportProof (repeatZeroValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.SourceComputabilityCompletion.OriginalFinalVariableCanonicalSupportProof (iffForward iffBackward)
open ID1Completion.SourceComputabilityCompletion.SixSol20261112.Integration.ClosedTransportTargets (ProgramGraphEquivalent)
open ID1Completion.SourceComputabilityCompletion.SixSol20261112.Integration.GraphCongruenceProof
  (equivalentRefl recursionCongruence)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowPRInternalControl (conditional)
open NumberedWindowInternalCoverLexicalSlotTargets
open NumberedWindowInternalCoverLexicalSlotOpenProof (exact_OpenCoverPhysicalLexicalSlot)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail cellGood)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename rawConsRename)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackLexicalTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem wireAt (p : Program 1) (i : Fin 3) (out : OTerm α) (tape : Fin 3 → OTerm α)
    (graph : G B Γ p out ![tape i]) :
    G B Γ (.composition p (fun _ : Fin 1 => .projection i)) out tape := by
  apply compositionValue p (fun _ : Fin 1 => .projection i) out tape ![tape i] graph
  intro j
  obtain rfl := Fin.eq_zero j
  exact projectionValue i tape

private theorem branchWires (out val : OTerm α) (tape : Fin 3 → OTerm α)
    (tailRead : G B Γ cellTail val ![tape 1]) :
    G B Γ dropStep out tape ↔ G B Γ (repeatStep dropOneContext) out tape := by
  let origin : Fin 3 → Program 3 := ![.projection 1,constantZero 3,dropTail]
  let thinned : Fin 3 → Program 1 := ![.projection 0,constantZero 1,cellTail]
  let args : Fin 3 → OTerm α := ![tape 1,z,val]
  let single : Fin 1 → OTerm α := ![tape 1]
  have original : ∀ i, G B Γ (origin i) (args i) tape := by
    intro i
    exact Fin.cases (projectionValue 1 tape)
      (Fin.cases (constantZeroValue tape)
        (Fin.cases (wireAt cellTail 1 val tape tailRead) (fun j => Fin.elim0 j))) i
  have next : ∀ i, G B Γ (thinned i) (args i) single := by
    intro i
    exact Fin.cases (projectionValue 0 single)
      (Fin.cases (constantZeroValue single) (Fin.cases tailRead (fun j => Fin.elim0 j))) i
  have project : ∀ i : Fin 1, G B Γ (.projection 1) (single i) tape := by
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 tape
  constructor
  · intro old
    have cond := compositionRecover conditional origin out tape args old original
    have drop : G B Γ dropOneContext out single :=
      compositionValue conditional thinned out single args cond next
    exact wireAt dropOneContext 1 out tape drop
  · intro repeated
    have unaryRun := compositionRecover dropOneContext (fun _ : Fin 1 => .projection 1)
      out tape single repeated project
    have cond := compositionRecover conditional thinned out single args unaryRun next
    exact compositionValue conditional origin out tape args cond original

private theorem sameStep : ProgramGraphEquivalent dropStep (repeatStep dropOneContext) := by
  intro B α Γ out tape
  have direction (p q : Program 3)
      (convert : ∀ (β : Type) (Δ : List (Formula β)) (r tail : OTerm β)
        (xs : Fin 3 → OTerm β), G B Δ cellTail tail ![xs 1] → G B Δ p r xs → G B Δ q r xs) :
        Nonempty (Derivation B Γ ((programGraph p out tape).imp (programGraph q out tape))) := by
    let source := programGraph p out tape
    let context := source :: Γ
    have supplied : G B context p out tape := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have target : G B context q out tape := by
      apply programCases cellTail ![tape 1] (programGraph q out tape)
      intro β j Δ tail keep read
      rw [inputsRename] at read
      rw [programRename]
      have moved := renameInto supplied j Δ keep
      rw [programRename] at moved
      exact convert β Δ (out.relabel j) tail (fun i => (tape i).relabel j) read moved
    exact target.map Derivation.implicationIntroduction
  obtain ⟨fwd⟩ := direction dropStep (repeatStep dropOneContext)
    (fun β Δ r tail xs read => (branchWires r tail xs read).mp)
  obtain ⟨back⟩ := direction (repeatStep dropOneContext) dropStep
    (fun β Δ r tail xs read => (branchWires r tail xs read).mpr)
  exact ⟨Derivation.conjunctionIntroduction fwd back⟩

private theorem sameDrop : ProgramGraphEquivalent dropContext (repeatProgram dropOneContext) :=
  recursionCongruence (equivalentRefl (.projection (0 : Fin 1))) sameStep

theorem exact_LexicalDropShift : LexicalDropShift := by
  intro B α Γ idx ty context remaining
  let longer := rawCons ty context
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) ty context
  have cut : G B Γ dropOneContext context ![longer] :=
    successorBranchIntro (.projection 0) (constantZero 1) cellTail context _ ![longer]
      (projectionValue 0 ![longer]) ⟨Derivation.conjunctionRight (Derivation.conjunctionRight cell)⟩
  let top := sameDrop B α Γ remaining ![suc idx,longer]
  let bottom := sameDrop B α Γ remaining ![idx,context]
  exact ⟨fun run => iffBackward bottom
      (frontSuccForward dropOneContext idx remaining longer context cut (iffForward top run)),
    fun run => iffBackward top
      (frontSuccBackward dropOneContext idx remaining longer context cut (iffForward bottom run))⟩

private theorem droppedAt (i ctx ty rest : OTerm α)
    (got : G B Γ dropContext rest ![i,ctx]) : G B Γ dropped rest ![i,ctx,ty] := by
  let xs : Fin 3 → OTerm α := ![i,ctx,ty]
  apply compositionValue dropContext (fun j : Fin 2 => Program.projection ((![0,1] : Fin 2 → Fin 3) j))
    rest xs ![i,ctx] got
  intro j
  exact Fin.cases (projectionValue 0 xs) (Fin.cases (projectionValue 1 xs) (fun k => Fin.elim0 k)) j

private theorem slotAt (i ctx ty rest value : OTerm α)
    (got : G B Γ dropContext rest ![i,ctx])
    (good : G B Γ cellGood (suc z) ![rest])
    (head : G B Γ cellHead value ![rest]) :
    G B Γ slotCheck (suc z) ![i,ctx,ty] ↔ Nonempty (Derivation B Γ (eqn value ty)) := by
  let xs : Fin 3 → OTerm α := ![i,ctx,ty]
  have descend := droppedAt i ctx ty rest got
  have good' : G B Γ inhabited (suc z) xs := by
    apply compositionValue cellGood (fun _ : Fin 1 => dropped) (suc z) xs ![rest] good
    intro j
    obtain rfl := Fin.eq_zero j
    exact descend
  have read : G B Γ atType value xs := by
    apply compositionValue cellHead (fun _ : Fin 1 => dropped) value xs ![rest] head
    intro j
    obtain rfl := Fin.eq_zero j
    exact descend
  let tests := NumberedWindowInternalCoverAuxApplicationsTargets.binary equalityTest atType (.projection 2)
  have fields : ∀ j, G B Γ ((![atType,.projection 2] : Fin 2 → Program 3) j)
      ((![value,ty] : Fin 2 → OTerm α) j) xs := by
    intro j
    exact Fin.cases read (Fin.cases (projectionValue 2 xs) (fun k => Fin.elim0 k)) j
  constructor
  · intro held
    obtain ⟨all⟩ := conjunctionRecover inhabited tests xs held
    exact equalityOfAcceptance value ty
      (compositionRecover equalityTest ![atType,.projection 2] (suc z) xs ![value,ty]
        ⟨Derivation.conjunctionRight all⟩ fields)
  · intro same
    exact conjunctionAccept inhabited tests xs good'
      (compositionValue equalityTest ![atType,.projection 2] (suc z) xs ![value,ty]
        (equalityOfEqual value ty same) fields)

theorem exact_LexicalSlotNewest : LexicalSlotNewest := by
  intro B α Γ entryTy context ty
  let extended := rawCons entryTy context
  have zero : G B Γ dropContext extended ![z,extended] :=
    iffBackward (sameDrop B α Γ extended ![z,extended]) (repeatZeroValue dropOneContext extended)
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) entryTy context
  exact slotAt z extended ty extended entryTy zero
    ⟨Derivation.conjunctionLeft cell⟩ ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩

theorem exact_LexicalSlotOlder : LexicalSlotOlder := by
  intro B α Γ idx entryTy context ty
  let extended := rawCons entryTy context
  constructor
  · intro fromExtended
    apply exact_OpenCoverPhysicalLexicalSlot B α Γ (suc idx) extended ty _ fromExtended
    intro β j Δ remaining _ held
    simp only [programRename,tripleInputsRename,sucRelabel,zRelabel]
    obtain ⟨droppedHere,good,head⟩ := held
    simp only [sucRelabel,extended,rawConsRename] at droppedHere
    have shift := exact_LexicalDropShift B β Δ (idx.relabel j) (entryTy.relabel j) (context.relabel j) remaining
    exact (slotAt (idx.relabel j) (context.relabel j) (ty.relabel j) remaining (ty.relabel j)
      (shift.mp droppedHere) good head).mpr ⟨ID1Completion.InternalTagArithmeticSupportProof.refl _⟩
  · intro old
    apply exact_OpenCoverPhysicalLexicalSlot B α Γ idx context ty _ old
    intro β j Δ remaining _ held
    simp only [programRename,tripleInputsRename,sucRelabel,zRelabel,extended,rawConsRename]
    obtain ⟨droppedHere,good,head⟩ := held
    have shift := exact_LexicalDropShift B β Δ (idx.relabel j) (entryTy.relabel j) (context.relabel j) remaining
    exact (slotAt (suc (idx.relabel j)) (rawCons (entryTy.relabel j) (context.relabel j))
      (ty.relabel j) remaining (ty.relabel j) (shift.mpr droppedHere) good head).mpr
        ⟨ID1Completion.InternalTagArithmeticSupportProof.refl _⟩

#print axioms exact_LexicalDropShift
#print axioms exact_LexicalSlotNewest
#print axioms exact_LexicalSlotOlder

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalProofV1
