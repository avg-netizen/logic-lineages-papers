module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

/-! Execution on the target with SHA-256
`deddafdefdae9e1ad733243511389f694a5acca7519e8d4896a64c518bd149d8`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSeedProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof
  (zeroBranchIntro zeroBranchElim successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue outputTransport valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal predOne)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundShape boundLowerCode boundType loweredIndex)
open NumberedWindowInternalLiteralSingletonBoundOpenLowerProof (exact_OpenPredOneSuccessor)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm exact_OpenBoundRead)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (applyUnary field)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem seedRead (p : Program 1) (i : Fin 2) (out : OTerm α)
    (xs : Fin 2 → OTerm α) (held : Nonempty (Derivation B Γ (unary p out (xs i)))) :
    G B Γ (seedInput p i) out xs := by
  apply compositionValue p (fun _ : Fin 1 => .projection i) out xs ![xs i] held
  intro j
  obtain rfl := Fin.eq_zero j
  exact projectionValue i xs

private theorem tailBoundGraph (ty index : OTerm α) (s : OTerm α) :
    G B Γ boundPredecessorRaw (boundTerm ty index) ![s,boundTerm ty (suc index)] := by
  let r := boundTerm ty (suc index)
  let xs : Fin 2 → OTerm α := ![s,r]
  let ys : Fin 3 → OTerm α := ![z,z,r]
  have fields := exact_OpenBoundRead (B := B) (Γ := Γ) ty (suc index)
  have lower := makeUnary predOne (field 1) index r (suc index)
    (exact_OpenPredOneSuccessor index) fields.2.2
  have tyReport : G B Γ boundType ty ys := onTape (field 0) 2 ty ys fields.2.1
  have indexReport : G B Γ loweredIndex index ys :=
    onTape (applyUnary predOne (field 1)) 2 index ys lower
  have tail := consOfGraph loweredIndex (constantZero 3)
    index z ys indexReport (constantZeroValue ys)
  have newBody := consOfGraph boundType (consOf loweredIndex (constantZero 3))
    ty (rawCons index z) ys tyReport tail
  have code : G B Γ boundLowerCode (boundTerm ty index) ys :=
    consOfGraph (literal 3 1) (consOf boundType (consOf loweredIndex (constantZero 3)))
      (suc z) (rawCons ty (rawCons index z)) ys (literalGraph 1 ys) newBody
  apply compositionValue boundLowerCode ![constantZero 2,constantZero 2,.projection 1]
    (boundTerm ty index) xs ys code
  intro i
  exact Fin.cases (constantZeroValue xs)
    (Fin.cases (constantZeroValue xs) (Fin.cases (projectionValue 1 xs) (fun j => Fin.elim0 j))) i

private theorem pushedBranch (seed : Program 2) (entryTy u e boundTy index out : OTerm α) :
    G B Γ (boundSeed seed) out ![rawCons (rawCons entryTy u) e,boundTerm boundTy index] ↔
      G B Γ (pushedBoundRaw seed) out ![rawCons (rawCons entryTy u) e,boundTerm boundTy index] := by
  let xs : Fin 2 → OTerm α := ![rawCons (rawCons entryTy u) e,boundTerm boundTy index]
  have shape := seedRead boundShape 1 (suc z) xs (exact_OpenBoundRead (B := B) (Γ := Γ) boundTy index).1
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) (rawCons entryTy u) e
  have good := seedRead cellGood 0 (suc z) xs ⟨Derivation.conjunctionLeft cell⟩
  let inner := branch (seedInput cellGood 0) seed (pushedBoundRaw seed)
  exact ⟨fun held =>
      successorBranchElim (seedInput cellGood 0) seed (pushedBoundRaw seed) out z xs good
        (successorBranchElim (seedInput boundShape 1) seed inner out z xs shape held),
    fun held =>
      successorBranchIntro (seedInput boundShape 1) seed inner out z xs shape
        (successorBranchIntro (seedInput cellGood 0) seed (pushedBoundRaw seed) out z xs good held)⟩

theorem exact_BoundSeedNewest : BoundSeedNewest := by
  intro seed B α Γ ty u e raw out given
  let entry := rawCons ty u
  let stack := rawCons entry e
  let xs : Fin 2 → OTerm α := ![stack,boundTerm ty z]
  obtain ⟨outer⟩ := canonicalCell (body := B) (Γ := Γ) entry e
  obtain ⟨inner⟩ := canonicalCell (body := B) (Γ := Γ) ty u
  have addr : Nonempty (Derivation B Γ (unary boundArgumentAddress u stack)) :=
    makeUnary cellTail cellHead u stack entry
      ⟨Derivation.conjunctionRight (Derivation.conjunctionRight inner)⟩
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight outer)⟩
  have hit : G B Γ boundArgumentRaw raw xs :=
    seedRead (applyUnary rawLeast boundArgumentAddress) 0 raw xs
      (makeUnary rawLeast boundArgumentAddress raw stack u given addr)
  have zero := seedRead (field 1) 1 z xs (exact_OpenBoundRead (B := B) (Γ := Γ) ty z).2.2
  constructor
  · intro held
    have graph := (pushedBranch seed ty u e ty z out).mp held
    have chosen := zeroBranchElim (seedInput (field 1) 1) boundArgumentRaw (olderBoundRaw seed) out xs zero graph
    exact valueUnique boundArgumentRaw out raw xs chosen hit
  · intro same
    apply (pushedBranch seed ty u e ty z out).mpr
    exact zeroBranchIntro (seedInput (field 1) 1) boundArgumentRaw (olderBoundRaw seed) out xs zero
      (outputTransport boundArgumentRaw raw out xs (same.map symm) hit)

theorem exact_BoundSeedOlder : BoundSeedOlder := by
  intro seed B α Γ entryTy boundTy u e index out
  let entry := rawCons entryTy u
  let stack := rawCons entry e
  let xs : Fin 2 → OTerm α := ![stack,boundTerm boundTy (suc index)]
  let ys : Fin 2 → OTerm α := ![e,boundTerm boundTy index]
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) entry e
  have oldStack := seedRead cellTail 0 e xs ⟨Derivation.conjunctionRight (Derivation.conjunctionRight cell)⟩
  have oldBound : G B Γ boundPredecessorRaw (boundTerm boundTy index) xs :=
    tailBoundGraph boundTy index stack
  have branchIndex := seedRead (field 1) 1 (suc index) xs (exact_OpenBoundRead (B := B) (Γ := Γ) boundTy (suc index)).2.2
  have records : ∀ i, G B Γ ((![seedInput cellTail 0,boundPredecessorRaw] : Fin 2 → Program 2) i)
      (ys i) xs := by
    intro i
    exact Fin.cases oldStack (Fin.cases oldBound (fun j => Fin.elim0 j)) i
  constructor
  · intro held
    have hit := (pushedBranch seed entryTy u e boundTy (suc index) out).mp held
    have run := successorBranchElim (seedInput (field 1) 1) boundArgumentRaw (olderBoundRaw seed)
      out index xs branchIndex hit
    exact compositionRecover seed ![seedInput cellTail 0,boundPredecessorRaw] out xs ys run records
  · intro old
    apply (pushedBranch seed entryTy u e boundTy (suc index) out).mpr
    exact successorBranchIntro (seedInput (field 1) 1) boundArgumentRaw (olderBoundRaw seed)
      out index xs branchIndex (compositionValue seed ![seedInput cellTail 0,boundPredecessorRaw] out xs ys old records)

theorem exact_BoundSeedOther : BoundSeedOther := by
  intro seed B α Γ e raw out no
  let xs : Fin 2 → OTerm α := ![e,raw]
  have branchZero := seedRead boundShape 1 z xs no
  let active := branch (seedInput cellGood 0) seed (pushedBoundRaw seed)
  exact ⟨zeroBranchElim (seedInput boundShape 1) seed active out xs branchZero,
    zeroBranchIntro (seedInput boundShape 1) seed active out xs branchZero⟩

#print axioms exact_BoundSeedNewest
#print axioms exact_BoundSeedOlder
#print axioms exact_BoundSeedOther

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSeedProofV1
