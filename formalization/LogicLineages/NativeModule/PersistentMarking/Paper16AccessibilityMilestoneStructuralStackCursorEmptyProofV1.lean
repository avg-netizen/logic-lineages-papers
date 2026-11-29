module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorEmptyTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationFixedPointProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeSyntaxProof

/-! Natural induction for the actual exhausted cursor. Frozen target SHA-256
`190a4cf5269b1cca15cdf5cdbc74b5a0b326082ce4201c7b48205a3a0a1ca655`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorEmptyProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue outputTransport projectionValue successorValue valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalNumericIteration (repeatGraph repeatProgram)
open ID1Completion.InternalNumericIterationSupportProof (repeatZeroValue repeatSuccValue)
open ID1Completion.InternalNumericIterationSyntaxProof (repeatSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z emb bindEmbedding zSubst liftBind varBind nextEmbedding nextLift nextTerm)
open ID1Completion.InternalTagArithmeticSupportProof (symm natInduction)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundShape)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm exact_OpenBoundRead)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (applyUnary field)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open NumberedWindowInternalSparseRawTickShapeSyntaxProof (rawConsSubst)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G seedInput)
open Paper16AccessibilityMilestoneStructuralStackCursorEmptyTargetsV1
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem emptyStep (idx : OTerm α) :
    G B Γ cursorStep (rawCons z (suc idx)) ![rawCons z idx] := by
  let state := rawCons z idx
  let xs : Fin 1 → OTerm α := ![state]
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) z idx
  have head : G B Γ cellHead z xs := ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩
  have tail : G B Γ cellTail idx xs := ⟨Derivation.conjunctionRight (Derivation.conjunctionRight cell)⟩
  have count : G B Γ (applyUnary .succ cellTail) (suc idx) xs :=
    makeUnary .succ cellTail (suc idx) state idx (successorValue ![idx]) tail
  have next := consOfGraph (constantZero 1) (applyUnary .succ cellTail) z (suc idx) xs
    (constantZeroValue xs) count
  exact zeroBranchIntro cellHead (consOf (constantZero 1) (applyUnary .succ cellTail))
    (consOf (applyUnary cellTail cellHead) cellTail) (rawCons z (suc idx)) xs head next

theorem exact_EmptyCursorRepeat : EmptyCursorRepeat := by
  intro B α Γ idx
  let k : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let initial : OTerm α := rawCons z z
  let theta : Formula (α ⊕ Fin 1) := repeatGraph cursorStep (rawCons z k) k (rawCons z z)
  have base : Nonempty (Derivation B Γ (instantiate theta (emb z))) := by
    simpa only [theta,k,initial,instantiate,bindEmbedding,repeatSubst,rawConsSubst,
      zSubst,liftBind,varBind] using
      (repeatZeroValue (body := B) (Gamma := Γ) cursorStep initial)
  have next : Nonempty (Derivation B (theta :: Γ.map weaken) (successorInstance theta)) := by
    have run := repeatSuccValue (body := B) (Gamma := theta :: Γ.map weaken)
      cursorStep k (rawCons z k) (rawCons z (suc k)) (rawCons z z)
      ⟨Derivation.hypothesis List.mem_cons_self⟩ (emptyStep k)
    simpa only [theta,k,successorInstance,nextEmbedding,repeatSubst,rawConsSubst,
      zSubst,nextLift,nextTerm,Term.subst,Sum.elim_inr] using run
  obtain ⟨base⟩ := base
  obtain ⟨next⟩ := next
  have claim := Derivation.universalElimination (emb idx) (natInduction theta base next)
  simpa only [theta,k,instantiate,bindEmbedding,repeatSubst,rawConsSubst,zSubst,liftBind,varBind] using
    Nonempty.intro claim

private theorem wire (p : Program 1) (i : Fin 2) (out : OTerm α)
    (xs : Fin 2 → OTerm α) (held : G B Γ p out ![xs i]) :
    G B Γ (seedInput p i) out xs := by
  apply compositionValue p (fun _ : Fin 1 => .projection i) out xs ![xs i] held
  intro j
  obtain rfl := Fin.eq_zero j
  exact projectionValue i xs

private theorem emit (ty idx : OTerm α) :
    G B Γ emitBoundCursor (boundTerm ty idx) ![rawCons z idx,ty] := by
  let state := rawCons z idx
  let xs : Fin 2 → OTerm α := ![state,ty]
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) z idx
  have zero := wire cellHead 0 z xs ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩
  have index := wire cellTail 0 idx xs ⟨Derivation.conjunctionRight (Derivation.conjunctionRight cell)⟩
  have last := consOfGraph (seedInput cellTail 0) (constantZero 2) idx z xs index (constantZeroValue xs)
  have middle := consOfGraph (.projection 1) _ ty (rawCons idx z) xs (projectionValue 1 xs) last
  have raw : G B Γ cursorBoundTerm (boundTerm ty idx) xs :=
    consOfGraph (literal 2 1) _ (numeral 1) (rawCons ty (rawCons idx z)) xs (literalGraph 1 xs) middle
  exact zeroBranchIntro (seedInput cellHead 0) cursorBoundTerm cursorInsertedTerm
    (boundTerm ty idx) xs zero raw

theorem exact_CursorSeedEmpty : CursorSeedEmpty := by
  intro seed B α Γ ty idx out
  let raw := boundTerm ty idx
  let state := rawCons z idx
  let initial := rawCons (z : OTerm α) z
  let xs : Fin 2 → OTerm α := ![z,raw]
  have fields := exact_OpenBoundRead (B := B) (Γ := Γ) ty idx
  have index := wire (field 1) 1 idx xs fields.2.2
  have start : G B Γ cursorInitial initial xs :=
    consOfGraph (.projection 0) (constantZero 2) z z xs (projectionValue 0 xs) (constantZeroValue xs)
  have cursor : G B Γ stackCursor state xs := by
    apply compositionValue (repeatProgram cursorStep) ![seedInput (field 1) 1,cursorInitial]
      state xs ![idx,initial] (exact_EmptyCursorRepeat B α Γ idx)
    intro j
    exact Fin.cases index (Fin.cases start (fun i => Fin.elim0 i)) j
  have typed := wire (field 0) 1 ty xs fields.2.1
  have chosen : G B Γ cursorBoundSeed raw xs := by
    apply compositionValue emitBoundCursor ![stackCursor,seedInput (field 0) 1] raw xs ![state,ty] (emit ty idx)
    intro i
    exact Fin.cases cursor (Fin.cases typed (fun j => Fin.elim0 j)) i
  have found := successorBranchIntro (seedInput boundShape 1) seed cursorBoundSeed
    raw z xs (wire boundShape 1 (suc z) xs fields.1) chosen
  exact ⟨fun h => valueUnique (cursorSeed seed) out raw xs h found,
    fun eq => outputTransport (cursorSeed seed) raw out xs (eq.map symm) found⟩

#print axioms exact_EmptyCursorRepeat
#print axioms exact_CursorSeedEmpty

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorEmptyProofV1
