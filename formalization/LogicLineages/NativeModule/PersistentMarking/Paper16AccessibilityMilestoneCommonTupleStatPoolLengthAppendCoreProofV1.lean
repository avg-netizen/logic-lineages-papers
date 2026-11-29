module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthRowsProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendListProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

/-! Frozen d8a8fdc34eba9f059f74aab8a3e9b7bf03734e8a30db47fdb608b897034a1f42.
Original append constructor reports and physical poolLength successor. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthAppendCoreProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn emb liftBind varBind)
open ID1Completion.InternalTagArithmeticSupportProof (symm trans congTerm congSuc)
open ID1Completion.InternalAdditionLawsProof (add addSubst leftZero leftSuccessor)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalApplicationValidityStackAppend (append)
open ID1Completion.InternalApplicationValidityStackAppendListProof (appendZeroRecover consForward)
open ID1Completion.InternalControlGraphSupportProof (valueUnique headTransport)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary suc z)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open Paper16AccessibilityMilestoneCommonTupleStatPoolLengthRowsProofV1
attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

abbrev appended (front suffix out : OTerm α) : Formula α := programGraph append out ![front,suffix]
/-- The extra inert parameter allows reusing the original full-language append induction layout. -/
abbrev counted (code _index count : OTerm α) : Formula α := unary poolLength count code

theorem countedRename {α β : Type} (code index count : OTerm α) (j : α → β) :
    (counted code index count).relabel j = counted (code.relabel j) (index.relabel j) (count.relabel j) :=
  unaryRename poolLength count code j

theorem renameCount {β : Type} (out code index : OTerm α)
    (held : Nonempty (Derivation B Γ (counted code index out))) (j : α → β)
    (Δ : List (Formula β)) (keep : ∀ q ∈ Γ, q.relabel j ∈ Δ) :
    Nonempty (Derivation B Δ (counted (code.relabel j) (index.relabel j) (out.relabel j))) := by
  have moved := ID1Completion.InternalGraphCompositionFunctionalityProof.renameInto held j Δ keep
  rw [countedRename] at moved
  exact moved

private def congFirst (r : OTerm α) {s t : OTerm α}
    (d : Derivation B Γ (eqn s t)) : Derivation B Γ (eqn (add s r) (add t r)) := by
  have e := congTerm (add (.var (.inr (0 : Fin 1))) (r.relabel Sum.inl)) d
  simpa only [addSubst,varBind,liftBind] using e

theorem exact_PoolLengthAppendNil (suffix joined index cl cr co : OTerm α)
    (a : Nonempty (Derivation B Γ (appended z suffix joined)))
    (l : Nonempty (Derivation B Γ (counted z index cl)))
    (r : Nonempty (Derivation B Γ (counted suffix index cr)))
    (o : Nonempty (Derivation B Γ (counted joined index co))) :
    Nonempty (Derivation B Γ (eqn co (add cl cr))) := by
  have anchor := appendZeroRecover joined suffix a
  have p := headTransport poolLength co joined suffix Fin.elim0 anchor o
  obtain ⟨hr⟩ := valueUnique poolLength co cr ![suffix] p r
  obtain ⟨hl⟩ := valueUnique poolLength cl z ![z] l (exact_OpenPoolLengthNil B α Γ)
  exact ⟨trans hr (trans (symm (leftZero cr)) (congFirst cr (symm hl)))⟩

theorem exact_PoolLengthAppendConsAtReports (front head tail suffix tailOut joined index
    leftTail joinTail cl cr co : OTerm α)
    (cell : Nonempty (Derivation B Γ (consGraph front head tail)))
    (tailAppend : Nonempty (Derivation B Γ (appended tail suffix tailOut)))
    (wholeAppend : Nonempty (Derivation B Γ (appended front suffix joined)))
    (tl : Nonempty (Derivation B Γ (counted tail index leftTail)))
    (tj : Nonempty (Derivation B Γ (counted tailOut index joinTail)))
    (l : Nonempty (Derivation B Γ (counted front index cl)))
    (o : Nonempty (Derivation B Γ (counted joined index co)))
    (h : Nonempty (Derivation B Γ (eqn joinTail (add leftTail cr)))) :
    Nonempty (Derivation B Γ (eqn co (add cl cr))) := by
  have jCell := consForward front head tail suffix tailOut joined cell tailAppend wholeAppend
  have newL := exact_OpenPoolLengthCons B α Γ front head tail leftTail cell tl
  have newJ := exact_OpenPoolLengthCons B α Γ joined head tailOut joinTail jCell tj
  obtain ⟨el⟩ := valueUnique poolLength cl (suc leftTail) ![front] l newL
  obtain ⟨ej⟩ := valueUnique poolLength co (suc joinTail) ![joined] o newJ
  obtain ⟨eq⟩ := h
  exact ⟨trans ej (trans (congSuc eq)
    (trans (symm (leftSuccessor leftTail cr)) (congFirst cr (symm el))))⟩
#print axioms exact_PoolLengthAppendNil
#print axioms exact_PoolLengthAppendConsAtReports
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthAppendCoreProofV1
