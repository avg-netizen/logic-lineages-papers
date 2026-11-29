module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundObserverTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundRowsNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnObserverProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserRawPairProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

/-! Bound seed identity at frozen target SHA-256
`96f9a5525c71beecf69972f906d6257e5e5cde3f02cb64a294181eb646bb4ea9`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundObserverProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceCalibrationProof (evalBranch)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof (successorValue valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc symm sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowExchangeAlgorithm (Row parts termNext bits row next)
open NumberedWindowExchangeAtoms (HeadPairs)
open NumberedWindowFieldAlgorithm (unpackNode)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (compositeOne)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralAuxProfileObserversProof
  (unaryObserver exact_OpenUnaryObserverIntro exact_OpenUnaryObserverElim)
open NumberedWindowInternalLiteralLeastOnObserverProof (exact_OpenLiteralSelectedObserverOn)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundShape)
open NumberedWindowInternalLiteralSingletonBoundRowsNumericProof (exact_LiteralBoundShapeBit exact_LiteralBoundShape)
open NumberedWindowInternalSparseFieldParserRawPairProof (encodedPair)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename inputsRename)
open NumberedWindowScalarAlgorithm (Settings edge)
open Paper16AccessibilityMilestoneStructuralStackBoundObserverTargetsV1

private theorem boundRows (hp : HeadPairs) (rows : List Row) (q x ty i : Nat)
    (lookup : unpackNode q = some (1,[ty,i])) :
    termNext hp rows q x = false ∧ termNext hp rows x q = false := by
  cases actual : unpackNode x with
  | none => simp [termNext,lookup,actual]
  | some view =>
    obtain ⟨tag,gs⟩ := view
    by_cases same : tag = 1
    · subst tag
      simp [termNext,lookup,actual,parts]
    · have h₁ : (tag == 1) = false := beq_eq_false_iff_ne.mpr same
      have h₂ : (1 == tag) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
      simp [termNext,lookup,actual,parts,same,h₁,h₂]

theorem exact_NumericBoundIsolation : NumericBoundIsolation := by
  intro s Γ requested q ty i located x
  have outgoing : ∀ prev, termNext s.equivalentHeads prev q x = false :=
    fun prev => (boundRows s.equivalentHeads prev q x ty i located).1
  have into : ∀ prev, termNext s.equivalentHeads prev x q = false :=
    fun prev => (boundRows s.equivalentHeads prev q x ty i located).2
  constructor
  · simp [edge,bits,row,next,encodedPair,outgoing]
  · simp [edge,bits,row,next,encodedPair,into]

theorem exact_NumericBoundObserverStable : NumericBoundObserverStable := by
  intro s ctx ty a b g _ accepted
  have source : run boundShape a = 0 := by
    rcases exact_LiteralBoundShapeBit a with zero | one
    · exact zero
    · obtain ⟨stored,index,p⟩ := (exact_LiteralBoundShape a).mp one
      have falseEdge := (exact_NumericBoundIsolation s g ty a stored index p b).1
      rw [falseEdge] at accepted
      contradiction
  have target : run boundShape b = 0 := by
    rcases exact_LiteralBoundShapeBit b with zero | one
    · exact zero
    · obtain ⟨stored,index,p⟩ := (exact_LiteralBoundShape b).mp one
      have falseEdge := (exact_NumericBoundIsolation s g ty b stored index p a).2
      rw [falseEdge] at accepted
      contradiction
  change evaluate (unaryObserver boundStamp) (ctx ::ᵥ ty ::ᵥ a ::ᵥ nil) =
    evaluate (unaryObserver boundStamp) (ctx ::ᵥ ty ::ᵥ b ::ᵥ nil)
  simp only [unaryObserver,compositeOne]
  change run boundStamp a = run boundStamp b
  unfold boundStamp run
  rw [evalBranch,evalBranch]
  change (if run boundShape a = 0 then 0 else _) = (if run boundShape b = 0 then 0 else _)
  rw [source,target]
  rfl

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem identityFromStamp (x v : OTerm α)
    (held : Nonempty (Derivation B Γ (unary boundStamp (suc x) v))) :
    Nonempty (Derivation B Γ (eqn v x)) := by
  apply optionGraphCases boundShape ![v] (eqn v x)
  · intro β j Δ keep rejected
    rw [eqnRelabel]
    rw [inputsRename] at rejected
    have record := renameInto held j Δ keep
    simp only [unaryRename,sucRelabel] at record
    have impossible := zeroBranchElim boundShape (constantZero 1) .succ
      (suc (x.relabel j)) ![v.relabel j] rejected record
    exact (valueUnique (constantZero 1) (suc (x.relabel j)) z ![v.relabel j]
      impossible (constantZeroValue ![v.relabel j])).map (fun bad => Derivation.explosion (sucNeZeroApply bad))
  · intro β j Δ count keep checked
    rw [eqnRelabel]
    rw [inputsRename] at checked
    have record := renameInto held j Δ keep
    simp only [unaryRename,sucRelabel] at record
    have next := successorBranchElim boundShape (constantZero 1) .succ (suc (x.relabel j)) count
      ![v.relabel j] checked record
    exact (valueUnique .succ (suc (x.relabel j)) (suc (v.relabel j)) ![v.relabel j]
      next (successorValue ![v.relabel j])).map (fun same => symm (cancelSuc same))

theorem exact_OpenSelectedBoundIdentity : OpenSelectedBoundIdentity := by
  intro C E s B α Γ ctx ty raw result stable shape selected
  have source : Nonempty (Derivation B Γ (unary boundStamp (suc raw) raw)) :=
    successorBranchIntro boundShape (constantZero 1) .succ (suc raw) z ![raw] shape (successorValue ![raw])
  have stamp := exact_OpenLiteralSelectedObserverOn C E s boundObserver stable ctx ty raw result (suc raw)
    selected (exact_OpenUnaryObserverIntro boundStamp ctx ty raw (suc raw) source)
  exact identityFromStamp raw result (exact_OpenUnaryObserverElim boundStamp ctx ty result (suc raw) stamp)

#print axioms exact_NumericBoundIsolation
#print axioms exact_NumericBoundObserverStable
#print axioms exact_OpenSelectedBoundIdentity

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundObserverProofV1
