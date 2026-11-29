module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundExchangeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundRowsNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSyntaxMemoWindowRowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserRawPairProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTapeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof

/-! Directed raw memo inversion and frozen callback calibration SHA-256
`1b5f594eb27c466c0c54cff21cf8a0f40b71b174f66471487ee9fdef4ff13245`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundExchangeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceCalibrationProof (evalBranch actualConjunctionEvaluation)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCases)
open ID1Completion.InternalControlGraphSupportProof
  (headTransport outputTransport projectionValue successorValue valueUnique zeroSuccessorCases programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc eqnRelabel zRelabel sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowExchangeAlgorithm (bits row next parts termNext Row)
open NumberedWindowExchangeAtoms (HeadPairs)
open NumberedWindowFieldAlgorithm (unpackNode)
open NumberedWindowInternalAuxExchangeMemoStepTargets
  (unaryAfter binaryAfter rawSource rawTarget currentKey packedKey)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph)
open NumberedWindowInternalLiteralBiAuxRawMemoOpenProof (biAuxRawMemo exact_OpenBiAuxRawMemoSelected)
open NumberedWindowInternalLiteralBiAuxRawMemoStageProof (rawAuxMemoGate rawAuxMemoStage)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundShape)
open NumberedWindowInternalLiteralSingletonBoundRowsNumericProof (exact_LiteralBoundShapeBit exact_LiteralBoundShape)
open NumberedWindowInternalLiteralSyntaxMemoWindowRowProof (zeroRow)
open NumberedWindowInternalLiteralTypedContextMemoProof (contextualRow contextualTable exact_OpenSelectedContextMemo)
open NumberedWindowInternalLiteralTypedContextUpdateProof (contextUpdate exact_OpenContextMemoUpdate)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open NumberedWindowInternalLiteralTypedMemoStageProof (typedMemoStage)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (scratchRow scratchTable)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparseFieldParserRawPairProof (encodedPair)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowInternalSparseRawRunRootTapeProof (rejectLeft)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G seedInput)
open Paper16AccessibilityMilestoneStructuralStackBoundExchangeTargetsV1
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (addOne)

private theorem noBoundRows (hp : HeadPairs) (rs : List Row) (a b ty i : Nat)
    (read : unpackNode a = some (1,[ty,i])) :
    termNext hp rs a b = false ∧ termNext hp rs b a = false := by
  cases bRead : unpackNode b with
  | none => simp [termNext,read,bRead]
  | some partsRead =>
    obtain ⟨tag,fs⟩ := partsRead
    by_cases same : tag = 1
    · subst tag
      simp [termNext,read,bRead,parts]
    · have h₁ : (tag == 1) = false := beq_eq_false_iff_ne.mpr same
      have h₂ : (1 == tag) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
      simp [termNext,read,bRead,parts,h₁,h₂]

private theorem boundRawBits (hp : HeadPairs) (a b ty i : Nat)
    (read : unpackNode a = some (1,[ty,i])) :
    (bits hp a b).1 = false ∧ (bits hp b a).1 = false := by
  have left (rs) : termNext hp rs a b = false := (noBoundRows hp rs a b ty i read).1
  have right (rs) : termNext hp rs b a = false := (noBoundRows hp rs a b ty i read).2
  exact ⟨by simp [bits,row,next,encodedPair,left],by simp [bits,row,next,encodedPair,right]⟩

theorem exact_BoundEdgeFrontCalibrated : BoundEdgeFrontCalibrated := by
  intro s X fit a b
  let xs := a ::ᵥ b ::ᵥ nil
  have calibrated : evaluate X xs = ((bits s.equivalentHeads a b).1).toNat := fit a b
  change evaluate (boundEdgeFront X) xs = _
  rw [boundEdgeFront,actualConjunctionEvaluation,calibrated]
  cases accepted : (bits s.equivalentHeads a b).1 with
  | false => simp
  | true =>
    have zeroA : run boundShape a = 0 := by
      rcases exact_LiteralBoundShapeBit a with none | some
      · exact none
      · obtain ⟨ty,i,shape⟩ := (exact_LiteralBoundShape a).mp some
        rw [(boundRawBits s.equivalentHeads a b ty i shape).1] at accepted
        contradiction
    have zeroB : run boundShape b = 0 := by
      rcases exact_LiteralBoundShapeBit b with none | some
      · exact none
      · obtain ⟨ty,i,shape⟩ := (exact_LiteralBoundShape b).mp some
        rw [(boundRawBits s.equivalentHeads b a ty i shape).2] at accepted
        contradiction
    have left : evaluate (notBoundAt 0) xs = 1 := by
      rw [notBoundAt,evalBranch]
      change (if run boundShape a = 0 then 1 else 0) = 1
      simp only [zeroA,if_pos rfl]
    have right : evaluate (notBoundAt 1) xs = 1 := by
      rw [notBoundAt,evalBranch]
      change (if run boundShape b = 0 then 1 else 0) = 1
      simp only [zeroB,if_pos rfl]
    rw [actualConjunctionEvaluation,left,right]
    rfl

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem atStage (X : Program 2) (V : Program 1) (q r prior old : OTerm α)
    (key : Nonempty (Derivation B Γ (eqn (suc prior) (pairTerm q r))))
    (shape : Nonempty (Derivation B Γ (unary termShape z q)))
    (held : Nonempty (Derivation B Γ (contextUpdate (rawAuxMemoStage X V) (suc z) z prior old))) :
    G B Γ X (suc z) ![q,r] := by
  let xs : Fin 4 → OTerm α := ![prior,old,z,z]
  have exactKey : G B Γ currentKey (suc prior) xs :=
    unaryGraph .succ (.projection 0) (suc prior) prior xs (successorValue ![prior]) (projectionValue 0 xs)
  have selected := outputTransport currentKey (suc prior) (pairTerm q r) xs key exactKey
  have packed : G B Γ packedKey (rawCons q r) xs :=
    unaryGraph .succ currentKey (rawCons q r) (pairTerm q r) xs (successorValue ![pairTerm q r]) selected
  obtain ⟨fields⟩ := canonicalCell (body := B) (Γ := Γ) q r
  have left := unaryGraph cellHead packedKey q (rawCons q r) xs
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight fields)⟩ packed
  have right := unaryGraph cellTail packedKey r (rawCons q r) xs
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight fields)⟩ packed
  let later := conjunction (unaryAfter V rawSource)
    (conjunction (unaryAfter V rawTarget) (typedMemoStage (constantOne 4)))
  have source := unaryGraph termShape rawSource z q xs shape left
  have no : G B Γ (rawAuxMemoGate V) z xs :=
    rejectLeft (unaryAfter termShape rawSource) later xs source
  have took := zeroBranchElim (rawAuxMemoGate V) (binaryAfter X rawSource rawTarget)
    (constantOne 4) (suc z) xs no held
  apply compositionRecover X ![rawSource,rawTarget] (suc z) xs ![q,r] took
  intro i
  exact Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)) i

private theorem atSuccessor (X : Program 2) (V : Program 1) (q r prior : OTerm α)
    (key : Nonempty (Derivation B Γ (eqn (suc prior) (pairTerm q r))))
    (shape : Nonempty (Derivation B Γ (unary termShape z q)))
    (held : Nonempty (Derivation B Γ (contextualRow (rawAuxMemoStage X V) (suc z) z (suc prior)))) :
    G B Γ X (suc z) ![q,r] := by
  let R := rawAuxMemoStage X V
  apply programCases (scratchTable (constantZero 2) R) ![prior,z,z] (programGraph X (suc z) ![q,r])
  intro β j Δ old keep table
  simp only [tripleInputsRename,zRelabel] at table
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel]
  have exactKey := renameInto key j Δ keep
  simp only [eqnRelabel,sucRelabel,typedPairRename] at exactKey
  have shapeRead := renameInto shape j Δ keep
  simp only [unaryRename,zRelabel] at shapeRead
  have rowGraph := renameInto held j Δ keep
  simp only [contextualRow,programRename,tripleInputsRename,sucRelabel,zRelabel] at rowGraph
  have checked := (exact_OpenContextMemoUpdate R (suc z) z (prior.relabel j) old table).mpr rowGraph
  exact atStage X V (q.relabel j) (r.relabel j) (prior.relabel j) old exactKey shapeRead checked

theorem exact_OpenRawMemoNonAuxiliary : OpenRawMemoNonAuxiliary := by
  intro X V B α Γ q r shape held
  let R := rawAuxMemoStage X V
  let key := pairTerm q r
  have selected := (exact_OpenBiAuxRawMemoSelected X V q r).mp held
  have report := (exact_OpenSelectedContextMemo R (suc z) z q r).mp selected
  apply zeroSuccessorCases Γ key (programGraph X (suc z) ![q,r])
  · let impossible := eqn key z
    have eq : Nonempty (Derivation B (impossible :: Γ) impossible) := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have atZero := headTransport (scratchRow (constantZero 2) R) (suc z) key z ![z,z] eq (addOne impossible report)
    have bad := valueUnique (scratchRow (constantZero 2) R) (suc z) z ![z,z,z] atZero (zeroRow R z)
    exact bad.map (fun stays => Derivation.explosion (sucNeZeroApply stays))
  · intro β j Δ prior keep shapeKey
    simp only [programRename,binaryInputsRename,sucRelabel,zRelabel]
    simp only [key,typedPairRename] at shapeKey
    have inherited := renameInto shape j Δ keep
    simp only [unaryRename,zRelabel] at inherited
    have moved := renameInto report j Δ keep
    simp only [contextualRow,programRename,tripleInputsRename,sucRelabel,zRelabel,typedPairRename] at moved
    have atKnown := headTransport (scratchRow (constantZero 2) R) (suc z)
      (pairTerm (q.relabel j) (r.relabel j)) (suc prior) ![z,z] shapeKey moved
    exact atSuccessor X V (q.relabel j) (r.relabel j) prior (shapeKey.map symm) inherited atKnown

#print axioms exact_BoundEdgeFrontCalibrated
#print axioms exact_OpenRawMemoNonAuxiliary

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundExchangeProofV1
