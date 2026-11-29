module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentFiniteDepthTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentDepthProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentScalarProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellProgramProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentFiniteDepthProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique zeroSuccessorCases)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn zRelabel sucRelabel eqnRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalFreshProbeParsedEmitter (addressGood addressTag rawContext rawResult rawLeast)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteScalar storedTypeIn)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar shapeChecks coordinateCall)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldCellProgramProof (nilReject)
open NumberedWindowInternalSparseFieldCellSyntaxProof (moveUnary)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelope (applyUnary exactBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename rawConsRename packedBodyRename)
open NumberedWindowInternalSparseRawRunRootTapeProof (rejectLeft)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorCoordinatesArgumentDepthProofV1 (exact_ConstructorArgumentDepth)
open Paper16AccessibilityMilestoneConstructorCoordinatesArgumentDepthTargetsV1 (ConstructorPackedShape)
open Paper16AccessibilityMilestoneConstructorCoordinatesArgumentScalarProofV1 (exact_ConstructorArgumentScalar)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorCoordinatesArgumentFiniteDepthTargetsV1
open Paper16AccessibilityMilestoneRawDepthTargetsV3 (rawDepth rawDepthAt)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk)

attribute [local irreducible] programGraph

private theorem scalarAtZero (cv tv : Program 1) (Q L : Program 3) (codes : List Nat)
    {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)} :
    Nonempty (Derivation B Γ (unary (finiteScalar (addressScalar cv tv Q L) codes) z (z : OTerm α))) := by
  let shape := conjunction (.composition ID1Completion.InternalEqualityTest.equalityTest ![cellHead,addressTag])
    (applyUnary (exactBody 3) cellTail)
  have shell : Nonempty (Derivation B Γ (unary addressGood z (z : OTerm α))) :=
    rejectLeft cellGood shape ![z] nilReject
  have checked := rejectLeft addressGood
    (conjunction (applyUnary cv rawContext) (applyUnary tv rawResult)) ![z] shell
  have scalar := rejectLeft (shapeChecks cv tv) (coordinateCall Q L) ![z] checked
  exact rejectLeft (addressScalar cv tv Q L) (storedTypeIn codes) ![z] scalar

private theorem depthRename {α β : Type} (n x : OTerm α) (j : α → β) :
    (rawDepthAt n x).relabel j = rawDepthAt (n.relabel j) (x.relabel j) := by
  simp only [rawDepthAt,programRename,sucRelabel,zRelabel,binaryInputsRename]

private theorem numeralRename {α β : Type} (n : Nat) (j : α → β) :
    (numeral n : OTerm α).relabel j = (numeral n : OTerm β) := by
  induction n with
  | zero => exact zRelabel j
  | succ n ih =>
    change (suc (numeral n : OTerm α)).relabel j = suc (numeral n : OTerm β)
    rw [sucRelabel,ih]

private theorem shapeRename {B : Positive (Fin 1)} {α β : Type}
    {Γ : List (Formula α)} {Δ : List (Formula β)} (raw : OTerm α) (j : α → β)
    (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) (shape : ConstructorPackedShape (B := B) Γ raw) :
    ConstructorPackedShape (B := B) Δ (raw.relabel j) := by
  rcases shape with ⟨f,b,shape⟩ | ⟨f,t,k,b,e,shape⟩
  · exact Or.inl ⟨f.relabel j,b.relabel j,by
      simpa only [eqnRelabel,rawConsRename,numeralRename,packedBodyRename,List.map_cons,List.map_nil]
        using renameInto shape j Δ keep⟩
  · exact Or.inr ⟨f.relabel j,t.relabel j,k.relabel j,b.relabel j,e.relabel j,by
      simpa only [eqnRelabel,rawConsRename,numeralRename,packedBodyRename,List.map_cons,List.map_nil]
        using renameInto shape j Δ keep⟩

private theorem moveChild {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (p : Program 2) (out x a b : OTerm α)
    (e : Nonempty (Derivation B Γ (eqn a b)))
    (r : Nonempty (Derivation B Γ (programGraph p out ![x,a]))) :
    Nonempty (Derivation B Γ (programGraph p out ![x,b])) := by
  apply inputsTransport p out ![x,a] ![x,b] _ r
  intro i
  exact Fin.cases (⟨refl x⟩ : Nonempty (Derivation B Γ (eqn x x)))
    (Fin.cases e (fun j => Fin.elim0 j)) i

theorem exact_ConstructorArgumentFiniteDepth : ConstructorArgumentFiniteDepth := by
  intro C Base s Q cv tv scalarTypes slotTypes B α Γ n x a raw depth read shape accepted
  let L := memoFilteredLeast C Base s
  let i := finiteScalar (addressScalar cv tv Q L) scalarTypes
  let G := guardedChildLeast Q L
  let p := constructorArgument i G slotTypes
  have held : Nonempty (Derivation B Γ (programGraph p (suc z) ![x,a])) := accepted
  have typed := exact_ConstructorArgumentScalar i G slotTypes B α Γ x a held
  apply zeroSuccessorCases Γ a (rawDepthAt n a)
  · let Z := eqn a z
    have e : Nonempty (Derivation B (Z :: Γ) Z) := hyp
    have yes := moveUnary i (suc z) a z e (wk typed)
    obtain ⟨bad⟩ := valueUnique i (suc z) z ![z] yes (scalarAtZero cv tv Q L scalarTypes)
    exact ⟨Derivation.explosion (sucNeZeroApply bad)⟩
  · intro β j Δ pred keep e
    rw [depthRename]
    let N := n.relabel j
    let X := x.relabel j
    let A := a.relabel j
    let R := raw.relabel j
    have h := renameInto held j Δ keep
    rw [programRename,binaryInputsRename,sucRelabel,zRelabel] at h
    have successor := moveChild p (suc z) X A (suc pred) e h
    have d := renameInto depth j Δ keep
    rw [depthRename,sucRelabel] at d
    have r := renameInto read j Δ keep
    rw [unaryRename] at r
    have found := exact_ConstructorArgumentDepth C Base s Q i slotTypes B β Δ N X pred R d r
      (shapeRename raw j keep shape) successor
    exact moveChild rawDepth (suc z) N (suc pred) A (e.map symm) found

#print axioms exact_ConstructorArgumentFiniteDepth

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentFiniteDepthProofV1
