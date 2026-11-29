module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentScalarTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectTypedScratchMemberProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentScalarProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (valueUnique headTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc zRelabel sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalDirectTypedScratchMemberProof (exact_TypedScratchMember)
open NumberedWindowInternalFunctionalRawRepack (repack)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename unaryRename moveReport makeUnary)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesArgumentProofV2 (exact_ConstructorArgumentCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsProofV1 (exact_BagOutput)
open Paper16AccessibilityMilestoneConstructorCoordinatesArgumentScalarTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI mp)

attribute [local irreducible] programGraph

private theorem fromActualScratch (i : Program 1) (L : Program 3) (types : List Nat) (extras : Bool)
    {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)} (x a bag : OTerm α)
    (observed : Nonempty (Derivation B Γ (unary (scratchBag i L types extras) bag x)))
    (inside : Nonempty (Derivation B Γ (memberGraph bag a))) :
    Nonempty (Derivation B Γ (unary i (suc z) a)) := by
  let scratch := scratchBag i L types extras
  apply programCases repack ![bag] (unary i (suc z) a)
  intro β j Δ raw keep packed
  rw [inputsRename] at packed
  rw [unaryRename,sucRelabel,zRelabel]
  have observed' := moveReport j Δ keep scratch bag x observed
  have inside' := renameInto inside j Δ keep
  rw [graphRename] at inside'
  let x' := x.relabel j
  let a' := a.relabel j
  let bag' := bag.relabel j
  have chosen : Nonempty (Derivation B Δ (unary (coordinateBag i L types extras) raw x')) :=
    makeUnary repack scratch raw x' bag' packed observed'
  apply exact_BagOutput i L types extras B β Δ x' raw (unary i (suc z) a') chosen
  intro γ k Θ code retain found _ typed
  rw [unaryRename,sucRelabel,zRelabel]
  have original := moveReport k Θ retain scratch bag' x' observed'
  have e := valueUnique scratch (bag'.relabel k) code ![x'.relabel k] original found
  have member := renameInto inside' k Θ retain
  rw [graphRename] at member
  have retained : Nonempty (Derivation B Θ (memberGraph code (a'.relabel k))) :=
    headTransport scratchMember (suc z) (bag'.relabel k) code ![a'.relabel k] e member
  exact mp (exact_TypedScratchMember i B γ Θ code (a'.relabel k)) (andI typed retained)

theorem exact_ConstructorArgumentScalar : ConstructorArgumentScalar := by
  intro i L types B α Γ x a held
  apply exact_ConstructorArgumentCases i L types B α Γ x a (unary i (suc z) a) held
  intro extras β j Δ bag _ found inside
  rw [unaryRename,sucRelabel,zRelabel]
  exact fromActualScratch i L types extras (x.relabel j) (a.relabel j) bag found inside

#print axioms exact_ConstructorArgumentScalar

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentScalarProofV1
