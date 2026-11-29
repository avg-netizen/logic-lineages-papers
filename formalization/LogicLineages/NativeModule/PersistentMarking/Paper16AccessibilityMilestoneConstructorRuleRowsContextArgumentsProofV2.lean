module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextArgumentsTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextComputabilityProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonScratchFactsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextArgumentsProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction)
open ID1Completion.InternalControlGraphSupportProof (programRename outputTransport headTransport)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralSingletonScratchFactsProof (exact_NoScratchNilMember)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename moveReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneCarrierDownwardTargetsV2 (CarrierDownward)
open Paper16AccessibilityMilestoneConstructorCoordinatesArgumentProofV2 (exact_ConstructorArgumentCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsProofV1 (exact_BagMemberArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (scratchBag constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2 (atEndpointRecover compareRecover)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted compareValues atEndpoint)
open Paper16AccessibilityMilestoneConstructorInductionSyntaxV2 (argumentsRename)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (emptyScratchTest)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextArgumentsTargetsV2
open Paper16AccessibilityMilestoneConstructorRuleRowsContextComputabilityProofV2
  (sourceArgumentComputable exact_ContextChangedArgumentComputable)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
  (andL andR hyp impI conjunctionIntro typedRename computableRename)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
  (StackPrograms argumentOf argumentsOn typedOn computableOn)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (argumentsMatrix)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

private theorem unchangedArgument (i : Program 1) (slot : Program 3) (types : List Nat)
    (extra : Bool) (x y code key : OTerm α)
    (same : Nonempty (Derivation B Γ (Accepted (compareValues equalityTest (scratchBag i slot types extra)) y x)))
    (read : Nonempty (Derivation B Γ (unary (scratchBag i slot types extra) code y)))
    (member : Nonempty (Derivation B Γ (memberGraph code key))) :
    Nonempty (Derivation B Γ (programGraph (constructorArgument i slot types) (suc z) ![x,key])) := by
  let p := scratchBag i slot types extra
  apply programCases p ![x] (programGraph (constructorArgument i slot types) (suc z) ![x,key])
  intro β j Δ actual retain old
  rw [inputsRename] at old
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel]
  let X := x.relabel j
  let Y := y.relabel j
  let v := code.relabel j
  let a := key.relabel j
  have bit := renameInto same j Δ retain
  simp only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel] at bit
  have h := moveReport j Δ retain p code y read
  have present := renameInto member j Δ retain
  rw [graphRename] at present
  obtain ⟨eq⟩ := equalityOfAcceptance v actual (compareRecover equalityTest p Y X v actual bit h old)
  have before := outputTransport p actual v ![X] ⟨symm eq⟩ old
  exact exact_BagMemberArgument i slot types extra B β Δ X v a before present

private theorem emptyArgument (p : Program 1) (y x code key : OTerm α)
    (empty : Nonempty (Derivation B Γ (Accepted (atEndpoint (emptyScratchTest p) 0) y x)))
    (read : Nonempty (Derivation B Γ (unary p code y)))
    (member : Nonempty (Derivation B Γ (memberGraph code key))) :
    Nonempty (Derivation B Γ (⊥ : Formula α)) := by
  have check := atEndpointRecover (emptyScratchTest p) 0 ![y,x] (suc z) empty
  have accepted : Nonempty (Derivation B Γ (Accepted equalityTest code z)) := by
    apply compositionRecover equalityTest ![p,constantZero 1] (suc z) ![y] ![code,z] check
    intro j
    exact Fin.cases read (Fin.cases (constantZeroValue ![y]) (fun k => Fin.elim0 k)) j
  exact exact_NoScratchNilMember key
    (headTransport scratchMember (suc z) code z ![key] (equalityOfAcceptance code z accepted) member)

private theorem forArgument (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (slot : Program 3) (fuel : Bool → Program 2) (τ : Ty) (listed : τ ∈ K)
    (argumentEq : P.argument = constructorArgument A.scalar slot (K.map encodeTy))
    (cases : CarrierTypingCases A c) (down : CarrierDownward A c)
    (x y a : OTerm α)
    (args : D A.presentation c Γ (argumentsOn A P x))
    (typed : D A.presentation c Γ (typedOn A τ a))
    (member : D A.presentation c Γ (argumentOf P y a))
    (moves : ∀ extra, ArgumentBagStep A c slot extra (fuel extra) Γ y x) :
    D A.presentation c Γ (computableOn A τ a) := by
  let B := sourceBody A.presentation c
  let types := K.map encodeTy
  rw [argumentOf,argumentEq] at member
  apply exact_ConstructorArgumentCases A.scalar slot types B α Γ y a (computableOn A τ a) member
  intro extra β j Δ code keep occurred inside
  let X := x.relabel j
  let Y := y.relabel j
  let v := a.relabel j
  rw [computableRename]
  have before := renameInto args j Δ keep
  rw [argumentsRename] at before
  have t := renameInto typed j Δ keep
  rw [typedRename] at t
  rcases moves extra with preserved | empty | replaced
  · have old := renameInto preserved j Δ keep
    simp only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel] at old
    have prior := unchangedArgument A.scalar slot types extra X Y code v old occurred inside
    have member' : D A.presentation c Δ (argumentOf P X v) := by
      rw [argumentOf,argumentEq]
      exact prior
    exact sourceArgumentComputable A c P τ listed X v before member' t
  · have reject := renameInto empty j Δ keep
    simp only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel] at reject
    obtain ⟨bad⟩ := emptyArgument (scratchBag A.scalar slot types extra) Y X code v reject occurred inside
    exact ⟨Derivation.explosion bad⟩
  · have comparison := renameInto replaced j Δ keep
    simp only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel] at comparison
    exact exact_ContextChangedArgumentComputable S K W A c P slot extra (fuel extra) τ argumentEq
      listed cases down β Δ X Y code v before t occurred inside comparison

theorem exact_ContextArgumentsComputable : ContextArgumentsComputable := by
  intro S K W A c P slot fuel argumentEq cases down α Γ x y args moves
  let B := sourceBody A.presentation c
  let p := windowApp A
  let h := chosenH A.probes W
  apply conjunctionIntro
  intro f listed
  obtain ⟨t,tIn,rfl⟩ := List.mem_map.mp listed
  obtain ⟨τ,τIn,rfl⟩ := List.mem_map.mp tIn
  apply actualFiniteUniversalIntroduction B α 1 Γ (argumentsMatrix p h P (formulaType τ) y)
  let j : α → α ⊕ Fin 1 := Sum.inl
  let a : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let premise := argumentOf P (y.relabel j) a ⊓ typedOn A τ a
  let Δ := premise :: Γ.map (fun f => f.relabel j)
  have keep (f : Formula α) (hf : f ∈ Γ) : f.relabel j ∈ Δ :=
    List.mem_cons_of_mem premise (List.mem_map.mpr ⟨f,hf,rfl⟩)
  have h₀ : D A.presentation c Δ premise := hyp
  have source := renameInto args j Δ keep
  rw [argumentsRename] at source
  apply impI
  apply forArgument A c P slot fuel τ τIn argumentEq cases down (x.relabel j) (y.relabel j) a
    source (andR h₀) (andL h₀)
  intro extra
  rcases moves extra with step | zero | descend
  · apply Or.inl
    simpa only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel] using renameInto step j Δ keep
  · apply Or.inr
    apply Or.inl
    simpa only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel] using renameInto zero j Δ keep
  · apply Or.inr
    apply Or.inr
    simpa only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel] using renameInto descend j Δ keep

#print axioms exact_ContextArgumentsComputable

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextArgumentsProofV2
