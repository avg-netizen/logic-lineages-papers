module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextComputabilityTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextOriginProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypingProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentScalarProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoordinateChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextComputabilityProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases programCompositionCases)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalClosedProgramsBindingProof (elimination)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalRecursionClosureSyntaxProof (conjunctionSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z emb sucRelabel zRelabel)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalCoordinateChecks (exact_CertificateRules exact_DomainRules)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalDirectTypedListTargets (jRaw)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename moveReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneCarrierDownwardTargetsV2 (CarrierDownward)
open Paper16AccessibilityMilestoneConstructorCoordinatesArgumentScalarProofV1 (exact_ConstructorArgumentScalar)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (coordinateBag scratchBag constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2 (atEndpointRecover)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
  (Accepted atEndpoint chosenWitness multisetEarlier)
open Paper16AccessibilityMilestoneConstructorInductionSyntaxV2 (argumentOfSubst argumentsRename)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextComputabilityTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsContextOriginProofV1 (exact_ContextArgumentOrigin)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypingProofV1 (exact_OpenPositiveTypedBack)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
  (andI mp conjunctionElim typedSubst computableSubst typedRename computableRename)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
  (StackPrograms argumentOf argumentsAt argumentsMatrix argumentsOn carrierOn typedOn computableOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp)

attribute [local irreducible] programGraph

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy} {α : Type}
variable {Γ : List (Formula α)}

theorem sourceArgumentComputable (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (τ : Ty) (listed : τ ∈ K) (x a : OTerm α)
    (args : D A.presentation c Γ (argumentsOn A P x))
    (member : D A.presentation c Γ (argumentOf P x a))
    (typed : D A.presentation c Γ (typedOn A τ a)) :
    D A.presentation c Γ (computableOn A τ a) := by
  let B := sourceBody A.presentation c
  let p := windowApp A
  let h := chosenH A.probes W
  let t := formulaType τ
  have tIn : t ∈ K.map formulaType := List.mem_map.mpr ⟨τ,listed,rfl⟩
  have row : Nonempty (Derivation B Γ (argumentsAt p h P t x)) :=
    conjunctionElim _ args _ (List.mem_map.mpr ⟨t,tIn,rfl⟩)
  have actual := elimination B α 1 Γ (argumentsMatrix p h P t x) (fun k => emb (![a] k)) row
  have substitute : (Sum.elim FirstOrder.Language.Term.var (fun k => emb (![a] k)) :
      α ⊕ Fin 1 → ID1Completion.InternalCalculus.Term α) =
      (fun k => emb (Sum.elim FirstOrder.Language.Term.var ![a] k)) := by
    funext k
    cases k <;> rfl
  rw [substitute] at actual
  simp only [argumentsMatrix,impSubst,conjunctionSubst,argumentOfSubst,typedSubst,
    computableSubst,witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr] at actual
  exact mp actual (andI member typed)

private theorem usingBags (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (slot : Program 3) (extra : Bool) (fuel : Program 2) (τ : Ty) (listed : τ ∈ K)
    (argumentEq : P.argument = constructorArgument A.scalar slot (K.map encodeTy))
    (cases : CarrierTypingCases A c) (down : CarrierDownward A c)
    (x y s t key : OTerm α)
    (args : D A.presentation c Γ (argumentsOn A P x))
    (typed : D A.presentation c Γ (typedOn A τ key))
    (srcScratch : D A.presentation c Γ (unary (scratchBag A.scalar slot (K.map encodeTy) extra) s x))
    (dstScratch : D A.presentation c Γ (unary (scratchBag A.scalar slot (K.map encodeTy) extra) t y))
    (inside : D A.presentation c Γ (memberGraph t key))
    (checked : D A.presentation c Γ
      (Accepted (multisetEarlier (dCore A.scalar A.path permutation)
        (coordinateBag A.scalar slot (K.map encodeTy) extra) fuel) y x)) :
    D A.presentation c Γ (computableOn A τ key) := by
  let B := sourceBody A.presentation c
  let types := K.map encodeTy
  let raw := coordinateBag A.scalar slot types extra
  let p := scratchBag A.scalar slot types extra
  let d := dCore A.scalar A.path permutation
  let xs : Fin 2 → OTerm α := ![y,x]
  let tape : Fin 3 → Program 2 := ![atEndpoint raw 1, chosenWitness d raw fuel, atEndpoint raw 0]
  apply programCompositionCases d tape (suc z) xs (computableOn A τ key) checked
  intro β j Δcoords Δ retain proof components
  let X := x.relabel j
  let Y := y.relabel j
  let Sx := s.relabel j
  let Ty := t.relabel j
  let a := key.relabel j
  have sourceValue := components 0
  have targetValue := components 2
  simp only [xs,binaryInputsRename] at sourceValue targetValue
  have src := atEndpointRecover raw 1 ![Y,X] (Δcoords 0) sourceValue
  have dst := atEndpointRecover raw 0 ![Y,X] (Δcoords 2) targetValue
  have sourceBag := moveReport j Δ retain p s x srcScratch
  have targetBag := moveReport j Δ retain p t y dstScratch
  have belongs := renameInto inside j Δ retain
  rw [graphRename] at belongs
  have original := renameInto args j Δ retain
  rw [argumentsRename] at original
  have requested := renameInto typed j Δ retain
  rw [typedRename] at requested
  have reportTape : Δcoords = ![Δcoords 0,Δcoords 1,Δcoords 2] := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k))) i
  rw [reportTape,sucRelabel,zRelabel] at proof
  have accept : Nonempty (Derivation B Δ (accepts d (Δcoords 0) (Δcoords 1) (Δcoords 2))) := by
    unfold accepts
    unfold programGraph at proof
    exact proof
  have cert := (exact_CertificateRules A.scalar (jRaw A.scalar) A.path d true c
    B β Δ (Δcoords 0) (Δcoords 2) (Δcoords 1)).2 accept
  rw [computableRename]
  apply exact_ContextArgumentOrigin S K W A c slot extra β Δ X Y (Δcoords 0) (Δcoords 2) (Δcoords 1)
    Sx Ty a (computableOn A τ a) src dst sourceBag targetBag cert belongs
  · intro γ k Θ keep member
    have oldArgs := renameInto original k Θ keep
    rw [argumentsRename] at oldArgs
    have targetType := renameInto requested k Θ keep
    rw [typedRename] at targetType
    have sourceMember : D A.presentation c Θ (argumentOf P (X.relabel k) (a.relabel k)) := by
      rw [argumentOf,argumentEq]
      exact member
    rw [computableRename]
    exact sourceArgumentComputable A c P τ listed (X.relabel k) (a.relabel k) oldArgs sourceMember targetType
  · intro γ k Θ dom keep member path
    have oldArgs := renameInto original k Θ keep
    rw [argumentsRename] at oldArgs
    have targetType := renameInto requested k Θ keep
    rw [typedRename] at targetType
    have scalar := exact_ConstructorArgumentScalar A.scalar slot types B γ Θ (X.relabel k) dom member
    have carrier : D A.presentation c Θ (carrierOn A c dom) :=
      (exact_DomainRules A.scalar (jRaw A.scalar) A.path d false c B γ Θ dom).mpr scalar
    have sourceType := exact_OpenPositiveTypedBack S K W A c cases τ γ Θ dom (a.relabel k) carrier targetType path
    have sourceMember : D A.presentation c Θ (argumentOf P (X.relabel k) dom) := by
      rw [argumentOf,argumentEq]
      exact member
    have ready := sourceArgumentComputable A c P τ listed (X.relabel k) dom oldArgs sourceMember sourceType
    rw [computableRename]
    exact down (formulaType τ) γ Θ dom (a.relabel k) carrier ready path

theorem exact_ContextChangedArgumentComputable : ContextChangedArgumentComputable := by
  intro S K W A c P slot extra fuel τ types raw scratch argumentEq listed cases down
    α Γ x y t key args typed dstScratch inside checked
  let p := scratchBag A.scalar slot (K.map encodeTy) extra
  apply programCases p ![x] (computableOn A τ key)
  intro β j Δ s retain got
  rw [inputsRename] at got
  rw [computableRename]
  have xArgs := renameInto args j Δ retain
  rw [argumentsRename] at xArgs
  have keyType := renameInto typed j Δ retain
  rw [typedRename] at keyType
  have yBag := moveReport j Δ retain p t y dstScratch
  have member := renameInto inside j Δ retain
  rw [graphRename] at member
  have earlier := renameInto checked j Δ retain
  simp only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel] at earlier
  exact usingBags A c P slot extra fuel τ listed argumentEq cases down
    (x.relabel j) (y.relabel j) s (t.relabel j) (key.relabel j)
    xArgs keyType got yBag member earlier

#print axioms sourceArgumentComputable
#print axioms exact_ContextChangedArgumentComputable

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextComputabilityProofV1
