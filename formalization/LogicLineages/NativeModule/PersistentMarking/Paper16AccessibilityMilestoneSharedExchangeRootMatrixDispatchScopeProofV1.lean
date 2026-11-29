module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedWitnessProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePropositionalProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaPrefixScopeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchScopeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalBetaTotalityProof (addHyp)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverNamedLeavesOpenDataProof (namedRename)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalLiteralLambdaPrefixScopeProof (fiveInputsRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeSelectPreparedWitnessProofV1 (exact_SelectPreparedWitnessCongruence)
open Paper16AccessibilityMilestoneStructuralStackExchangePropositionalProofV1
  (exact_ExchangeDisjunctionMap exact_ExchangeDisjunctionRight)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

theorem rootMatrixTapeRename (Va : Program 1) (Q M : Program 3) (raw : Program 5)
    (arg depth src dst ty q w r left right : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (held : RootMatrixTape B Γ Va Q M raw arg depth src dst ty q w r left right) :
    RootMatrixTape B Δ Va Q M raw (arg.relabel j) (depth.relabel j) (src.relabel j) (dst.relabel j)
      (ty.relabel j) (q.relabel j) (w.relabel j) (r.relabel j) (left.relabel j) (right.relabel j) := by
  constructor
  · simpa only [unaryRename,sucRelabel,zRelabel] using renameInto held.argument j Δ keep
  · simpa only [programRename,fiveInputsRename,sucRelabel,zRelabel] using renameInto held.source j Δ keep
  · simpa only [windowRename] using renameInto held.sourceWindow j Δ keep
  · simpa only [matrixColumnReportRename] using renameInto held.leftColumn j Δ keep
  · simpa only [matrixColumnReportRename] using renameInto held.rightColumn j Δ keep
  · simpa only [windowRename] using renameInto held.leftWindow j Δ keep
  · simpa only [windowRename] using renameInto held.rightWindow j Δ keep

theorem rootMatrixModeRename (arg : OTerm α) (strict : Bool) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) (mode : RootMatrixMode B Γ arg strict) :
    RootMatrixMode B Δ (arg.relabel j) strict := by
  cases strict with
  | false => exact True.intro
  | true =>
    obtain ⟨dom,name,eq⟩ := mode
    refine ⟨dom.relabel j,name.relabel j,?_⟩
    simpa only [eqnRelabel,namedRename] using renameInto eq j Δ keep

theorem rootMatrixResultRename (strict : Bool) (raw : Program 5)
    (ctx ty left w right : OTerm α) (j : α → β) :
    (rootMatrixResult strict raw ctx ty left w right).relabel j =
      rootMatrixResult strict raw (ctx.relabel j) (ty.relabel j) (left.relabel j) (w.relabel j)
        (right.relabel j) := by
  cases strict with
  | false =>
    have renameOr (p q : Formula α) :
        (p ⊔ q).relabel j = p.relabel j ⊔ q.relabel j := rfl
    simp only [rootMatrixResult,Bool.false_eq_true,if_false,renameOr,eqnRelabel,
      programRename,fiveInputsRename,sucRelabel,zRelabel]
  | true =>
    simp only [rootMatrixResult,if_true,programRename,fiveInputsRename,sucRelabel,zRelabel]

theorem retapeRootReplay (raw : Program 5) (ctx ty left oldW newW right : OTerm α)
    (same : D B Γ (eqn oldW newW))
    (accepted : D B Γ (programGraph raw (suc z) ![ctx,ty,left,oldW,right])) :
    D B Γ (programGraph raw (suc z) ![ctx,ty,left,newW,right]) :=
  inputsTransport raw (suc z) ![ctx,ty,left,oldW,right] ![ctx,ty,left,newW,right]
    (fun i => Fin.cases ⟨refl ctx⟩ (Fin.cases ⟨refl ty⟩ (Fin.cases ⟨refl left⟩
      (Fin.cases same (Fin.cases ⟨refl right⟩ (fun j => Fin.elim0 j))))) i) accepted

theorem acceptRootReplay (strict : Bool) (raw : Program 5) (ctx ty left w right : OTerm α)
    (accepted : D B Γ (programGraph raw (suc z) ![ctx,ty,left,w,right])) :
    D B Γ (rootMatrixResult strict raw ctx ty left w right) := by
  cases strict with
  | false => exact exact_ExchangeDisjunctionRight B α Γ (eqn left right) _ accepted
  | true => exact accepted

theorem retapeEitherRootReplay (raw : Program 5) (ctx ty left oldW newW right : OTerm α)
    (same : D B Γ (eqn oldW newW))
    (accepted : D B Γ (rootMatrixResult false raw ctx ty left oldW right)) :
    D B Γ (rootMatrixResult false raw ctx ty left newW right) := by
  let p := eqn left right
  let q := programGraph raw (suc z) ![ctx,ty,left,oldW,right]
  let s := programGraph raw (suc z) ![ctx,ty,left,newW,right]
  have first : D B (p :: Γ) p := ⟨.hypothesis List.mem_cons_self⟩
  have second : D B (q :: Γ) s :=
    retapeRootReplay raw ctx ty left oldW newW right (same.map (fun h => addHyp h q))
      ⟨.hypothesis List.mem_cons_self⟩
  exact exact_ExchangeDisjunctionMap B α Γ p q p s first second accepted

theorem rootReplayWitness (w payload canonical : OTerm α)
    (seen : D B Γ (eqn w (rootWitnessTerm payload))) (same : D B Γ (eqn payload canonical)) :
    D B Γ (eqn w (rootWitnessTerm canonical)) := by
  obtain ⟨h⟩ := seen
  obtain ⟨e⟩ := exact_SelectPreparedWitnessCongruence B α Γ payload canonical same
  exact ⟨trans h e⟩

theorem retapeRootMatrixArg (M : Program 3) (arg arg' depth raw out : OTerm α)
    (same : D B Γ (eqn arg arg')) (seen : D B Γ (matrixColumnReport true M arg depth raw out)) :
    D B Γ (matrixColumnReport true M arg' depth raw out) :=
  inputsTransport (singletonMatrixValue M) (suc out) ![arg,depth,raw] ![arg',depth,raw]
    (fun i => Fin.cases same (Fin.cases ⟨refl depth⟩ (Fin.cases ⟨refl raw⟩ (fun j => Fin.elim0 j))) i) seen

#print axioms rootMatrixTapeRename
#print axioms rootMatrixModeRename
#print axioms rootMatrixResultRename
#print axioms retapeRootReplay
#print axioms acceptRootReplay
#print axioms retapeEitherRootReplay
#print axioms rootReplayWitness
#print axioms retapeRootMatrixArg

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchScopeProofV1
