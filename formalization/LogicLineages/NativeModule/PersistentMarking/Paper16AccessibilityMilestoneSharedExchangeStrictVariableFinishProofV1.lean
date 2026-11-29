module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictVariableFinishTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictLambdaChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRawPositiveReportedProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaInvariantSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaPrefixScopeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginalFirstHopCoreProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Frozen target SHA-256 `0c47f3ffeb59ef76faacc35f5783c76bf984db02d4e04ed6d30d94de945bea6a`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictVariableFinishProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralAtomicAddressReportProof (renameAddress)
open NumberedWindowInternalLiteralLambdaPrefixScopeProof (fiveInputsRename)
open NumberedWindowInternalOriginalFirstHopCoreProof (exact_OriginalLiteralAddressReport)
open NumberedWindowInternalSparseAddressPositiveOpenBindingProof (addressReportRename)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename quadInputsRename parserRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1 (matrixContextAt)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneLambdaInvariantSyntaxV2 (betaTargetRename)
open Paper16AccessibilityMilestoneSharedExchangeRawPositiveReportedProofV1 (exact_OpenActualRawPositiveReported)
open Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchTargetsV1 (RootMatrixTape)
open Paper16AccessibilityMilestoneSharedExchangeStrictLambdaChildProofV1 (exact_OpenStrictFreeArgument)
open Paper16AccessibilityMilestoneSharedExchangeStrictVariableFinishTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

attribute [local irreducible] programGraph

theorem renameStrictZeroTape {B : Positive (Fin 1)} {α β : Type}
    {Γ : List (Formula α)} {Δ : List (Formula β)}
    {Va : Program 1} {Q M : Program 3} {raw : Program 5}
    {arg src ctx ty a child b left right : OTerm α}
    (held : RootMatrixTape B Γ Va Q M raw arg z src ctx ty a child b left right)
    (j : α → β) (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) :
    RootMatrixTape B Δ Va Q M raw (arg.relabel j) z (src.relabel j) (ctx.relabel j)
      (ty.relabel j) (a.relabel j) (child.relabel j) (b.relabel j) (left.relabel j) (right.relabel j) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [unaryRename,sucRelabel,zRelabel] using renameInto held.argument j Δ keep
  · simpa only [programRename,fiveInputsRename,sucRelabel,zRelabel] using renameInto held.source j Δ keep
  · simpa only [windowRename] using renameInto held.sourceWindow j Δ keep
  · simpa only [matrixColumnReportRename,zRelabel] using renameInto held.leftColumn j Δ keep
  · simpa only [matrixColumnReportRename,zRelabel] using renameInto held.rightColumn j Δ keep
  · simpa only [windowRename] using renameInto held.leftWindow j Δ keep
  · simpa only [windowRename] using renameInto held.rightWindow j Δ keep

theorem exact_OpenStrictVariableFinish : OpenStrictVariableFinish := by
  intro S K W A bt c Va Q M C B replay α Γ y u w src ctx param ty arg a inner b left right before after parsed goal w'
    heldContext parsedContext free argAddress fromAddress gc gt scalar tape fromLeast toLeast beta use
  apply exact_OpenStrictFreeArgument B α Γ u ctx param arg goal free argAddress
  intro β j Δ keep strict
  have contextRenamed := renameInto heldContext j Δ keep
  simp only [matrixContextAt,programRename,quadInputsRename,sucRelabel,zRelabel] at contextRenamed
  have parserRenamed := renameInto parsedContext j Δ keep
  simp only [parserRename,sucRelabel] at parserRenamed
  apply replay β Δ (arg.relabel j) (src.relabel j) (ctx.relabel j) (ty.relabel j)
    (a.relabel j) (inner.relabel j) (b.relabel j) (left.relabel j) (right.relabel j)
    (parsed.relabel j) (goal.relabel j) contextRenamed parserRenamed strict (renameStrictZeroTape tape j keep)
  intro γ k Ω fresh retain raw
  let m := k ∘ j
  let cx := ctx.relabel m
  let t := ty.relabel m
  let l := left.relabel m
  let r := right.relabel m
  let h := before.relabel m
  let q := after.relabel m
  let w₂ := addressTerm cx t q
  have keepBoth : ∀ f ∈ Γ, f.relabel m ∈ Ω := by
    intro f hf
    simpa only [formulaRelabelComposition,m] using retain (f.relabel j) (keep f hf)
  have holder : D B Ω (addressReport (w.relabel m) cx t h) := by
    simpa only [addressReportRename,cx,t,h] using renameInto fromAddress m Ω keepBoth
  have context : D B Ω (unary A.contextGuard (suc z) cx) := by
    simpa only [unaryRename,sucRelabel,zRelabel,cx] using renameInto gc m Ω keepBoth
  have type : D B Ω (unary A.typeGuard (suc z) t) := by
    simpa only [unaryRename,sucRelabel,zRelabel,t] using renameInto gt m Ω keepBoth
  have target : D B Ω (unary A.scalar (suc z) w₂) := by
    simpa only [unaryRename,sucRelabel,zRelabel,renameAddress,w',w₂,cx,t,q] using
      renameInto scalar m Ω keepBoth
  have first : G B Ω A.least (suc h) ![cx,t,l] := by
    simpa only [programRename,tripleInputsRename,sucRelabel,h,cx,t,l] using
      renameInto fromLeast m Ω keepBoth
  have last : G B Ω A.least (suc q) ![cx,t,r] := by
    simpa only [programRename,tripleInputsRename,sucRelabel,q,cx,t,r] using
      renameInto toLeast m Ω keepBoth
  have realStep := exact_OpenActualRawPositiveReported S K W A c γ Ω
    (w.relabel m) w₂ cx t l fresh r h q holder (exact_OriginalLiteralAddressReport cx t q)
    context type (by simpa only [Term.relabel_relabel,m,cx,t,l,r] using raw) first last target
  have edge' : D B Ω (ID1Completion.InternalAccessibilityRules.edge A.presentation false c (w.relabel m) (w'.relabel m)) := by
    simpa only [w',renameAddress,w₂,cx,t,q] using realStep
  have found := renameInto beta m Ω keepBoth
  rw [betaTargetRename] at found
  simpa only [m,formulaRelabelComposition] using use γ m Ω keepBoth found edge'

#print axioms renameStrictZeroTape
#print axioms exact_OpenStrictVariableFinish

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictVariableFinishProofV1
