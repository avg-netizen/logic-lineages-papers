module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentLabelImageTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixLabelImagesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentLabelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaPrefixScopeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxWindowOpenTargets
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSyntaxMemoWindowSoundProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

/-! Frozen target SHA-256 `9ac6ea794e157d6457cd0ca2c67fb654debd3d5c6e5472b69ce84ac3bb083a67`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentLabelImageProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn zRelabel sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralLambdaPrefixScopeProof (fiveInputsRename)
open NumberedWindowInternalAuxWindowOpenTargets (windowGraph)
open NumberedWindowInternalLiteralSyntaxMemoWindowSoundProof (windowRename windowRawTransport)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename packedBodyRename unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixLabelImagesProofV1
  (exact_OpenMatrixMarkImages exact_OpenMatrixLowerImages)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
  (markInput labelOutput markPayload lowerPayload)
open Paper16AccessibilityMilestoneSharedExchangeTransparentLabelImageTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeTransparentLabelProofV1 (exact_OpenTransparentLabelTypedRaw)
open Paper16AccessibilityMilestoneSharedExchangeTransparentLabelTargetsV1 (LabelEndpointReports)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryTape)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

attribute [local irreducible] programGraph typedStrictDualRaw
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

private theorem markWitnessRename (stamp : OTerm α) (j : α → β) :
    (rootWitnessTerm (markPayload stamp)).relabel j = rootWitnessTerm (markPayload (stamp.relabel j)) := by
  simp only [rootWitnessTerm,markPayload,rawConsRename,packedBodyRename,List.map_cons,List.map_nil,zRelabel]

private theorem lowerWitnessRename (j : α → β) :
    (rootWitnessTerm (lowerPayload : OTerm α)).relabel j = (rootWitnessTerm lowerPayload : OTerm β) := by
  simp only [rootWitnessTerm,lowerPayload,rawConsRename,zRelabel,sucRelabel]

private theorem movedSyntax (V : Program 1) (x : OTerm α) (y : OTerm β) (j : α → β)
    (Δ : List (Formula β)) (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ)
    (same : D B Δ (eqn (x.relabel j) y)) (seen : D B Γ (unary V (suc z) x)) :
    D B Δ (unary V (suc z) y) :=
  exchangeImageUnaryTape V (x.relabel j) y (suc z) same
    (by simpa only [unaryRename,sucRelabel,zRelabel] using renameInto seen j Δ keep)

private theorem movedWindow (W : Program 3) (ctx ty x : OTerm α) (y : OTerm β) (j : α → β)
    (Δ : List (Formula β)) (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ)
    (same : D B Δ (eqn (x.relabel j) y)) (seen : D B Γ (windowAt W ctx ty x)) :
    D B Δ (windowAt W (ctx.relabel j) (ty.relabel j) y) := by
  change D B Γ (windowGraph W ctx ty x) at seen
  exact windowRawTransport W (ctx.relabel j) (ty.relabel j) (x.relabel j) y same
    (by simpa only [windowRename] using renameInto seen j Δ keep)

private theorem movedReports (V : Program 1) (covered strict : Program 3) (ctx ty x y : OTerm α)
    (p q : OTerm β) (j : α → β) (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (left : D B Δ (eqn (x.relabel j) p)) (right : D B Δ (eqn (y.relabel j) q))
    (seen : LabelEndpointReports B Γ V covered strict ctx ty x y) :
    LabelEndpointReports B Δ V covered strict (ctx.relabel j) (ty.relabel j) p q :=
  ⟨movedSyntax V x p j Δ keep left seen.sourceSyntax,
    movedSyntax V y q j Δ keep right seen.targetSyntax,
    movedWindow covered ctx ty x p j Δ keep left seen.sourceCovered,
    movedWindow covered ctx ty y q j Δ keep right seen.targetCovered,
    movedWindow strict ctx ty x p j Δ keep left seen.sourceStrict,
    movedWindow strict ctx ty y q j Δ keep right seen.targetStrict⟩

private theorem imageTape (raw : Program 5) (ctx ty p q w left right : OTerm α)
    (leftEq : D B Γ (eqn left p)) (rightEq : D B Γ (eqn right q))
    (step : G B Γ raw (suc z) ![ctx,ty,p,w,q]) :
    G B Γ raw (suc z) ![ctx,ty,left,w,right] :=
  inputsTransport raw (suc z) ![ctx,ty,p,w,q] ![ctx,ty,left,w,right]
    (fun i => Fin.cases ⟨refl ctx⟩ (Fin.cases ⟨refl ty⟩ (Fin.cases (leftEq.map symm)
      (Fin.cases ⟨refl w⟩ (Fin.cases (rightEq.map symm) (fun k => Fin.elim0 k))))) i) step

theorem exact_OpenTransparentLabelMatrixRaw : OpenTransparentLabelMatrixRaw := by
  intro C s Ann Decl V rawT T U rawBase base origin leaves marks lowers M B α Γ
    arg depth ctx ty head stored stamp bs es left right covered strict leaf raw ms mt ls lt
  constructor
  · intro declared source target endpoints
    let witness := rootWitnessTerm (markPayload stamp)
    let goal := programGraph raw (suc z) ![ctx,ty,left,witness,right]
    apply exact_OpenMatrixMarkImages M B α Γ arg depth head stored stamp bs left right goal source target
    intro β j Δ mapped keep _ sameLeft sameRight
    let h := head.relabel j
    let t := stored.relabel j
    let k := stamp.relabel j
    let c := ctx.relabel j
    let d := ty.relabel j
    let p := markInput h mapped
    let q := labelOutput h t k mapped z
    let w := rootWitnessTerm (markPayload k)
    have declaredAt := renameInto declared j Δ keep
    simp only [unaryRename] at declaredAt
    have reports := movedReports V covered strict ctx ty left right p q j Δ keep
      sameLeft sameRight endpoints
    have positive : G B Δ raw (suc z) ![c,d,p,w,q] :=
      (exact_OpenTransparentLabelTypedRaw C s Ann Decl V rawT T U rawBase base origin leaves marks lowers
        B β Δ c d h t k mapped z).1 declaredAt reports
    simp only [goal,witness,programRename,sucRelabel,zRelabel,fiveInputsRename,markWitnessRename]
    exact imageTape raw c d p q w (left.relabel j) (right.relabel j) sameLeft sameRight positive
  · intro source target endpoints
    let witness : OTerm α := rootWitnessTerm lowerPayload
    let goal := programGraph raw (suc z) ![ctx,ty,left,witness,right]
    apply exact_OpenMatrixLowerImages M B α Γ arg depth head stored stamp bs es left right goal source target
    intro β j Δ mapped extras keep _ _ sameLeft sameRight
    let h := head.relabel j
    let t := stored.relabel j
    let k := stamp.relabel j
    let c := ctx.relabel j
    let d := ty.relabel j
    let p := labelOutput h t (suc k) mapped extras
    let q := labelOutput h t k mapped extras
    let w : OTerm β := rootWitnessTerm lowerPayload
    have reports := movedReports V covered strict ctx ty left right p q j Δ keep
      sameLeft sameRight endpoints
    have positive : G B Δ raw (suc z) ![c,d,p,w,q] :=
      (exact_OpenTransparentLabelTypedRaw C s Ann Decl V rawT T U rawBase base origin leaves marks lowers
        B β Δ c d h t k mapped extras).2 reports
    simp only [goal,witness,programRename,sucRelabel,zRelabel,fiveInputsRename,lowerWitnessRename]
    exact imageTape raw c d p q w (left.relabel j) (right.relabel j) sameLeft sameRight positive

#print axioms exact_OpenTransparentLabelMatrixRaw

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentLabelImageProofV1
