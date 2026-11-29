module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralBetaTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootLeafTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleClosedFrontTargetsV1

/-! The actual wrapped FAbs raw call exposes its checked literal front and
installed beta report on the same raw tape and arbitrary original body. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFAbsRawTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1 (matrixBetaAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenTargetsV1 (fAbsLambdaTerm)


open NumberedWindowScalarAlgorithm (Settings)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (labelFrontLeaf)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)

def OpenWrappedFAbsLeaf : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (C : Program 3) (s : Settings) (Va Ann : Program 1) (H : Program 2)
    (leaves : Nat → Program 3) (rawBase base : Program 2) (rawT V T : Program 1)
    (window : Program 3) (Qr : ConstructorPrograms),
    let front := fAbsClosedFrontLeaf Va (labelFrontLeaf leaves)
    let leaf := withBetaLeaf Va (matrixBetaAt Va H) (headFrontLeaf front)
    let old := typedStrictDualRaw C s leaf Ann rawBase base rawT V T
    A.raw = constructorExt S K C A.contextGuard A.typeGuard A.scalar window A.least
      (chosenH A.probes W) Qr old →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty q w r : OTerm α),
    let payload := rawCons (numeral 5) (packedBody [])
    D B Γ (programGraph A.raw (suc z) ![ctx,ty,q,w,r]) →
    D B Γ (eqn w (rootWitnessTerm payload)) →
    D B Γ (bit (front 5) ![q,payload,r])

def OpenWrappedFAbsBeta : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (C : Program 3) (s : Settings) (Va Ann : Program 1) (H : Program 2)
    (leaves : Nat → Program 3) (rawBase base : Program 2) (rawT V T : Program 1)
    (window : Program 3) (Qr : ConstructorPrograms),
    let front := fAbsClosedFrontLeaf Va (labelFrontLeaf leaves)
    let leaf := withBetaLeaf Va (matrixBetaAt Va H) (headFrontLeaf front)
    let old := typedStrictDualRaw C s leaf Ann rawBase base rawT V T
    A.raw = constructorExt S K C A.contextGuard A.typeGuard A.scalar window A.least
      (chosenH A.probes W) Qr old →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty f dom cod label bs extras w r arg : OTerm α) (goal : Formula α),
    let q := numberedTerm f (rawCons dom cod) (suc label) bs extras
    let payload := rawCons (numeral 5) (packedBody [])
    D B Γ (zeroShiftRaw q) → D B Γ (unary Va (suc z) arg) →
    D B Γ (programGraph A.raw (suc z) ![ctx,ty,q,w,r]) →
    D B Γ (eqn w (rootWitnessTerm payload)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (shiftBase lambdaExtras old inserted joined extraRaw : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (eqn (r.relabel j) (fAbsLambdaTerm (f.relabel j) (dom.relabel j) (cod.relabel j)
        (label.relabel j) shiftBase lambdaExtras)) →
      D B Δ (parserGraph (suc old) (extras.relabel j)) →
      D B Δ (consGraph inserted (arg.relabel j) z) →
      D B Δ (appendGraph joined old inserted) → D B Δ (parserGraph (suc joined) extraRaw) →
      D B Δ (programGraph (matrixBetaAt Va H)
        (suc (numberedTerm (f.relabel j) (cod.relabel j) (label.relabel j) (bs.relabel j) extraRaw))
        ![arg.relabel j,numberedTerm (f.relabel j) (cod.relabel j) (label.relabel j) shiftBase lambdaExtras]) →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFAbsRawTargetsV2
