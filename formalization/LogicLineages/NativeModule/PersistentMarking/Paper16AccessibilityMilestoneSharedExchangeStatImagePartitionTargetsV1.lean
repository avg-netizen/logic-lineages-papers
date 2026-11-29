module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixPartitionTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatParentMatrixTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTypedOperandsTargetsV1

/-! The physical old Stat partition determines the actual matrix image
partition and the typed original image constructor arguments. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatImagePartitionTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
  (typedTermPrograms typedArgsPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2 (matrixScratchEntry)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFreshWindow)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markInput labelOutput)
open Paper16AccessibilityMilestoneSharedExchangeStatMatrixPartitionTargetsV1 (StatPartitionMapReports)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1 (PhysicalStatBagReads PhysicalStatBags)
open Paper16AccessibilityMilestoneWrappedJoinedStatMappedBagsTargetsV2 (StatMappedPermutations)

def OpenStatTypedParentArgsAtEquations : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (F Decl DA R TV HV fallback : Program 1),
    let s := fixed S K
    let baseM := namedMeasureBase (actualTermMeasure fallback)
    let Q := lexicalFreshWindow s F Decl DA R TV HV baseM
    let Pl := typedTermPrograms s F Decl DA R TV HV
    let Pa := typedArgsPrograms s F Decl DA R TV HV
    let V := zeroShiftSyntax Pl.syntaxGuard TV
    HeaderedSyntaxLeaf V →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty q r f stored stamp base extras g args : OTerm α) (goal : Formula α),
      D B Γ (windowAt Q ctx ty q) → D B Γ (windowAt Q ctx ty r) →
      D B Γ (eqn q (labelOutput f stored (suc stamp) base extras)) →
      D B Γ (eqn r (markInput g args)) →
      (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (baseTypes argsTypes : OTerm β),
        (∀ p ∈ Γ, p.relabel j ∈ Δ) →
        D B Δ (lexicalReport Pa (ctx.relabel j) (base.relabel j) baseTypes) →
        D B Δ (lexicalReport Pa (ctx.relabel j) (args.relabel j) argsTypes) →
        D B Δ (goal.relabel j)) → D B Γ goal

def OpenStatImageTypedPartition : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (F Decl DA R TV HV fallback : Program 1),
    let s := fixed S K
    let baseM := namedMeasureBase (actualTermMeasure fallback)
    let Q := lexicalFreshWindow s F Decl DA R TV HV baseM
    let Pl := typedTermPrograms s F Decl DA R TV HV
    let Pa := typedArgsPrograms s F Decl DA R TV HV
    let V := zeroShiftSyntax Pl.syntaxGuard TV
    HeaderedSyntaxLeaf V →
    ∀ (M : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (arg depth srcCtx dstCtx ty q r left right f stored stamp base extras g args
        kept removed added src dst ks rs ads joinedSource joinedTarget : OTerm α) (goal : Formula α),
      D B Γ (windowAt Q srcCtx ty q) → D B Γ (windowAt Q srcCtx ty r) →
      D B Γ (windowAt Q dstCtx ty left) → D B Γ (windowAt Q dstCtx ty right) →
      D B Γ (eqn q (labelOutput f stored (suc stamp) base extras)) →
      D B Γ (eqn r (markInput g args)) →
      D B Γ (matrixColumnReport true M arg depth q left) →
      D B Γ (matrixColumnReport true M arg depth r right) →
      PhysicalStatBagReads B Γ base args kept removed added src dst ks rs ads joinedSource joinedTarget →
      PhysicalStatBags B Γ src dst rs joinedSource joinedTarget →
      (∀ (β : Type) (j : α → β) (Δ : List (Formula β))
          (mappedBase mappedExtras mappedArgs baseTypes argsTypes : OTerm β) (img : Fin 7 → OTerm β),
        (∀ p ∈ Γ, p.relabel j ∈ Δ) →
        D B Δ (eqn (left.relabel j) (labelOutput (f.relabel j) (stored.relabel j) (suc (stamp.relabel j))
          mappedBase mappedExtras)) →
        D B Δ (eqn (right.relabel j) (markInput (g.relabel j) mappedArgs)) →
        D B Δ (lexicalReport Pa (dstCtx.relabel j) mappedBase baseTypes) →
        D B Δ (lexicalReport Pa (dstCtx.relabel j) mappedArgs argsTypes) →
        D B Δ (parserGraph (suc (img 0)) mappedBase) →
        D B Δ (parserGraph (suc (img 1)) mappedArgs) →
        StatPartitionMapReports (matrixScratchEntry M) B Δ (arg.relabel j) (depth.relabel j)
          ![src.relabel j,dst.relabel j,ks.relabel j,rs.relabel j,ads.relabel j,
            joinedSource.relabel j,joinedTarget.relabel j] img →
        StatMappedPermutations B Δ (img 0) (img 1) (img 2) (img 3) (img 4) (img 5) (img 6) →
        D B Δ (ltF z (img 3)) →
        D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatImagePartitionTargetsV1
