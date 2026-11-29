module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBottomMatrixCasesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBottomImageReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentBottomProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSyntaxMemoWindowSoundProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTapeProof

/-! Frozen target SHA-256 `4c10cc3f88b85bcef698b74330035677a5e1c199825e9d04651b54021f7dae9a`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBottomMatrixCasesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans cancelSuc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralAtomicRawShapeProof (bottomTerm)
open NumberedWindowInternalLiteralSyntaxMemoWindowSoundProof (windowRawTransport)
open NumberedWindowInternalSparseRawRunRootTapeProof (rootReports)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1 (exact_LexicalInstanceHeaders)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
  (lexicalInstanceSyntax lexicalInstanceShift lexicalInstanceProgram)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsProofV1 (exact_MatrixRetainedAtoms)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneCommonTupleBottomFrontTargetsV3 (bottomPayload)
open Paper16AccessibilityMilestoneConstructorStepExtProofV1 (exact_ExtIntroOtherRoot)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneSharedExchangeBottomImageReadProofV1 (exact_OpenWrappedBottomLeafRead)
open Paper16AccessibilityMilestoneSharedExchangeBottomMatrixCasesTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeTransparentBottomProofV1 (exact_OpenTransparentBottomTypedRaw)
open Paper16AccessibilityMilestoneSharedExchangeTransparentLabelTargetsV1 (LabelEndpointReports)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryTape exchangeImageColumnTape)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

attribute [local irreducible] programGraph constructorExt lexicalInstanceSyntax lexicalInstanceProgram
  lexicalInstanceShift
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem sameBottomImage (M : Program 3) (arg depth raw out ty : OTerm α)
    (target : D B Γ (eqn raw (bottomTerm ty)))
    (accepted : D B Γ (matrixColumnReport true M arg depth raw out)) :
    D B Γ (eqn out (bottomTerm ty)) := by
  let r := bottomTerm ty
  have hold := exchangeImageColumnTape true M arg depth raw r out target accepted
  have fixed := (exact_MatrixRetainedAtoms M B α Γ arg depth ty).2
  exact (valueUnique (singletonMatrixValue M) (suc out) (suc r) ![arg,depth,r] hold fixed).map cancelSuc

private theorem moveTarget (V : Program 1) (covered strict : Program 3) (ctx ty left right dst : OTerm α)
    (same : D B Γ (eqn right dst))
    (seen : LabelEndpointReports B Γ V covered strict ctx ty left right) :
    LabelEndpointReports B Γ V covered strict ctx ty left dst :=
  ⟨seen.sourceSyntax,exchangeImageUnaryTape V right dst (suc z) same seen.targetSyntax,
    seen.sourceCovered,windowRawTransport covered ctx ty right dst same seen.targetCovered,
    seen.sourceStrict,windowRawTransport strict ctx ty right dst same seen.targetStrict⟩

private theorem retapeTarget (G₀ : Program 5) (ctx ty left w raw right : OTerm α)
    (same : D B Γ (eqn raw right)) (accepted : G B Γ G₀ (suc z) ![ctx,ty,left,w,raw]) :
    G B Γ G₀ (suc z) ![ctx,ty,left,w,right] :=
  inputsTransport G₀ (suc z) ![ctx,ty,left,w,raw] ![ctx,ty,left,w,right]
    (fun i => Fin.cases ⟨refl ctx⟩ (Fin.cases ⟨refl ty⟩ (Fin.cases ⟨refl left⟩
      (Fin.cases ⟨refl w⟩ (Fin.cases same (fun k => Fin.elim0 k))))) i) accepted

open ID1Completion.InternalQuotientComparisonProof (orLeft orRight)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (byCases addOne)

private theorem weakenEndpoints (V : Program 1) (covered strict : Program 3) (ctx ty q r : OTerm α)
    (extra : Formula α) (report : LabelEndpointReports B Γ V covered strict ctx ty q r) :
    LabelEndpointReports B (extra :: Γ) V covered strict ctx ty q r :=
  ⟨addOne extra report.sourceSyntax,addOne extra report.targetSyntax,
    addOne extra report.sourceCovered,addOne extra report.targetCovered,addOne extra report.sourceStrict,addOne extra report.targetStrict⟩

theorem exact_OpenBottomMatrixReplayOrSame : OpenBottomMatrixReplayOrSame := by
  intro S K C s F Decl TV HV rawT T cv tv i rawBase base H Q L Qc origin leaves
    V Ann U M covered strict leaf raw wrapped atSeven
    B α Γ arg depth ctx ty q payload r left right srcAnn held dst dstAnn ends
  let r₀ := bottomTerm ty
  let w : OTerm α := rootWitnessTerm bottomPayload
  let test := eqn left r₀
  let goal := eqn left right ⊔ programGraph wrapped (suc z) ![ctx,ty,left,w,right]
  obtain ⟨target,_⟩ := exact_OpenWrappedBottomLeafRead V Ann U origin leaves atSeven B α Γ q payload r ty srcAnn held
  have retained := sameBottomImage M arg depth r right ty target dst
  apply byCases test goal
  · obtain ⟨same⟩ := addOne test retained
    exact ⟨orLeft (trans (Derivation.hypothesis List.mem_cons_self) (symm same))⟩
  · let Δ := test.not :: Γ
    have apart : D B Δ (eqn left r₀).not := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have same : D B Δ (eqn right r₀) := addOne test.not retained
    have reports := moveTarget V covered strict ctx ty left right r₀ same
      (weakenEndpoints V covered strict ctx ty left right test.not ends)
    have original : G B Δ raw (suc z) ![ctx,ty,left,w,r₀] :=
      exact_OpenTransparentBottomTypedRaw C s F Decl V rawT T U rawBase base origin leaves
        (exact_LexicalInstanceHeaders F Decl TV HV) atSeven B α Δ ctx ty left (addOne test.not dstAnn) apart reports
    have installed : G B Δ wrapped (suc z) ![ctx,ty,left,w,r₀] :=
      exact_ExtIntroOtherRoot S K C cv tv i Q L H Qc raw B α Δ ctx ty left w r₀ 7 bottomPayload [] (by decide)
        original (rootReports left bottomPayload r₀).2 ⟨refl _⟩
    exact (retapeTarget wrapped ctx ty left w r₀ right (same.map symm) installed).map orRight

#print axioms exact_OpenBottomMatrixReplayOrSame

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBottomMatrixCasesProofV1
