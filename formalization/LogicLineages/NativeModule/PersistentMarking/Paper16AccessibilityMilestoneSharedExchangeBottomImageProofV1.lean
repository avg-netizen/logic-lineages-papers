module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBottomImageTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBottomImageReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentBottomProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentBottomReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSyntaxMemoWindowSoundProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTapeProof

/-! Frozen target SHA-256 `375bebe33895a96c64ed2b6f9e3ff908d17f59e3a5ba372f49dfff2dd0962f73`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBottomImageProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm cancelSuc)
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
open Paper16AccessibilityMilestoneSharedExchangeBottomImageTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeTransparentBottomProofV1 (exact_OpenTransparentBottomTypedRaw)
open Paper16AccessibilityMilestoneSharedExchangeTransparentBottomReadProofV1 (exact_OpenFreeMatrixImageDistinctFromBottom)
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

theorem exact_OpenFreeBottomMatrixReplay : OpenFreeBottomMatrixReplay := by
  intro S K C s F Decl TV HV rawT T cv tv i rawBase base H Q L Qc origin leaves
    V Ann U M covered strict leaf raw wrapped atSeven
    B α Γ dom name depth ctx ty q payload r left right arg inserted valid annotation held src dst dstAnn ends
  let r₀ := bottomTerm ty
  let w : OTerm α := rootWitnessTerm bottomPayload
  obtain ⟨target,apart⟩ :=
    exact_OpenWrappedBottomLeafRead V Ann U origin leaves atSeven B α Γ q payload r ty annotation held
  have strictImage : D B Γ (eqn left r₀).not :=
    exact_OpenFreeMatrixImageDistinctFromBottom F Decl TV HV B α Γ dom name depth q left ty
      inserted valid src apart
  have retained := sameBottomImage M arg depth r right ty target dst
  have reports := moveTarget V covered strict ctx ty left right r₀ retained ends
  have original : G B Γ raw (suc z) ![ctx,ty,left,w,r₀] :=
    exact_OpenTransparentBottomTypedRaw C s F Decl V rawT T U rawBase base origin leaves
      (exact_LexicalInstanceHeaders F Decl TV HV) atSeven B α Γ ctx ty left dstAnn strictImage reports
  have installed : G B Γ wrapped (suc z) ![ctx,ty,left,w,r₀] :=
    exact_ExtIntroOtherRoot S K C cv tv i Q L H Qc raw B α Γ ctx ty left w r₀ 7 bottomPayload [] (by decide)
      original (rootReports left bottomPayload r₀).2 ⟨refl _⟩
  exact retapeTarget wrapped ctx ty left w r₀ right (retained.map symm) installed

#print axioms exact_OpenFreeBottomMatrixReplay

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBottomImageProofV1
