module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFunctionFrameMatrixTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedApplicationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildAuxWindowProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictImageRetapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Frozen target SHA-256 `d521ee7d6ec678ab93297578b9f29117eec44525085b7bb9ac77064cf38ff50f`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFunctionFrameMatrixProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans cancelSuc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (exact_OpenJoinedRawFunctionLift)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralStrictImageRetapeProof (exact_OpenStrictRetapeTypeAndRaw)
open NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof (auxiliaryRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (quadInputsRename parserRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary suc z)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm functionWitnessTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1 (matrixContextAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
  (exact_MatrixColumnReports matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedApplicationProofV1 (exact_MatrixProjectedApplication)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneRawDepthChildAuxWindowProofV1 (exact_JoinedAuxiliaryChildWindows)
open Paper16AccessibilityMilestoneSharedExchangeFunctionFrameMatrixTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageColumnTape exchangeImageUnaryTape)
open Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1 (exact_PackedEndpointCongruence)

attribute [local irreducible] programGraph

private theorem keeps {α β γ : Type} {Γ : List (Formula α)} {Δ : List (Formula β)} {Ω : List (Formula γ)}
    {j : α → β} {k : β → γ}
    (fst : ∀ p ∈ Γ, p.relabel j ∈ Δ) (snd : ∀ p ∈ Δ, p.relabel k ∈ Ω) :
    ∀ p ∈ Γ, p.relabel (k ∘ j) ∈ Ω := by
  intro p used
  simpa only [formulaRelabelComposition] using snd _ (fst p used)

set_option maxHeartbeats 590000 in
theorem exact_OpenFunctionFrameMatrixImages : OpenFunctionFrameMatrixImages := by
  intro s base T V TV baseM M C Q B α Γ input depth src dst ty parsed q r left right dom cod fn dest operand
    goal context parser shapeL shapeR parentL parentR parentQL parentQR use
  apply exact_MatrixColumnReports true M B α Γ input depth fn goal
  intro β j Δ a keep aImage
  apply exact_MatrixColumnReports true M B β Δ (input.relabel j) (depth.relabel j) (dest.relabel j)
    (goal.relabel j)
  intro γ k Ω b stay bImage
  apply exact_MatrixColumnReports true M B γ Ω ((input.relabel j).relabel k) ((depth.relabel j).relabel k)
    ((operand.relabel j).relabel k) ((goal.relabel j).relabel k)
  intro δ l Ψ fixed retain fixedImage
  let m := l ∘ k ∘ j
  let keepAll : ∀ p ∈ Γ, p.relabel m ∈ Ψ := keeps (keeps keep stay) retain
  let h := input.relabel m
  let n := depth.relabel m
  let dst' := dst.relabel m
  let ty' := ty.relabel m
  let d := dom.relabel m
  let c := cod.relabel m
  let f := fn.relabel m
  let g := dest.relabel m
  let x := operand.relabel m
  let a' := (a.relabel k).relabel l
  let b' := b.relabel l
  have aReal : D B Ψ (matrixColumnReport true M h n f a') := by
    simpa only [matrixColumnReportRename,Term.relabel_relabel,h,n,f,a',m,Function.comp_assoc] using
      renameInto aImage (l ∘ k) Ψ (keeps stay retain)
  have bReal : D B Ψ (matrixColumnReport true M h n g b') := by
    simpa only [matrixColumnReportRename,Term.relabel_relabel,h,n,g,b',m] using renameInto bImage l Ψ retain
  have fixedReal : D B Ψ (matrixColumnReport true M h n x fixed) := by
    simpa only [Term.relabel_relabel,h,n,x,m] using fixedImage
  have shapeLeft : D B Ψ (eqn (q.relabel m) (auxiliaryTerm d c f x)) := by
    simpa only [eqnRelabel,auxiliaryRename,d,c,f,x] using renameInto shapeL m Ψ keepAll
  have shapeRight : D B Ψ (eqn (r.relabel m) (auxiliaryTerm d c g x)) := by
    simpa only [eqnRelabel,auxiliaryRename,d,c,g,x] using renameInto shapeR m Ψ keepAll
  have realParentL : D B Ψ (matrixColumnReport true M h n (q.relabel m) (left.relabel m)) := by
    simpa only [matrixColumnReportRename,h,n] using renameInto parentL m Ψ keepAll
  have realParentR : D B Ψ (matrixColumnReport true M h n (r.relabel m) (right.relabel m)) := by
    simpa only [matrixColumnReportRename,h,n] using renameInto parentR m Ψ keepAll
  have literalLeft := exchangeImageColumnTape true M h n (q.relabel m) (auxiliaryTerm d c f x)
    (left.relabel m) shapeLeft realParentL
  have literalRight := exchangeImageColumnTape true M h n (r.relabel m) (auxiliaryTerm d c g x)
    (right.relabel m) shapeRight realParentR
  have printedLeft := exact_MatrixProjectedApplication M B δ Ψ h n d c f x a' fixed aReal fixedReal
  have printedRight := exact_MatrixProjectedApplication M B δ Ψ h n d c g x b' fixed bReal fixedReal
  have leftEq : D B Ψ (eqn (left.relabel m) (auxiliaryTerm d c a' fixed)) :=
    (valueUnique (singletonMatrixValue M) (suc (left.relabel m)) (suc (auxiliaryTerm d c a' fixed))
      ![h,n,auxiliaryTerm d c f x] literalLeft printedLeft).map cancelSuc
  have rightEq : D B Ψ (eqn (right.relabel m) (auxiliaryTerm d c b' fixed)) :=
    (valueUnique (singletonMatrixValue M) (suc (right.relabel m)) (suc (auxiliaryTerm d c b' fixed))
      ![h,n,auxiliaryTerm d c g x] literalRight printedRight).map cancelSuc
  have wl : D B Ψ (windowAt Q dst' ty' (left.relabel m)) := by
    simpa only [windowRename,dst',ty'] using renameInto parentQL m Ψ keepAll
  have wr : D B Ψ (windowAt Q dst' ty' (right.relabel m)) := by
    simpa only [windowRename,dst',ty'] using renameInto parentQR m Ψ keepAll
  have ql := exact_OpenStrictRetapeTypeAndRaw Q dst' ty' ty' (left.relabel m)
    (auxiliaryTerm d c a' fixed) (suc z) ⟨refl ty'⟩ leftEq wl
  have qr := exact_OpenStrictRetapeTypeAndRaw Q dst' ty' ty' (right.relabel m)
    (auxiliaryTerm d c b' fixed) (suc z) ⟨refl ty'⟩ rightEq wr
  obtain ⟨_,lQ,aQ,_,_⟩ := exact_JoinedAuxiliaryChildWindows s base T V TV baseM B δ Ψ dst' ty' d c a' fixed ql
  have rQ := (exact_JoinedAuxiliaryChildWindows s base T V TV baseM B δ Ψ dst' ty' d c b' fixed qr).2.1
  have actual := renameInto context m Ψ keepAll
  simp only [matrixContextAt,programRename,quadInputsRename,sucRelabel,zRelabel] at actual
  have parsedDst := renameInto parser m Ψ keepAll
  simp only [parserRename,sucRelabel] at parsedDst
  have finish := use δ m Ψ a' b' fixed keepAll actual parsedDst aReal bReal fixedReal leftEq rightEq lQ rQ aQ
  simpa only [m,formulaRelabelComposition,Function.comp_assoc] using finish

theorem exact_FunctionFrameImagesEqual : FunctionFrameImagesEqual := by
  intro B α Γ dom cod a b fixed left right shapeL shapeR same
  obtain ⟨mid⟩ := exact_PackedEndpointCongruence B α Γ 6 [dom,cod,a,fixed] [dom,cod,b,fixed]
    (.cons ⟨refl dom⟩ (.cons ⟨refl cod⟩ (.cons same (.cons ⟨refl fixed⟩ .nil))))
  obtain ⟨lhs⟩ := shapeL
  obtain ⟨rhs⟩ := shapeR
  exact ⟨trans lhs (trans mid (symm rhs))⟩

theorem exact_FunctionFrameImageRaw : FunctionFrameImageRaw := by
  intro s base T V TV baseM leaf other Q old Va B α Γ dst ty dom cod a cert b fixed left right
    typeEq shapeL shapeR wl wr vl vr child
  let x := auxiliaryTerm dom cod a fixed
  let y := auxiliaryTerm dom cod b fixed
  let w := functionWitnessTerm cert
  have l : D B Γ (windowAt Q dst cod x) :=
    exact_OpenStrictRetapeTypeAndRaw Q dst ty cod left x (suc z) typeEq shapeL wl
  have r : D B Γ (windowAt Q dst cod y) :=
    exact_OpenStrictRetapeTypeAndRaw Q dst ty cod right y (suc z) typeEq shapeR wr
  have hx := exchangeImageUnaryTape Va left x (suc z) shapeL vl
  have hy := exchangeImageUnaryTape Va right y (suc z) shapeR vr
  have run := exact_OpenJoinedRawFunctionLift s base T V TV baseM leaf (lambdaFallback other)
    dst dom cod a cert b fixed child l r hx hy
  apply inputsTransport old (suc z) ![dst,cod,x,w,y] ![dst,ty,left,w,right] _ run
  intro i
  exact Fin.cases ⟨refl dst⟩ (Fin.cases (typeEq.map symm) (Fin.cases (shapeL.map symm)
    (Fin.cases ⟨refl w⟩ (Fin.cases (shapeR.map symm) (fun j => Fin.elim0 j))))) i

#print axioms exact_OpenFunctionFrameMatrixImages
#print axioms exact_FunctionFrameImagesEqual
#print axioms exact_FunctionFrameImageRaw

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFunctionFrameMatrixProofV1
