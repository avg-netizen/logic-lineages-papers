module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeRigidShapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLexicalShapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverRefinedValidityCasesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

/-! Frozen target SHA-256 `7dbbfb34f27318bb84b80ff22e930ab44f1b48fb1075abe5e1982f7f3607ab97`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverLambdaLexicalShapeProof (actualLambdaLexicalShape)
open NumberedWindowInternalCoverRefinedValidityCasesProof (exact_OpenCoverOriginalHeaderCases)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open NumberedWindowInternalCoverSelectedValidityTargets (layout)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneSharedExchangeBoundProofV1 (exact_OpenStructuralMemoNonAuxExchange)
open Paper16AccessibilityMilestoneSharedExchangeLambdaTargetsV1
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1 (exact_GuardLambda)
open Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1 (exact_GuardHeaders)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoProofV1 (exact_OpenExchangeColumnGuards)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeRigidShapeProofV1 (exact_OpenExchangeTermsRejectShape)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsProofV1 (exact_OpenExchangeTermParts)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1 (packedEndpoint)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem lambdaChildSyntax (P : ExchangeImagePrograms) (dom child : OTerm α)
    (parent : D B Γ (unary (imageSyntax P true) (suc z) (lambdaTerm dom child))) :
    D B Γ (unary (imageSyntax P true) (suc z) child) := by
  apply programCases P.annotation ![child] _
  intro β j Δ value retain ann
  simp only [inputsRename] at ann
  rw [exchangeImageUnaryRename,sucRelabel,zRelabel]
  have known := exchangeImageFork j Δ retain parent
  simp only [exchangeImageUnaryRename,sucRelabel,zRelabel,lambdaRename] at known
  obtain ⟨fields⟩ :=
    (exact_GuardLambda P.annotation P.type P.headSyntax (constantOne 1)
      B β Δ (dom.relabel j) (child.relabel j) value ann).mp known
  exact ⟨Derivation.conjunctionRight (Derivation.conjunctionRight fields)⟩

set_option maxHeartbeats 600000 in
theorem exact_OpenStructuralMemoLambdaExchange : OpenStructuralMemoLambdaExchange := by
  intro s P base T V TV baseM B α Γ ctx ty dom child target goal X Base accepted use
  let q := lambdaTerm dom child
  let S := imageSyntax P true
  have shape := actualLambdaLexicalShape (body := B) (Γ := Γ) dom child
  have edge := exact_OpenStructuralMemoNonAuxExchange s P base T V TV baseM B α Γ ctx ty q target
    shape.auxZero accepted
  obtain ⟨syntaxQ,syntaxR,projected⟩ :=
    (exact_OpenExchangeColumnGuards true S P.head P.declaration rawExchangeBag B α Γ q target).mp edge
  have headers := exact_GuardHeaders P.annotation P.type P.headSyntax (constantOne 1)
    B α Γ target syntaxR
  apply exact_OpenCoverOriginalHeaderCases S layout B α Γ target goal syntaxR headers
  intro tag arity hit β j Δ fields retain size _ rightEq _ rightSyntax
  let d := dom.relabel j
  let c := child.relabel j
  let r := target.relabel j
  have seen := exchangeImageFork j Δ retain projected
  simp only [q,exchangeImageGraphRename,sucRelabel,zRelabel,lambdaRename] at seen
  have packed := exchangeImagePairTape (imageExchange P true) (lambdaTerm d c) r
    (packedEndpoint 2 [d,c]) (packedEndpoint tag fields) (suc z) ⟨refl _⟩ rightEq seen
  by_cases same : 2 = tag
  · subst tag
    have count : arity = 2 := by simpa [layout] using hit
    have fieldsCount := size.trans count
    rcases fields with _ | ⟨binder,_ | ⟨rhs,_ | ⟨extra,tail⟩⟩⟩ <;> simp at fieldsCount
    obtain ⟨parts⟩ := (exact_OpenExchangeTermParts P.head P.declaration rawExchangeBag 2 2
      B β Δ [d,c] [binder,rhs] (by decide) rfl rfl).mp packed
    have leftSyntax := exchangeImageFork j Δ retain syntaxQ
    simp only [q,exchangeImageUnaryRename,sucRelabel,zRelabel,lambdaRename] at leftSyntax
    have syntaxBodyL := lambdaChildSyntax P d c leftSyntax
    have syntaxBodyR := lambdaChildSyntax P binder rhs
      (exchangeImageUnaryTape S r (lambdaTerm binder rhs) (suc z) rightEq rightSyntax)
    have children : G B Δ X (suc z) ![c,rhs] :=
      (exact_OpenExchangeColumnGuards true S P.head P.declaration rawExchangeBag B β Δ c rhs).mpr
        ⟨syntaxBodyL,syntaxBodyR,⟨Derivation.conjunctionRight parts⟩⟩
    exact use β j Δ binder rhs retain rightEq ⟨Derivation.conjunctionLeft parts⟩ children
  · exact (exact_OpenExchangeTermsRejectShape P.head P.declaration rawExchangeBag 2 tag
      B β Δ [d,c] fields (Or.inl same) packed).map Derivation.explosion

#print axioms exact_OpenStructuralMemoLambdaExchange

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaProofV1
