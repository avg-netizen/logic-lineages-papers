module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxObserversTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePackedNonAuxObserversProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeRigidShapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermImageFrameProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverRefinedValidityCasesProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Obtain all actual guards in the same object scope for an arbitrary open
raw nonauxiliary exchange, by eliminating its original constructor headers.
Frozen target SHA-256 `8ec6c9af05a8f37e07a8cef3602da9038795321bc73d8681d4d2f6803e0ae320`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxObserversProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm sucNeZeroApply)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel)
open NumberedWindowInternalCoverRefinedValidityCasesProof (exact_OpenCoverOriginalHeaderCases)
open NumberedWindowInternalCoverSelectedValidityTargets (header headerAt layout)
open NumberedWindowInternalLiteralRoundObserverTargets (observe)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1 (exact_GuardHeaders)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxObserversTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangePackedNonAuxObserversProofV1
  (exact_OpenPackedNonAuxObserverReports)
open Paper16AccessibilityMilestoneStructuralStackExchangeRigidShapeProofV1 (exact_OpenExchangeTermsRejectShape)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermImageFrameProofV1 (packedEndpointRename)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1 (packedEndpoint)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem moveObservers (ctx ty a b q r : OTerm α)
    (left : D B Γ (eqn a q)) (right : D B Γ (eqn b r))
    (observed : CommonChildGuardReports B Γ ctx ty a b) : CommonChildGuardReports B Γ ctx ty q r := by
  intro O member
  obtain ⟨v,av,bv⟩ := observed O member
  have move (x y : OTerm α) (same : D B Γ (eqn x y)) (h : D B Γ (observe O ctx ty x v)) :
      D B Γ (observe O ctx ty y v) := by
    apply inputsTransport O v ![ctx,ty,x] ![ctx,ty,y] _ h
    intro i
    exact Fin.cases ⟨refl ctx⟩
      (Fin.cases ⟨refl ty⟩ (Fin.cases same (fun j => Fin.elim0 j))) i
  exact ⟨v,move a q left av,move b r right bv⟩

private theorem packedCase (P : ExchangeImagePrograms) (ctx ty a b : OTerm α)
    (tag tag' arity : Nat) (fs gs : List (OTerm α)) (goal : Formula α)
    (hit : (tag,arity) ∈ layout)
    (left : D B Γ (eqn a (packedEndpoint tag fs)))
    (right : D B Γ (eqn b (packedEndpoint tag' gs)))
    (held : G B Γ (imageExchange P true) (suc z) ![a,b])
    (shape : D B Γ (unary termShape z a))
    (literal : D B Γ (headerAt tag arity a))
    (consume : CommonChildGuardReports B Γ ctx ty a b → D B Γ goal) : D B Γ goal := by
  have packed := exchangeImagePairTape (imageExchange P true) a b
    (packedEndpoint tag fs) (packedEndpoint tag' gs) (suc z) left right held
  by_cases same : tag = tag'
  · subst tag'
    by_cases active : tag ∈ [2,4,5]
    · have reports := exact_OpenPackedNonAuxObserverReports tag B α Γ ctx ty fs gs active
      exact consume (moveObservers ctx ty (packedEndpoint tag fs) (packedEndpoint tag gs) a b
        (left.map symm) (right.map symm) reports)
    · by_cases aux : tag = 6
      · subst tag
        have aritySix : arity = 4 := by simpa [layout] using hit
        subst arity
        have pos : D B Γ (unary termShape (suc z) a) := literal
        obtain ⟨bad⟩ := valueUnique termShape (suc z) z ![a] pos shape
        exact ⟨.explosion (sucNeZeroApply bad)⟩
      · have inactive : tag ∉ [2,4,5,6] := by
          intro possible
          simp only [List.mem_cons,List.not_mem_nil,or_false] at possible active
          rcases possible with choice | choice | choice | choice
          · exact active (Or.inl choice)
          · exact active (Or.inr (Or.inl choice))
          · exact active (Or.inr (Or.inr choice))
          · exact aux choice
        exact (exact_OpenExchangeTermsRejectShape P.head P.declaration rawExchangeBag tag tag
          B α Γ fs gs (Or.inr inactive) packed).map Derivation.explosion
  · exact (exact_OpenExchangeTermsRejectShape P.head P.declaration rawExchangeBag tag tag'
      B α Γ fs gs (Or.inl same) packed).map Derivation.explosion

theorem exact_OpenStructuralNonAuxObserverCases : OpenStructuralNonAuxObserverCases := by
  intro P B α Γ ctx ty a b goal leftSyntax rightSyntax noAux held use
  let S := imageSyntax P true
  have left := exact_GuardHeaders P.annotation P.type P.headSyntax (constantOne 1) B α Γ a leftSyntax
  apply exact_OpenCoverOriginalHeaderCases S layout B α Γ a goal leftSyntax left
  intro tag arity hit β j Δ fs keep _ _ eqL literal _
  have sourceSyntax := exchangeImageFork j Δ keep rightSyntax
  simp only [exchangeImageUnaryRename,sucRelabel,zRelabel] at sourceSyntax
  have right := exact_GuardHeaders P.annotation P.type P.headSyntax (constantOne 1) B β Δ (b.relabel j) sourceSyntax
  apply exact_OpenCoverOriginalHeaderCases S layout B β Δ (b.relabel j) (goal.relabel j) sourceSyntax right
  intro tag' arity' hit' γ k Θ gs stay _ _ eqR _ _
  let m := k ∘ j
  have all : ∀ p ∈ Γ, p.relabel m ∈ Θ := by
    intro p hp
    exact (formulaRelabelComposition j k p) ▸ stay (p.relabel j) (keep p hp)
  let leftFields := fs.map (fun f => f.relabel k)
  have leftEq : D B Θ (eqn (a.relabel m) (packedEndpoint tag leftFields)) := by
    change D B Δ (eqn (a.relabel j) (packedEndpoint tag fs)) at eqL
    simpa only [eqnRelabel,packedEndpointRename,Term.relabel_relabel,leftFields,m]
      using exchangeImageFork k Θ stay eqL
  have rightEq : D B Θ (eqn (b.relabel m) (packedEndpoint tag' gs)) := by
    simpa only [packedEndpoint,Term.relabel_relabel,m] using eqR
  have edge := exchangeImageFork m Θ all held
  simp only [exchangeImageGraphRename,sucRelabel,zRelabel] at edge
  have plain := exchangeImageFork m Θ all noAux
  simp only [exchangeImageUnaryRename,zRelabel] at plain
  have hdr : D B Θ (headerAt tag arity (a.relabel m)) := by
    change D B Δ (unary (header tag arity) (suc z) (a.relabel j)) at literal
    simpa only [headerAt,exchangeImageUnaryRename,sucRelabel,zRelabel,Term.relabel_relabel,m]
      using exchangeImageFork k Θ stay literal
  rw [formulaRelabelComposition]
  exact packedCase P (ctx.relabel m) (ty.relabel m) (a.relabel m) (b.relabel m)
    tag tag' arity leftFields gs (goal.relabel m) hit leftEq rightEq edge plain hdr (use γ m Θ all)

#print axioms exact_OpenStructuralNonAuxObserverCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxObserversProofV1
