module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermImageStepTargetsV1

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermImageStepTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermImageFrameProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeInductionScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeRigidShapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageArgumentsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeLambdaStepProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOrdinaryStepProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNumberedStepProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeAuxiliaryStepProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverRefinedValidityCasesProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanDefinitions

/-! All original literal term and argument exchanges preserve the positive raw matrix image relation. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeInductionProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z)
open NumberedWindowInternalCoverSelectedValidityTargets (layout)
open NumberedWindowInternalCoverRefinedValidityCasesProof (exact_OpenCoverOriginalHeaderCases)
open Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1 (exact_GuardHeaders)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageTargetsV1 (rawExchangeImage)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1 (packedEndpoint)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeRigidShapeProofV1 (exact_OpenExchangeTermsRejectShape)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionScopeProofV1 (exact_ExchangeImagesInduction)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermImageStepTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeTermImageFrameProofV1
  (packedEndpointRename termImageFrameRename termImageFrameTape)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageArgumentsProofV1 (exact_ExchangeArgumentImageStep)
open Paper16AccessibilityMilestoneStructuralStackExchangeLambdaStepProofV1 (exact_ExchangeLambdaImageStep)
open Paper16AccessibilityMilestoneStructuralStackExchangeOrdinaryStepProofV1 (exact_ExchangeOrdinaryImageStep)
open Paper16AccessibilityMilestoneStructuralStackExchangeNumberedStepProofV1 (exact_ExchangeNumberedImageStep)
open Paper16AccessibilityMilestoneStructuralStackExchangeAuxiliaryStepProofV1 (exact_ExchangeAuxiliaryImageStep)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem fields2 {β : Type} (fields : List β) (len : fields.length = 2) :
    ∃ a b, fields = [a,b] := by
  cases fields with
  | nil => simp at len
  | cons a rest1 =>
    cases rest1 with
    | nil => simp at len
    | cons b rest2 =>
      cases rest2 with
      | nil => exact ⟨a,b,rfl⟩
      | cons h t => simp at len

private theorem fields4 {β : Type} (fields : List β) (len : fields.length = 4) :
    ∃ a b c d, fields = [a,b,c,d] := by
  cases fields with
  | nil => simp at len
  | cons a rest1 =>
    cases rest1 with
    | nil => simp at len
    | cons b rest2 =>
      cases rest2 with
      | nil => simp at len
      | cons c rest3 =>
        cases rest3 with
        | nil => simp at len
        | cons d rest4 =>
          cases rest4 with
          | nil => exact ⟨a,b,c,d,rfl⟩
          | cons h t => simp at len

private theorem fields5 {β : Type} (fields : List β) (len : fields.length = 5) :
    ∃ a b c d e, fields = [a,b,c,d,e] := by
  cases fields with
  | nil => simp at len
  | cons a rest1 =>
    cases rest1 with
    | nil => simp at len
    | cons b rest2 =>
      cases rest2 with
      | nil => simp at len
      | cons c rest3 =>
        cases rest3 with
        | nil => simp at len
        | cons d rest4 =>
          cases rest4 with
          | nil => simp at len
          | cons e rest5 =>
            cases rest5 with
            | nil => exact ⟨a,b,c,d,e,rfl⟩
            | cons h t => simp at len

private theorem lengthAtTag {tag arity : Nat} (hit : (tag,arity) ∈ layout) :
    arity = if tag = 5 then 5 else if tag = 6 then 4 else if tag = 3 then 1 else 2 := by
  simp only [layout,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
  rcases hit with h | h | h | h | h | h | h <;>
    obtain ⟨rfl,rfl⟩ := h <;> decide

private theorem packedStep (P : ExchangeImagePrograms) (tag tag' arity arity' : Nat)
    (input depth l r : OTerm α) (fs gs : List (OTerm α))
    (hit : (tag,arity) ∈ layout) (hit' : (tag',arity') ∈ layout)
    (len : fs.length = arity) (len' : gs.length = arity')
    (src : TermImageStepInput P B Γ input depth (packedEndpoint tag fs) (packedEndpoint tag' gs) l r) :
    D B Γ (rawExchangeImage (imageExchange P true) l r) := by
  by_cases same : tag = tag'
  · subst tag'
    by_cases active : tag ∈ [2,4,5,6]
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at active
      have lenL := len.trans (lengthAtTag hit)
      have lenR := len'.trans (lengthAtTag hit')
      rcases active with rfl | rfl | rfl | rfl
      · obtain ⟨dom,body,rfl⟩ := fields2 fs lenL
        obtain ⟨dm,bdy,rfl⟩ := fields2 gs lenR
        exact exact_ExchangeLambdaImageStep P input depth dom dm body bdy l r src
      · obtain ⟨h,args,rfl⟩ := fields2 fs lenL
        obtain ⟨k,other,rfl⟩ := fields2 gs lenR
        exact exact_ExchangeOrdinaryImageStep P input depth h k args other l r src
      · obtain ⟨h,ty,stamp,bs,es,rfl⟩ := fields5 fs lenL
        obtain ⟨k,ty',stamp',bs',es',rfl⟩ := fields5 gs lenR
        exact exact_ExchangeNumberedImageStep P input depth h ty stamp bs es k ty' stamp' bs' es' l r src
      · obtain ⟨dom,cod,fn,arg,rfl⟩ := fields4 fs lenL
        obtain ⟨dom',cod',fn',arg',rfl⟩ := fields4 gs lenR
        exact exact_ExchangeAuxiliaryImageStep P input depth dom cod fn arg dom' cod' fn' arg' l r src
    · exact (exact_OpenExchangeTermsRejectShape P.head P.declaration rawExchangeBag tag tag
        B α Γ fs gs (Or.inr active) src.source).map Derivation.explosion
  · exact (exact_OpenExchangeTermsRejectShape P.head P.declaration rawExchangeBag tag tag'
      B α Γ fs gs (Or.inl same) src.source).map Derivation.explosion

theorem exact_ExchangeTermImageStep : OpenExchangeTermImageStep := by
  intro P B α Γ input depth a b l r src
  let S := imageSyntax P true
  let goal := rawExchangeImage (imageExchange P true) l r
  have left := exact_GuardHeaders P.annotation P.type P.headSyntax (constantOne 1) B α Γ a src.leftSyntax
  apply exact_OpenCoverOriginalHeaderCases S layout B α Γ a goal src.leftSyntax left
  intro tag arity hit β j Δ fs keep len _ equal _ _
  have state := termImageFrameRename j Δ keep src
  have right := exact_GuardHeaders P.annotation P.type P.headSyntax (constantOne 1) B β Δ (b.relabel j)
    state.rightSyntax
  apply exact_OpenCoverOriginalHeaderCases S layout B β Δ (b.relabel j) (goal.relabel j) state.rightSyntax right
  intro tag' arity' hit' γ k Θ gs stay len' _ equal' _ _
  let m := k ∘ j
  have all : ∀ p ∈ Γ, p.relabel m ∈ Θ := by
    intro p hp
    exact (formulaRelabelComposition j k p) ▸ stay (p.relabel j) (keep p hp)
  let leftRaw := packedEndpoint tag (fs.map (fun f => f.relabel k))
  let rightRaw := packedEndpoint tag' gs
  have eq₁ : D B Θ (eqn (a.relabel m) leftRaw) := by
    change D B Δ (eqn (a.relabel j) (packedEndpoint tag fs)) at equal
    simpa only [eqnRelabel, packedEndpointRename, Term.relabel_relabel, leftRaw, m]
      using exchangeImageFork k Θ stay equal
  have eq₂ : D B Θ (eqn (b.relabel m) rightRaw) := by
    simpa only [rightRaw, packedEndpoint, Term.relabel_relabel, m] using equal'
  have measured := termImageFrameTape eq₁ eq₂ (termImageFrameRename m Θ all src)
  have lengthLeft : (fs.map (fun f => f.relabel k)).length = arity := by rw [List.length_map, len]
  simp only [formulaRelabelComposition, goal, exchangeImageResultRename, Term.relabel_relabel]
  exact packedStep P tag tag' arity arity' (input.relabel m) (depth.relabel m) (l.relabel m) (r.relabel m)
    _ _ hit hit' lengthLeft len' measured

theorem exact_OpenExchangeMatrixImages : OpenExchangeMatrixImages := by
  apply exact_ExchangeImagesInduction
  intro P terms B α Γ a b input depth l r earlier left right source leftRun rightRun
  cases terms
  · exact exact_ExchangeArgumentImageStep P a b input depth l r earlier left right source leftRun rightRun
  · exact exact_ExchangeTermImageStep P B α Γ input depth a b l r ⟨earlier,left,right,source,leftRun,rightRun⟩

#print axioms exact_ExchangeTermImageStep
#print axioms exact_OpenExchangeMatrixImages

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeInductionProofV1
