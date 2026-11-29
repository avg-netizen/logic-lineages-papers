module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeRawBagMeasureTargetsV3
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureFrameProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureScopeProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureArgsStepProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureLambdaStepProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureOrdinaryStepProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureNumberedStepProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureAuxStepProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeRigidShapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermImageFrameProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverRefinedValidityCasesProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Factor the simultaneous original structural measure invariant through
the independently checked literal base-bag measure supplier. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureInductionProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverSelectedValidityTargets (layout)
open NumberedWindowInternalCoverRefinedValidityCasesProof (exact_OpenCoverOriginalHeaderCases)
open Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1 (exact_GuardHeaders)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureArgsStepProofV1 (exact_ExchangeArgumentMeasureStep)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureLambdaStepProofV1 (exact_ExchangeLambdaMeasureStep)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureOrdinaryStepProofV1 (exact_ExchangeOrdinaryMeasureStep)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureNumberedStepProofV1 (exact_ExchangeNumberedMeasureStep)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureAuxStepProofV1 (exact_ExchangeAuxiliaryMeasureStep)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureFrameProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureScopeProofV2 (exact_StructuralMeasureInduction)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeRawBagMeasureTargetsV3
open Paper16AccessibilityMilestoneStructuralStackExchangeRigidShapeProofV1 (exact_OpenExchangeTermsRejectShape)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermImageFrameProofV1 (packedEndpointRename)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1 (packedEndpoint)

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

private theorem packedStep (bagInvariant : OpenRawBagMeasureInvariant) (P : ExchangeImagePrograms) (F : Program 1) (tag tag' arity arity' : Nat)
    (l r : OTerm α) (fs gs : List (OTerm α))
    (hit : (tag,arity) ∈ layout) (hit' : (tag',arity') ∈ layout)
    (len : fs.length = arity) (len' : gs.length = arity')
    (src : TermMeasureFrame P F B Γ (packedEndpoint tag fs) (packedEndpoint tag' gs) l r) :
    D B Γ (eqn l r) := by
  by_cases same : tag = tag'
  · subst tag'
    by_cases active : tag ∈ [2,4,5,6]
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at active
      have lenL := len.trans (lengthAtTag hit)
      have lenR := len'.trans (lengthAtTag hit')
      rcases active with rfl | rfl | rfl | rfl
      · obtain ⟨dom,body,rfl⟩ := fields2 fs lenL
        obtain ⟨dm,bdy,rfl⟩ := fields2 gs lenR
        exact exact_ExchangeLambdaMeasureStep P F dom dm body bdy l r src
      · obtain ⟨h,args,rfl⟩ := fields2 fs lenL
        obtain ⟨k,other,rfl⟩ := fields2 gs lenR
        exact exact_ExchangeOrdinaryMeasureStep bagInvariant P F h k args other l r src
      · obtain ⟨h,ty,stamp,bs,es,rfl⟩ := fields5 fs lenL
        obtain ⟨k,ty',stamp',bs',es',rfl⟩ := fields5 gs lenR
        exact exact_ExchangeNumberedMeasureStep bagInvariant P F h k ty ty' stamp stamp' bs bs' es es' l r src
      · obtain ⟨dom,cod,fn,arg,rfl⟩ := fields4 fs lenL
        obtain ⟨dom',cod',fn',arg',rfl⟩ := fields4 gs lenR
        exact exact_ExchangeAuxiliaryMeasureStep P F dom dom' cod cod' fn fn' arg arg' l r src
    · exact (exact_OpenExchangeTermsRejectShape P.head P.declaration rawExchangeBag tag tag
        B α Γ fs gs (Or.inr active) src.source).map Derivation.explosion
  · exact (exact_OpenExchangeTermsRejectShape P.head P.declaration rawExchangeBag tag tag'
      B α Γ fs gs (Or.inl same) src.source).map Derivation.explosion

theorem exact_ExchangeTermMeasureStep (bagInvariant : OpenRawBagMeasureInvariant)
    (P : ExchangeImagePrograms) (F : Program 1) (a b l r : OTerm α)
    (src : TermMeasureFrame P F B Γ a b l r) : D B Γ (eqn l r) := by
  let S := imageSyntax P true
  let goal := eqn l r
  have left := exact_GuardHeaders P.annotation P.type P.headSyntax (constantOne 1) B α Γ a src.leftSyntax
  apply exact_OpenCoverOriginalHeaderCases S layout B α Γ a goal src.leftSyntax left
  intro tag arity hit β j Δ fs keep len _ equal _ _
  have state := termMeasureFrameRename j Δ keep src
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
  have measured := termMeasureFrameTape eq₁ eq₂ (termMeasureFrameRename m Θ all src)
  have lengthLeft : (fs.map (fun f => f.relabel k)).length = arity := by rw [List.length_map, len]
  simp only [formulaRelabelComposition, goal, eqnRelabel, Term.relabel_relabel]
  exact packedStep bagInvariant P F tag tag' arity arity' (l.relabel m) (r.relabel m)
    _ _ hit hit' lengthLeft len' measured

theorem exact_StructuralMeasureFromBag (bagInvariant : OpenRawBagMeasureInvariant) : OpenStructuralRawMeasure := by
  apply exact_StructuralMeasureInduction
  intro P F terms B α Γ a b l r earlier left right source ml mr
  cases terms
  · exact exact_ExchangeArgumentMeasureStep P F a b l r earlier left right source ml mr
  · exact exact_ExchangeTermMeasureStep bagInvariant P F a b l r ⟨earlier,left,right,source,ml,mr⟩

#print axioms exact_ExchangeTermMeasureStep
#print axioms exact_StructuralMeasureFromBag

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureInductionProofV1
