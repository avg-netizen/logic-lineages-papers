module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFrameLeastTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFullFrameProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFilteredLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackDroppedFrameProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackImageLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLeastObservationProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFrameProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackObservationEdgeProofV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Frozen target SHA-256 `386b76189b1b20d0a3db389bac59c3122ab021bf9ea4a30083c5cb5b75edad69`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFrameLeastProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralEnrichedEdgeReversalProof (edgeRename)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename rawConsRename)
open NumberedWindowInternalSparseRoundObservationTargets (closed observed)
open Paper16AccessibilityMilestoneBetaInstanceTransportFilteredLeastProofV1 (exact_FilteredLeastProjection)
open Paper16AccessibilityMilestoneSharedExchangeFrameLeastTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeFullFrameProofV1 (exact_OpenLexicalFrameImageEdge)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackDroppedFrameProofV1 (exact_LexicalStackFrameIntro)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1 (exact_JoinedStructuralLeastLaws)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackImageLeastProofV1
  (exact_FilteredMemoLeastPreserves exact_FrameImageLeastTransfer)
open Paper16AccessibilityMilestoneStructuralStackLeastObservationProofV2 (exact_PackedCommonLeastObservation)
open Paper16AccessibilityMilestoneStructuralStackLeastObservationTargetsV2 (frameImageObservation)
open Paper16AccessibilityMilestoneStructuralStackMatrixFrameProofV2 (exact_StackMatrixFrameRaw)
open Paper16AccessibilityMilestoneStructuralStackMatrixFrameTargetsV2 (stackMatrixFrameSeed)
open Paper16AccessibilityMilestoneStructuralStackObservationEdgeProofV2
  (exact_OpenObservationEdgeClosure exact_FrameImageObservationRead)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem frameTermRename {β : Type} (src dst bare : OTerm α) (j : α → β) :
    (frameTerm src dst bare).relabel j = frameTerm (src.relabel j) (dst.relabel j) (bare.relabel j) := by
  simp only [frameTerm,rawConsRename,zRelabel]

private theorem observationRename {β : Type} (O : Program 5)
    (ctx dst ty env raw value : OTerm α) (j : α → β) :
    (observed O ctx dst ty env raw value).relabel j =
      observed O (ctx.relabel j) (dst.relabel j) (ty.relabel j) (env.relabel j)
        (raw.relabel j) (value.relabel j) := by
  unfold observed
  rw [programRename]
  congr 1
  funext k
  exact Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun n => Fin.elim0 n))))) k

private theorem transferObserved (E : Program 4) (L : Program 3) (seed : Program 2)
    (stable : Preserves E L) (ctx dst ty env a b x y value : OTerm α)
    (left : G B Γ seed x ![env,a]) (right : G B Γ seed y ![env,b])
    (move : D B Γ (eqn x y ⊔ acceptEdge E dst ty x y))
    (old : D B Γ (observed (frameImageObservation L seed) ctx dst ty env a value)) :
    D B Γ (observed (frameImageObservation L seed) ctx dst ty env b value) := by
  let equal := eqn x y
  let edge := acceptEdge E dst ty x y
  let goal := observed (frameImageObservation L seed) ctx dst ty env b value
  have inBranch (p : Formula α)
      (fact : D B (p :: Γ) equal ∨ D B (p :: Γ) edge) : D B (p :: Γ) goal := by
    have retain (φ : Formula α) (member : φ ∈ Γ) : φ ∈ p :: Γ := List.mem_cons_of_mem _ member
    exact exact_FrameImageLeastTransfer E L seed B α (p :: Γ) stable ctx dst ty env a b x y value
      (exchangeImageKeep _ retain left) (exchangeImageKeep _ retain right) fact
      (exchangeImageKeep _ retain old)
  obtain ⟨split⟩ := move
  obtain ⟨whenEqual⟩ := inBranch equal (Or.inl ⟨.hypothesis List.mem_cons_self⟩)
  obtain ⟨whenEdge⟩ := inBranch edge (Or.inr ⟨.hypothesis List.mem_cons_self⟩)
  exact ⟨disjunctionElimination split (.implicationIntroduction whenEqual) (.implicationIntroduction whenEdge)⟩

set_option maxHeartbeats 850000 in
theorem exact_OpenCommonFrameLeast : OpenCommonFrameLeast := by
  intro S K F Decl DA R TV HV fallback s Pl Tg base V Va H Pex X baseM C Q Base E L cv i
    decl headers B α Γ bare src dst ty a b left right chosen result parsed checked parse oldA oldB
    first second selected
  let seed := stackMatrixFrameSeed H
  let O := frameImageObservation L seed
  obtain ⟨reverse,_,stable,selectedReport⟩ := exact_JoinedStructuralLeastLaws s Pex base Tg V TV fallback
  have filtered := exact_FilteredMemoLeastPreserves C Base s reverse stable selectedReport
  have source := (exact_StackMatrixFrameRaw H B α Γ bare a left).mpr first
  have target := (exact_StackMatrixFrameRaw H B α Γ bare b right).mpr second
  have origin := (exact_FrameImageObservationRead L seed B α Γ src dst ty bare a left (suc result) source).mpr
    selected
  have sourceClass := exact_FilteredLeastProjection C Base s B α Γ src ty a chosen oldA
  have targetClass := exact_FilteredLeastProjection C Base s B α Γ src ty b chosen oldB
  have observerClosed (β : Type) (j : α → β) (Δ : List (Formula β)) (value : OTerm β)
      (keep : ∀ φ ∈ Γ, φ.relabel j ∈ Δ) :
      D B Δ (closed E O (src.relabel j) (ty.relabel j) (dst.relabel j) (ty.relabel j)
        (bare.relabel j) value) := by
    apply exact_OpenObservationEdgeClosure E O B β Δ (src.relabel j) (ty.relabel j) (dst.relabel j)
      (ty.relabel j) (bare.relabel j) value
    intro γ k Θ q r stay edge held
    let c := (src.relabel j).relabel k
    let t := (ty.relabel j).relabel k
    let d := (dst.relabel j).relabel k
    let e := (bare.relabel j).relabel k
    let v := value.relabel k
    let goal := observed O c d t e r v
    let jk := k ∘ j
    have retain (φ : Formula α) (member : φ ∈ Γ) : φ.relabel jk ∈ Θ :=
      (formulaRelabelComposition j k φ) ▸ stay _ (keep φ member)
    apply programCases seed ![e,q] goal
    intro η l Ξ x step mx
    rw [binaryInputsRename] at mx
    have kept := exchangeImageFork l Ξ step edge
    have report := exchangeImageFork l Ξ step held
    simp only [edgeRename] at kept
    simp only [observationRename] at report
    apply programCases seed ![e.relabel l,r.relabel l] (goal.relabel l)
    intro ζ m Ω y next my
    let join := m ∘ l
    let full := join ∘ jk
    have all (φ : Formula α) (member : φ ∈ Γ) : φ.relabel full ∈ Ω := by
      simp only [full,join,← formulaRelabelComposition]
      exact next _ (step _ (retain φ member))
    have typedFrame := exchangeImageFork full Ω all checked
    have parsedCtx := exchangeImageFork full Ω all parse
    change D B Ω ((parserGraph (suc parsed) dst).relabel full) at parsedCtx
    simp only [exchangeImageUnaryRename,programRename,inputsRename,sucRelabel,zRelabel,
      frameTermRename] at typedFrame
    simp only [parserGraph,programRename,inputsRename,sucRelabel] at parsedCtx
    have oldEdge := exchangeImageFork m Ω next kept
    have leftMapped := exchangeImageFork m Ω next mx
    have oldReport := exchangeImageFork m Ω next report
    simp only [edgeRename] at oldEdge
    simp only [programRename,binaryInputsRename] at leftMapped
    simp only [observationRename] at oldReport
    simp only [binaryInputsRename] at my
    rw [formulaRelabelComposition,observationRename]
    let env := (e.relabel l).relabel m
    let sourceCtx := (c.relabel l).relabel m
    let destCtx := (d.relabel l).relabel m
    let type := (t.relabel l).relabel m
    let a' := (q.relabel l).relabel m
    let b' := (r.relabel l).relabel m
    have typedFrame' : G B Ω (checkedFrame i) (suc z) ![frameTerm sourceCtx destCtx env] := by
      simpa only [sourceCtx,destCtx,env,e,c,d,full,join,jk,Term.relabel_relabel] using typedFrame
    have parse' : D B Ω (parserGraph (suc (parsed.relabel full)) destCtx) := by
      simpa only [parserGraph,destCtx,d,full,join,jk,Term.relabel_relabel] using parsedCtx
    have tape := exact_LexicalStackFrameIntro i B ζ Ω env sourceCtx destCtx typedFrame'
    have left' := (exact_StackMatrixFrameRaw H B ζ Ω env a' (x.relabel m)).mp leftMapped
    have right' := (exact_StackMatrixFrameRaw H B ζ Ω env b' y).mp my
    have edgeImage := exact_OpenLexicalFrameImageEdge S K F Decl DA R TV HV fallback decl headers B ζ Ω
      env z sourceCtx destCtx type a' b' (x.relabel m) y (parsed.relabel full)
      tape parse' oldEdge left' right'
    have transferred := transferObserved E L seed filtered sourceCtx destCtx type env a' b' (x.relabel m) y
      ((v.relabel l).relabel m) leftMapped my edgeImage oldReport
    simpa only [goal,sourceCtx,destCtx,type,env,a',b',Term.relabel_relabel] using transferred
  have propagated := exact_PackedCommonLeastObservation C E s O B α Γ
    src ty dst ty bare a b chosen (suc result) observerClosed origin sourceClass targetClass
  exact (exact_FrameImageObservationRead L seed B α Γ src dst ty bare b right (suc result) target).mp propagated

#print axioms exact_OpenCommonFrameLeast

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFrameLeastProofV1
