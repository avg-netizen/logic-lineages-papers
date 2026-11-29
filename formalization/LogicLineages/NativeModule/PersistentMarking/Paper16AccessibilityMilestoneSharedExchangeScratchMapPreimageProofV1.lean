module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeScratchMapPreimageTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeScratchMapPreimageScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeMatrixScratchEntryProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextScratchMemberCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeScratchMapPreimageProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction)
open ID1Completion.InternalControlGraphSupportProof (outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalListInduction (atCode atIndex constructorBody constructors premises)
open ID1Completion.InternalListInductionProof (actualOriginalListInductionAtCode)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof (headMember tailMember)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2 (matrixScratchEntry)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapCasesProofV1
  (exact_ScratchMapNilRead exact_ScratchMapConsCases)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextScratchMemberCasesProofV1 (exact_OpenScratchMemberCases)
open Paper16AccessibilityMilestoneSharedExchangeMatrixScratchEntryProofV1 (exact_MatrixScratchEntryExactly)
open Paper16AccessibilityMilestoneSharedExchangeScratchMapPreimageScopeProofV1
open Paper16AccessibilityMilestoneSharedExchangeScratchMapPreimageTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (addOne)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem nilRow (F : Program 3) (arg depth : OTerm α) :
    D B Γ (scratchMapPreimageRow F arg depth z) := by
  apply scratchMapPreimageRowIntro F arg depth z
  intro β j Δ mapped image keep
  rw [zRelabel]
  let facts := scratchMapPreimageFacts F (arg.relabel j) (depth.relabel j) z mapped image
  have initial : D B (facts :: Δ) facts := ⟨.hypothesis List.mem_cons_self⟩
  have empty := exact_ScratchMapNilRead F B β (facts :: Δ) (arg.relabel j) (depth.relabel j) mapped (andL initial)
  obtain ⟨bad⟩ := (exact_OpenScratchMemberCases B β (facts :: Δ)).1 mapped image empty (andR initial)
  exact ⟨.implicationIntroduction (.explosion bad)⟩

private theorem foundHead (F : Program 3) (arg depth source head tail image mappedHead : OTerm α)
    (cell : D B Γ (consGraph source head tail))
    (checked : D B Γ (programGraph F mappedHead ![arg,depth,head])) :
    D B Γ ((eqn mappedHead image).imp (scratchMapHasPreimage F arg depth source image)) := by
  let same := eqn mappedHead image
  let Δ := same :: Γ
  have equality : D B Δ same := ⟨.hypothesis List.mem_cons_self⟩
  have member : D B Δ (memberGraph source head) := headMember source head tail head (addOne same cell) ⟨refl head⟩
  have imageAt : D B Δ (programGraph F image ![arg,depth,head]) :=
    outputTransport F mappedHead image ![arg,depth,head] equality (addOne same checked)
  obtain ⟨done⟩ := provideScratchMapPreimage F arg depth source image head (andI member imageAt)
  exact ⟨.implicationIntroduction done⟩

private theorem foundTail (F : Program 3) (arg depth source head tail image mappedTail : OTerm α)
    (cell : D B Γ (consGraph source head tail))
    (prior : D B Γ (scratchMapPreimageRow F arg depth tail))
    (checked : D B Γ (programGraph
      (Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1.scratchMap F)
      mappedTail ![tail,arg,depth])) :
    D B Γ ((memberGraph mappedTail image).imp (scratchMapHasPreimage F arg depth source image)) := by
  let found := memberGraph mappedTail image
  let Δ := found :: Γ
  let goal := scratchMapHasPreimage F arg depth source image
  have actual : D B Δ found := ⟨.hypothesis List.mem_cons_self⟩
  have some := scratchMapPreimageRowUse F arg depth tail mappedTail image (addOne found prior)
    (andI (addOne found checked) actual)
  have done : D B Δ goal := by
    refine openScratchMapPreimage F arg depth tail image goal some ?_
    intro β j Θ picked keep reports
    have live : D B Θ (consGraph (source.relabel j) (head.relabel j) (tail.relabel j)) := by
      simpa only [consGraphRename] using renameInto (addOne found cell) j Θ keep
    have member := tailMember (source.relabel j) (head.relabel j) (tail.relabel j) picked live (andL reports)
    simp only [goal,scratchMapHasPreimageRename]
    exact provideScratchMapPreimage F (arg.relabel j) (depth.relabel j) (source.relabel j) (image.relabel j) picked
      (andI member (andR reports))
  obtain ⟨done⟩ := done
  exact ⟨.implicationIntroduction done⟩

private theorem consProof (F : Program 3) (arg depth source head tail mapped image : OTerm α)
    (cell : D B Γ (consGraph source head tail))
    (prior : D B Γ (scratchMapPreimageRow F arg depth tail))
    (reports : D B Γ (scratchMapPreimageFacts F arg depth source mapped image)) :
    D B Γ (scratchMapHasPreimage F arg depth source image) := by
  let goal := scratchMapHasPreimage F arg depth source image
  refine exact_ScratchMapConsCases F B α Γ source arg depth head tail mapped goal cell (andL reports) ?_
  intro β j Δ mappedHead mappedTail keep headCall tailCall mappedCell
  let a := arg.relabel j
  let d := depth.relabel j
  let q := source.relabel j
  let t := tail.relabel j
  let h := head.relabel j
  let out := image.relabel j
  have initial : D B Δ (consGraph q h t) := by
    simpa only [consGraphRename,q,h,t] using renameInto cell j Δ keep
  have earlier : D B Δ (scratchMapPreimageRow F a d t) := by
    simpa only [scratchMapPreimageRowRename,a,d,t] using renameInto prior j Δ keep
  have hit : D B Δ (memberGraph (mapped.relabel j) out) := by
    simpa only [graphRename,out] using renameInto (andR reports) j Δ keep
  simp only [goal,scratchMapHasPreimageRename]
  exact (exact_OpenScratchMemberCases B β Δ).2 (mapped.relabel j) mappedHead mappedTail out
    (scratchMapHasPreimage F a d q out) mappedCell hit
    (foundHead F a d q h t out mappedHead initial headCall)
    (foundTail F a d q h t out mappedTail initial earlier tailCall)

private theorem consRow (F : Program 3) (arg depth source head tail : OTerm α)
    (cell : D B Γ (consGraph source head tail))
    (prior : D B Γ (scratchMapPreimageRow F arg depth tail)) :
    D B Γ (scratchMapPreimageRow F arg depth source) := by
  apply scratchMapPreimageRowIntro F arg depth source
  intro β j Δ mapped image keep
  let a := arg.relabel j
  let d := depth.relabel j
  let q := source.relabel j
  let h := head.relabel j
  let t := tail.relabel j
  let facts := scratchMapPreimageFacts F a d q mapped image
  have input : D B (facts :: Δ) facts := ⟨.hypothesis List.mem_cons_self⟩
  have c : D B (facts :: Δ) (consGraph q h t) := by
    simpa only [consGraphRename,q,h,t] using addOne facts (renameInto cell j Δ keep)
  have earlier : D B (facts :: Δ) (scratchMapPreimageRow F a d t) := by
    simpa only [scratchMapPreimageRowRename,a,d,t] using addOne facts (renameInto prior j Δ keep)
  obtain ⟨done⟩ := consProof F a d q h t mapped image c earlier input
  exact ⟨.implicationIntroduction done⟩

private theorem constructorsAt (F : Program 3) (arg depth : OTerm α) :
    D B Γ (constructors (scratchMapPreimageInvariant F arg depth)) := by
  apply actualFiniteUniversalIntroduction B α 3 Γ (constructorBody (scratchMapPreimageInvariant F arg depth))
  let j : α → α ⊕ Fin 3 := Sum.inl
  let src : OTerm (α ⊕ Fin 3) := .var (.inr 0)
  let head : OTerm (α ⊕ Fin 3) := .var (.inr 1)
  let tail : OTerm (α ⊕ Fin 3) := .var (.inr 2)
  let c := consGraph src head tail
  let p := scratchMapPreimageRow F (arg.relabel j) (depth.relabel j) tail
  let Δ := p :: c :: Γ.map (fun f => f.relabel j)
  change D B (Γ.map (fun f => f.relabel j)) (c.imp
    ((atIndex (scratchMapPreimageInvariant F arg depth) 2).imp (atIndex (scratchMapPreimageInvariant F arg depth) 0)))
  simp only [scratchMapPreimageAtIndex]
  obtain ⟨done⟩ := consRow F (B:=B) (Γ:=Δ) (arg.relabel j) (depth.relabel j) src head tail
    ⟨.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩ ⟨.hypothesis List.mem_cons_self⟩
  exact ⟨.implicationIntroduction (.implicationIntroduction done)⟩

theorem exact_OpenScratchMapMemberPreimage : OpenScratchMapMemberPreimage := by
  intro F B α Γ arg depth source mapped image goal checked member use
  have initial : D B Γ (atCode (scratchMapPreimageInvariant F arg depth) z) := by
    rw [scratchMapPreimageAtCode]
    exact nilRow F arg depth
  have ready : D B Γ (premises (scratchMapPreimageInvariant F arg depth)) :=
    andI initial (constructorsAt F arg depth)
  have universal := actualOriginalListInductionAtCode B α Γ (scratchMapPreimageInvariant F arg depth) source ready
  rw [scratchMapPreimageAtCode] at universal
  have found := scratchMapPreimageRowUse F arg depth source mapped image universal (andI checked member)
  refine openScratchMapPreimage F arg depth source image goal found ?_
  intro β j Δ picked keep reports
  exact use β j Δ picked keep (andL reports) (andR reports)

theorem exact_OpenMatrixScratchMemberPreimage : OpenMatrixScratchMemberPreimage := by
  intro M B α Γ arg depth source mapped image goal checked member use
  refine exact_OpenScratchMapMemberPreimage (matrixScratchEntry M) B α Γ arg depth source mapped image
    goal checked member ?_
  intro β j Δ picked keep occurrence entry
  have column := (exact_MatrixScratchEntryExactly M B β Δ (arg.relabel j) (depth.relabel j) picked (image.relabel j)).1 entry
  exact use β j Δ picked keep occurrence column

#print axioms exact_OpenScratchMapMemberPreimage
#print axioms exact_OpenMatrixScratchMemberPreimage

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeScratchMapPreimageProofV1
