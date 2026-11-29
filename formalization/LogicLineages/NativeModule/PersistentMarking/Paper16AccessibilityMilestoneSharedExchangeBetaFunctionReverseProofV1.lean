module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaFunctionReverseTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportObserverProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaFunctionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackObservationEdgeProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralEnrichedEdgeReversalProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnMembersProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedDualMemoProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoStageProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRoundObservationSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! The original forward least path identifies the actual unselected
observer report by functionality at its canonical endpoint.
Frozen target SHA-256 `4c381d9baac692ad7b0f47b838b66ecb19f5c44161524d4110783f3dcbaa18ff`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaFunctionReverseProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralEnrichedEdgeReversalProof (CanReverse edgeRename)
open NumberedWindowInternalLiteralLeastOnMembersProof (leastOnRename)
open NumberedWindowInternalLiteralTypedDualMemoProof (exact_OpenDualContextMemoReverse)
open NumberedWindowInternalLiteralTypedMemoStageProof (typedMemoStage)
open NumberedWindowInternalSparseAddressPositiveOpenBindingProof (addressReportRename)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (oneRename)
open NumberedWindowInternalSparseRoundObservationSyntaxProof (applyEdge observedRename)
open NumberedWindowInternalSparseRoundObservationTargets (observed source)
open Paper16AccessibilityMilestoneBetaInstanceTransportObserverProofV1 (exact_ParametricLeastObservation)
open Paper16AccessibilityMilestoneSharedExchangeBetaFunctionProofV1
  (exact_OpenGuardedLambdaBetaClosure exact_OpenGuardedLambdaBetaClass)
open Paper16AccessibilityMilestoneSharedExchangeBetaFunctionTargetsV1
  (LambdaBetaArgument guardedLambdaBetaObserver)
open Paper16AccessibilityMilestoneSharedExchangeBetaFunctionReverseTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1 (exact_JoinedStructuralLeastLaws)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackObservationEdgeProofV2 (exact_OpenObservationEdgeClosure)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem renameArgument {β : Type} {i Va : Program 1} {Q : Program 3}
    {ctx parsed dom address arg : OTerm α}
    (held : LambdaBetaArgument i Va Q B Γ ctx parsed dom address arg)
    (j : α → β) (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) :
    LambdaBetaArgument i Va Q B Δ (ctx.relabel j) (parsed.relabel j) (dom.relabel j)
      (address.relabel j) (arg.relabel j) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [parserGraph,programRename,inputsRename,sucRelabel] using
      renameInto held.context j Δ keep
  · simpa only [programRename,oneRename,sucRelabel,zRelabel] using renameInto held.scalar j Δ keep
  · simpa only [addressReportRename] using renameInto held.fields j Δ keep
  · simpa only [programRename,oneRename] using renameInto held.raw j Δ keep
  · simpa only [programRename,oneRename,sucRelabel,zRelabel] using renameInto held.rawSyntax j Δ keep
  · simpa only [windowRename] using renameInto held.typed j Δ keep

private theorem tapeRename {β : Type} (f ctx dom cod arg : OTerm α) (j : α → β) :
    (fun k : Fin 5 => ((![f,ctx,dom,cod,arg] : Fin 5 → OTerm α) k).relabel j) =
      ![f.relabel j,ctx.relabel j,dom.relabel j,cod.relabel j,arg.relabel j] := by
  funext k
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (fun i => Fin.elim0 i))))) k

theorem exact_OpenGuardedLambdaBetaZeroClosure : OpenGuardedLambdaBetaZeroClosure := by
  intro S K F Decl DA R TV HV fallback s Pl Tg base V Va H Pex X baseM C Q Base E L cv i U
    decl headers B α Γ ctx parsed dom cod address arg cert
  let M := guardedLambdaBetaObserver U L
  obtain ⟨reverseBase,_,_,_⟩ := exact_JoinedStructuralLeastLaws s Pex base Tg V TV fallback
  have reverse : CanReverse E := exact_OpenDualContextMemoReverse Base (typedMemoStage Base) reverseBase
  apply exact_OpenObservationEdgeClosure E M B α Γ ctx (rawCons dom cod) dom cod arg z
  intro β j Δ f g keep edge old
  let c := ctx.relabel j
  let d := dom.relabel j
  let e := cod.relabel j
  let p := parsed.relabel j
  let addr := address.relabel j
  let value := arg.relabel j
  let goal := observed M c d e value g z
  have facts := renameArgument cert j Δ keep
  simp only [rawConsRename] at edge
  simp only [zRelabel] at old ⊢
  apply optionGraphCases M ![g,c,d,e,value] goal
  · intro γ k Ω stay zeroRun
    change D B Ω ((observed M c d e value g z).relabel k)
    rw [observedRename,zRelabel]
    rw [tapeRename] at zeroRun
    exact zeroRun
  · intro γ k Ω witness stay positive
    let c' := c.relabel k
    let d' := d.relabel k
    let e' := e.relabel k
    let p' := p.relabel k
    let addr' := addr.relabel k
    let value' := value.relabel k
    let f' := f.relabel k
    let g' := g.relabel k
    have facts' := renameArgument facts k Ω stay
    have forward := renameInto edge k Ω stay
    have zeroSource := renameInto old k Ω stay
    simp only [edgeRename,rawConsRename] at forward
    simp only [observedRename,zRelabel] at zeroSource
    rw [tapeRename] at positive
    have backwards := reverse B γ Ω c' (rawCons d' e') f' g' forward
    have stable := exact_OpenGuardedLambdaBetaClosure S K F Decl DA R TV HV fallback
      decl headers B γ Ω c' p' d' e' addr' value' witness facts'
    obtain ⟨arc⟩ := backwards
    obtain ⟨right⟩ := positive
    have positiveSource := applyEdge (E := E) (M := M) c' (rawCons d' e') d' e' value'
      (suc witness) g' f' stable arc right
    obtain ⟨bad⟩ := valueUnique M (suc witness) z ![f',c',d',e',value'] positiveSource zeroSource
    exact ⟨.explosion (sucNeZeroApply bad)⟩

theorem exact_OpenGuardedLambdaBetaReverseClass : OpenGuardedLambdaBetaReverseClass := by
  intro S K F Decl DA R TV HV fallback s Pl Tg base V Va H Pex X baseM C Q Base E L cv i U
    decl headers B α Γ ctx parsed dom cod address arg f canon selected cert least canonical
  let M := guardedLambdaBetaObserver U L
  let goal := observed M ctx dom cod arg f (suc selected)
  apply optionGraphCases M ![f,ctx,dom,cod,arg] goal
  · intro β j Δ keep atZero
    let c := ctx.relabel j
    let d := dom.relabel j
    let e := cod.relabel j
    let p := parsed.relabel j
    let addr := address.relabel j
    let a := arg.relabel j
    let origin := f.relabel j
    let choose := canon.relabel j
    let out := selected.relabel j
    have facts := renameArgument cert j Δ keep
    have path := renameInto least j Δ keep
    have known := renameInto canonical j Δ keep
    simp only [leastOnRename,rawConsRename] at path
    simp only [observedRename,sucRelabel] at known
    rw [tapeRename] at atZero
    have stable := exact_OpenGuardedLambdaBetaZeroClosure S K F Decl DA R TV HV fallback
      decl headers B β Δ c p d e addr a facts
    have start : D B Δ (source E M c (rawCons d e) d e a origin z) := by
      obtain ⟨rule⟩ := stable
      obtain ⟨seen⟩ := atZero
      exact ⟨.conjunctionIntroduction rule seen⟩
    have propagated := exact_ParametricLeastObservation C E s M B β Δ c (rawCons d e)
      d e a origin choose z start path
    obtain ⟨bad⟩ := valueUnique M (suc out) z ![choose,c,d,e,a] known propagated
    exact ⟨.explosion (sucNeZeroApply bad)⟩
  · intro β j Δ witness keep atWitness
    let c := ctx.relabel j
    let d := dom.relabel j
    let e := cod.relabel j
    let p := parsed.relabel j
    let addr := address.relabel j
    let a := arg.relabel j
    let origin := f.relabel j
    let choose := canon.relabel j
    let out := selected.relabel j
    have facts := renameArgument cert j Δ keep
    have path := renameInto least j Δ keep
    have known := renameInto canonical j Δ keep
    simp only [leastOnRename,rawConsRename] at path
    simp only [observedRename,sucRelabel] at known
    rw [tapeRename] at atWitness
    have moved := exact_OpenGuardedLambdaBetaClass S K F Decl DA R TV HV fallback
      decl headers B β Δ c p d e addr a origin choose witness facts atWitness path
    have same := valueUnique M (suc witness) (suc out) ![choose,c,d,e,a] moved known
    change D B Δ ((observed M ctx dom cod arg f (suc selected)).relabel j)
    rw [observedRename,sucRelabel]
    exact outputTransport M (suc witness) (suc out) ![origin,c,d,e,a] same atWitness

#print axioms exact_OpenGuardedLambdaBetaZeroClosure
#print axioms exact_OpenGuardedLambdaBetaReverseClass

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaFunctionReverseProofV1
