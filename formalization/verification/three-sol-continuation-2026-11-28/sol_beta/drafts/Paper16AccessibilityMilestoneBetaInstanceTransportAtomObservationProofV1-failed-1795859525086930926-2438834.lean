module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportAtomObservationTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportAtomicProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoObservationsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenLowerProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveExistenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportAtomObservationProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro successorBranchElim)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalFreshProbeDispatchProgram (predOne)
open NumberedWindowInternalLiteralSingletonBoundOpenLowerProof (exact_OpenPredOneSuccessor)
open NumberedWindowInternalLiteralAtomicAddressReportProof (renameFree renameBottom)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalLiteralSingletonBoundOpenAboveExistenceProof (boundTermRename)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (WindowEndpoints)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof
  (joinedAuxiliaryWindow exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralCoveredMemoObservationsProof (exact_OpenCoveredMemoObservations)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalSparseRoundObservationTargets (closed edgeRow observed)
open Paper16AccessibilityMilestoneBetaInstanceTransportAtomicTargetsV1 (selectedSingleton)
open Paper16AccessibilityMilestoneBetaInstanceTransportAtomicProofV1 (exact_AtomicSingletonRuns)
open Paper16AccessibilityMilestoneBetaInstanceTransportCongruenceTargetsV1
  (singletonOutput functionObserver argumentObserver)
open Paper16AccessibilityMilestoneBetaInstanceTransportAtomObservationTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_KnownBetaArgumentObservation : KnownBetaArgumentObservation := by
  intro U L B α Γ fn ctx dom cod arg body r value bodyReport rawRun
  let xs : Fin 5 → OTerm α := ![fn,ctx,dom,cod,arg]
  let ys : Fin 5 → OTerm α := ![arg,ctx,dom,cod,fn]
  let swap : Fin 5 → Program 5 := ![.projection 4,.projection 1,.projection 2,.projection 3,.projection 0]
  have coordinates (i : Fin 5) : D B Γ (programGraph (swap i) (xs i) ys) :=
    Fin.cases (projectionValue 4 ys) (Fin.cases (projectionValue 1 ys)
      (Fin.cases (projectionValue 2 ys) (Fin.cases (projectionValue 3 ys)
        (Fin.cases (projectionValue 0 ys) (fun j => Fin.elim0 j))))) i
  let bodySlot : Program 5 := .composition (field 1) ![.projection 0]
  have read : D B Γ (programGraph bodySlot body xs) := by
    apply compositionValue (field 1) ![.projection 0] body xs ![fn] bodyReport
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 0 xs
  have control : D B Γ (programGraph (singletonOutput U) (suc r) xs) := by
    apply compositionValue U ![.projection 4,bodySlot] (suc r) xs ![arg,body] rawRun
    intro i
    exact Fin.cases (projectionValue 4 xs) (Fin.cases read (fun j => Fin.elim0 j)) i
  let raw : Program 5 := .composition predOne ![singletonOutput U]
  have payload : D B Γ (programGraph raw r xs) := by
    apply compositionValue predOne ![singletonOutput U] r xs ![suc r] (exact_OpenPredOneSuccessor r)
    intro i
    obtain rfl := Fin.eq_zero i
    exact control
  let calls : Fin 3 → Program 5 := ![.projection 1,.projection 3,raw]
  have inputs (i : Fin 3) : D B Γ (programGraph (calls i) ((![ctx,cod,r] : Fin 3 → OTerm α) i) xs) :=
    Fin.cases (projectionValue 1 xs)
      (Fin.cases (projectionValue 3 xs) (Fin.cases payload (fun j => Fin.elim0 j))) i
  constructor
  · intro accepted
    have seen := compositionRecover (functionObserver U L) swap value ys xs accepted coordinates
    have last := successorBranchElim (singletonOutput U) (constantZero 5) (.composition L calls)
      value r xs control seen
    exact compositionRecover L calls value xs ![ctx,cod,r] last inputs
  · intro least
    have last := compositionValue L calls value xs ![ctx,cod,r] least inputs
    have seen := successorBranchIntro (singletonOutput U) (constantZero 5) (.composition L calls)
      value r xs control last
    exact compositionValue (functionObserver U L) swap value ys xs seen coordinates

private theorem closeArgumentObservation (E : Program 4) (U : Program 2) (L : Program 3)
    (ctx dom cod fn value : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (a b : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (acceptEdge E (ctx.relabel j) (dom.relabel j) a b) →
      D B Δ (observed (argumentObserver U L) (ctx.relabel j) (dom.relabel j) (cod.relabel j)
        (fn.relabel j) a (value.relabel j)) →
      D B Δ (observed (argumentObserver U L) (ctx.relabel j) (dom.relabel j) (cod.relabel j)
        (fn.relabel j) b (value.relabel j))) :
    D B Γ (closed E (argumentObserver U L) ctx dom dom cod fn value) := by
  let j : α → α ⊕ Fin 2 := Sum.inl
  let a : OTerm (α ⊕ Fin 2) := .var (.inr 0)
  let b : OTerm (α ⊕ Fin 2) := .var (.inr 1)
  let before := acceptEdge E (ctx.relabel j) (dom.relabel j) a b ⊓
    observed (argumentObserver U L) (ctx.relabel j) (dom.relabel j) (cod.relabel j)
      (fn.relabel j) a (value.relabel j)
  let Δ := before :: Γ.map (fun p => p.relabel j)
  have row : Derivation B Δ before := Derivation.hypothesis List.mem_cons_self
  obtain ⟨after⟩ := step (α ⊕ Fin 2) j Δ a b
    (fun p h => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,h,rfl⟩))
    ⟨Derivation.conjunctionLeft row⟩ ⟨Derivation.conjunctionRight row⟩
  unfold closed
  apply ID1Completion.InternalClosedProgramsBindingProof.introduction B α 2
  exact ⟨Derivation.implicationIntroduction after⟩

private theorem joinedSyntax (s : Settings) (base : Program 2) (T V TV baseM : Program 1)
    (ctx ty arg : OTerm α)
    (held : D B Γ (NumberedWindowInternalSparsePassWindowTargets.windowAt
      (joinedAuxiliaryWindow s base T V TV baseM) ctx ty arg)) :
    D B Γ (unary (unitAuxSyntax V TV) (suc z) arg) := by
  have actual := ((exact_OpenJoinedAuxiliaryWindow s base T V TV baseM ctx ty arg).1 held).2
  obtain ⟨checked⟩ := exact_OpenCoveredMemoObservations (measuredStrictCover V TV baseM)
    s base T (unitAuxSyntax V TV) ctx ty arg actual
  exact ⟨Derivation.conjunctionRight checked⟩

private theorem retainedAtomRename {β : Type} (bottom : Bool) (ty n : OTerm α) (j : α → β) :
    (retainedAtom bottom ty n).relabel j = retainedAtom bottom (ty.relabel j) (n.relabel j) := by
  cases bottom
  · exact renameFree ty n j
  · exact renameBottom ty j

theorem exact_RetainedAtomArgumentClosed : RetainedAtomArgumentClosed := by
  intro s base T V TV baseM E H seed L ends B α Γ ctx dom cod fn n value bottom report valid
  let Valid := unitAuxSyntax V TV
  let U := selectedSingleton Valid H seed
  apply closeArgumentObservation E U L ctx dom cod fn value
  intro β j Δ a b keep edge selected
  let c := ctx.relabel j
  let t := dom.relabel j
  let u := cod.relabel j
  let f := fn.relabel j
  let size := n.relabel j
  let out := value.relabel j
  let r := retainedAtom bottom u size
  have body := renameInto report j Δ keep
  rw [unaryRename,retainedAtomRename] at body
  have checked := renameInto valid j Δ keep
  rw [unaryRename,sucRelabel,zRelabel,retainedAtomRename] at checked
  obtain ⟨left,right⟩ := ends B β Δ c t a b edge
  have validA := joinedSyntax s base T V TV baseM c t a left
  have validB := joinedSyntax s base T V TV baseM c t b right
  have run (arg : OTerm β) (validArg : D B Δ (unary Valid (suc z) arg)) :
      D B Δ (programGraph U (suc r) ![arg,r]) := by
    obtain ⟨free,bottomRun,_,_⟩ := exact_AtomicSingletonRuns Valid H seed B β Δ arg u size validArg
    cases bottom
    · exact free checked
    · exact bottomRun checked
  have prior := exact_KnownBetaArgumentObservation U L B β Δ f c t u a r r out body (run a validA)
  have next := exact_KnownBetaArgumentObservation U L B β Δ f c t u b r r out body (run b validB)
  exact next.2 (prior.1 selected)

theorem exact_BoundZeroArgumentClosed : BoundZeroArgumentClosed := by
  intro s base T V TV baseM E H seed L ends stable B α Γ ctx ty fn value report valid
  let Valid := unitAuxSyntax V TV
  let U := selectedSingleton Valid H seed
  apply closeArgumentObservation E U L ctx ty ty fn value
  intro β j Δ a b keep edge selected
  let c := ctx.relabel j
  let t := ty.relabel j
  let f := fn.relabel j
  let out := value.relabel j
  let raw := boundTerm t z
  have body := renameInto report j Δ keep
  rw [unaryRename,boundTermRename,zRelabel] at body
  have checked := renameInto valid j Δ keep
  rw [unaryRename,boundTermRename,sucRelabel,zRelabel] at checked
  obtain ⟨left,right⟩ := ends B β Δ c t a b edge
  have validA := joinedSyntax s base T V TV baseM c t a left
  have validB := joinedSyntax s base T V TV baseM c t b right
  have run (arg : OTerm β) (validArg : D B Δ (unary Valid (suc z) arg)) :
      D B Δ (programGraph U (suc arg) ![arg,raw]) :=
    (exact_AtomicSingletonRuns Valid H seed B β Δ arg t z validArg).2.2.1 checked
  have prior := exact_KnownBetaArgumentObservation U L B β Δ f c t t a raw a out body (run a validA)
  have next := exact_KnownBetaArgumentObservation U L B β Δ f c t t b raw b out body (run b validB)
  exact next.2 (stable B β Δ c t a b out edge (prior.1 selected))

#print axioms exact_KnownBetaArgumentObservation
#print axioms exact_RetainedAtomArgumentClosed
#print axioms exact_BoundZeroArgumentClosed

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportAtomObservationProofV1

