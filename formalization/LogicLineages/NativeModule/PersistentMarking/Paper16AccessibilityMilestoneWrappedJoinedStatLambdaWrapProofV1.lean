module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof

/-! Frozen target SHA-256 5ccee7a7194d972bbd06c512252b4914260821d58156e6dd8ba21ff813298d03. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (programRename projectionValue valueUnique emptyRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalRawListRecursion (recGraph consStep)
open ID1Completion.InternalRawListRecursionProof (actualOriginalListRecursionZero actualOriginalListRecursionCons)
open ID1Completion.InternalRawListRecursionSyntaxProof (consStepInstance)
open ID1Completion.InternalRecursionClosureLogicProof (closedApply)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb eqn z)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (consTermRename)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem statLambdaWrapRename {β : Type} (out binders body : OTerm α) (j : α → β) :
    (statLambdaWrapGraph out binders body).relabel j =
      statLambdaWrapGraph (out.relabel j) (binders.relabel j) (body.relabel j) := by
  rw [statLambdaWrapGraph,statLambdaWrapGraph,recGraph,recGraph,programRename]
  simp only [consTermRename,emptyRename]

private theorem stepValue (d inner body : OTerm α) :
    D B Γ (programGraph statLambdaWrapStep (rawLambdaTerm d inner)
      (Fin.cons d (Fin.cons inner (Fin.cons body Fin.elim0)))) := by
  let xs : Fin 3 → OTerm α := Fin.cons d (Fin.cons inner (Fin.cons body Fin.elim0))
  let first : Program 3 := .projection 0
  let second : Program 3 := .projection 1
  have readD : D B Γ (programGraph first d xs) := projectionValue 0 xs
  have readInner : D B Γ (programGraph second inner xs) := projectionValue 1 xs
  have empty : D B Γ (programGraph (constantZero 3) z xs) := constantZeroValue xs
  have tail := consOfGraph second (constantZero 3) inner z xs readInner empty
  have bodyFields := consOfGraph first (consOf second (constantZero 3)) d (rawCons inner z) xs readD tail
  exact consOfGraph (literal 3 2) (consOf first (consOf second (constantZero 3)))
    (numeral 2) (rawCons d (rawCons inner z)) xs (literalGraph 2 xs) bodyFields

theorem exact_StatLambdaWrapRows : StatLambdaWrapRows := by
  intro B α Γ
  constructor
  · intro body
    obtain ⟨report⟩ := actualOriginalListRecursionZero B 1 (.projection 0) statLambdaWrapStep α body
      (Fin.cons body Fin.elim0)
    exact closedApply ⟨Derivation.conjunctionRight report⟩ (projectionValue 0 (Fin.cons body Fin.elim0))
  · intro binders d tail body inner cell child
    let params : Fin 1 → OTerm α := Fin.cons body Fin.elim0
    let parent := rawLambdaTerm d inner
    obtain ⟨report⟩ := closedApply
      (actualOriginalListRecursionCons B 1 (.projection 0) statLambdaWrapStep α binders d tail parent params) cell
    obtain ⟨atChild⟩ := child
    obtain ⟨atStep⟩ := stepValue (B := B) (Γ := Γ) d inner body
    have pair : D B Γ (consStep (.projection 0) statLambdaWrapStep parent d tail params) := by
      apply Nonempty.intro
      apply Derivation.existentialIntroduction (emb inner)
      rw [consStepInstance]
      exact Derivation.conjunctionIntroduction atChild atStep
    exact ⟨Derivation.implicationElimination (Derivation.conjunctionRight report) pair.some⟩

theorem exact_OpenStatLambdaWrapCons : OpenStatLambdaWrapCons := by
  intro B α Γ binders d tail body out goal cell held use
  apply programCases statLambdaWrap (Fin.cons tail (Fin.cons body Fin.elim0)) goal
  intro β j Δ inner keep child
  have orig := renameInto held j Δ keep
  rw [statLambdaWrapRename] at orig
  have list := renameInto cell j Δ keep
  rw [consGraphRename] at list
  have wrapped : D B Δ (statLambdaWrapGraph inner (tail.relabel j) (body.relabel j)) := by
    simpa only [statLambdaWrapGraph,statLambdaWrap,recGraph,consTermRename,emptyRename] using child
  obtain ⟨_,cons⟩ := exact_StatLambdaWrapRows B β Δ
  have emitted := cons (binders.relabel j) (d.relabel j) (tail.relabel j) (body.relabel j) inner list wrapped
  have same := valueUnique statLambdaWrap (out.relabel j) (rawLambdaTerm (d.relabel j) inner)
    (Fin.cons (binders.relabel j) (Fin.cons (body.relabel j) Fin.elim0)) orig emitted
  exact use β j Δ inner keep wrapped same

#print axioms exact_StatLambdaWrapRows
#print axioms exact_OpenStatLambdaWrapCons

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
