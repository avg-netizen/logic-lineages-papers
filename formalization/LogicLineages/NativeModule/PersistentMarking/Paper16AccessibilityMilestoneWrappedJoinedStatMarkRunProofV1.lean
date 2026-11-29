module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Frozen target SHA-256 b40e6393c3a6c3d5ce7d87f9e3d30e878543725f04fa1ab4fc71d10458b59bb3. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases programCompositionCases compositionRecover oneTuple)
open ID1Completion.InternalControlGraphSupportProof (programRename projectionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodec (consCode headCode tailCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (eitherReport)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted either)
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomTargetsV2 (statAtomicOrdinary statAtomicNumbered)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1 (statMarkPair)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelTargetsV1 (onStatPair statPeelPair statPeelIterate)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem keepTwo {β γ : Type} {Δ : List (Formula β)} {Ω : List (Formula γ)}
    {j : α → β} {k : β → γ} (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (stay : ∀ f ∈ Δ, f.relabel k ∈ Ω) : ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Ω := by
  intro f h
  simpa only [formulaRelabelComposition] using stay _ (keep f h)

private theorem consTape {T : Type} (a b : T) :
    (Fin.cons a (Fin.cons b Fin.elim0) : Fin 2 → T) = ![a,b] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

set_option maxHeartbeats 670000 in
theorem exact_OpenStatMarkPairRun : OpenStatMarkPairRun := by
  intro Decl B α Γ q r goal accepted use
  let atom := either (statAtomicOrdinary Decl) statAtomicNumbered
  let finish := onStatPair atom
  apply programCases consCode ![q,r] goal
  intro β j Δ initial keep startRun
  rw [binaryInputsRename] at startRun
  have initialCell : D B Δ (consGraph initial (q.relabel j) (r.relabel j)) :=
    by simpa only [consGraph,consTape] using startRun
  have pair := renameInto accepted j Δ keep
  simp only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel] at pair
  apply programCompositionCases finish ![statPeelPair] (suc z) ![q.relabel j,r.relabel j]
    (goal.relabel j) pair
  intro γ k values Ω stay test readout
  let seen := values 0
  rw [← oneTuple values,sucRelabel,zRelabel] at test
  let u := (q.relabel j).relabel k
  let v := (r.relabel j).relabel k
  let first := initial.relabel k
  let xs : Fin 2 → OTerm γ := ![u,v]
  have ranPeel := readout 0
  rw [binaryInputsRename] at ranPeel
  have carried := renameInto initialCell k Ω stay
  rw [consGraphRename] at carried
  have made : D B Ω (programGraph consCode first xs) := by
    simpa only [consGraph,consTape,xs,u,v,first] using carried
  have walk : D B Ω (programGraph statPeelIterate seen ![u,first]) := by
    apply compositionRecover statPeelIterate ![.projection 0,consCode] seen xs ![u,first] ranPeel
    intro i
    rw [← consTape (.projection 0 : Program 2) consCode, ← consTape u first]
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun n => Fin.elim0 n) k) i
    · exact projectionValue 0 xs
    · change D B Ω (programGraph consCode first xs)
      exact made
  apply programCompositionCases atom ![headCode,tailCode] (suc z) ![seen] ((goal.relabel j).relabel k) test
  intro δ m outputs Ξ retain hit selects
  let ren := m ∘ (k ∘ j)
  let a := outputs 0
  let b := outputs 1
  have endpoints : outputs = ![a,b] := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun n => Fin.elim0 n)) i
  rw [sucRelabel,zRelabel,endpoints] at hit
  have hd := selects 0
  have tl := selects 1
  rw [inputsRename] at hd tl
  have before := renameInto carried m Ξ retain
  rw [consGraphRename] at before
  have actual := renameInto walk m Ξ retain
  simp only [programRename,binaryInputsRename] at actual
  have terminal : D B Ξ (statTerminalPair Decl a b) :=
    eitherReport (statAtomicOrdinary Decl) statAtomicNumbered a b hit
  have out := use δ ren Ξ (first.relabel m) (seen.relabel m) a b (keepTwo (keepTwo keep stay) retain)
    (by simpa only [ren,first,Term.relabel_relabel] using before)
    (by simpa only [ren,u,Term.relabel_relabel] using actual) hd tl terminal
  simpa only [ren,formulaRelabelComposition] using out

#print axioms exact_OpenStatMarkPairRun

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunProofV1
