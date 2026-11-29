module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedMarkReadTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootPayloadProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedMarkReadProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptance (conjunction constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralRootPayloadProof (exact_OpenLiteralRootPayload)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelope (field nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody rawConsRename packedBodyRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot sameSlot)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markInput labelOutput)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryTape)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedMarkReadTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_OpenMarkFrontLeafReport : OpenMarkFrontLeafReport := by
  intro leaves B α Γ q payload r selected
  let xs : Fin 3 → OTerm α := ![q,payload,r]
  have active : D B Γ (bit (conjunction (leaves 0) markChecks) xs) := by
    simpa [labelFrontLeaf,xs] using selected
  have opened := conjunctionRecover (leaves 0) markChecks xs active
  have s := conjunctionRecover markSource _ xs (andR opened)
  have t := conjunctionRecover numberedTarget _ xs (andR s)
  have h := conjunctionRecover (sameSlot 0) _ xs (andR t)
  have b := conjunctionRecover markBase _ xs (andR h)
  have e := conjunctionRecover markLabel markExtras xs (andR b)
  exact ⟨andL s,andL t,andL h,andL b,andL e,andR e⟩

private theorem onTapeRecover (p : Program 1) (slot : Fin 3) (out : OTerm α)
    (xs : Fin 3 → OTerm α) (seen : D B Γ (programGraph (onRaw p slot) out xs)) :
    D B Γ (unary p out (xs slot)) := by
  apply compositionRecover p (fun _ : Fin 1 => .projection slot) out xs ![xs slot] seen
  intro i
  obtain rfl := Fin.eq_zero i
  exact projectionValue slot xs

private theorem openShape (tag arity : Nat) (q : OTerm α) (goal : Formula α)
    (shape : D B Γ (unary (header tag arity) (suc z) q))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (fs : List (OTerm β)),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      fs.length = arity →
      D B Δ (eqn (q.relabel j) (rawCons (numeral tag) (packedBody fs))) →
      D B Δ (goal.relabel j)) :
    D B Γ goal := by
  let xs : Fin 3 → OTerm α := ![z,q,z]
  have hit : D B Γ (programGraph (guard tag arity) (suc z) xs) := by
    apply compositionValue (nodeGood (literal 1 tag) arity) ![.projection 1] (suc z) xs ![q] shape
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 xs
  apply exact_OpenLiteralRootPayload tag arity z q z goal hit
  intro β j Δ fs keep len eq _
  exact use β j Δ fs keep len eq

private theorem moveMark {β : Type} (q p r : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) (held : MarkReport B Γ ![q,p,r]) :
    MarkReport B Δ ![q.relabel j,p.relabel j,r.relabel j] := by
  have move (P : Program 3) (run : D B Γ (bit P ![q,p,r])) :
      D B Δ (bit P ![q.relabel j,p.relabel j,r.relabel j]) := by
    simpa only [bit,programRename,tripleInputsRename,sucRelabel,zRelabel] using renameInto run j Δ keep
  exact ⟨move _ held.source,move _ held.target,move _ held.head,move _ held.base,
    move _ held.label,move _ held.extras⟩

private theorem compareFields (P Q : Program 3) (xs : Fin 3 → OTerm α) (a b : OTerm α)
    (hit : D B Γ (bit (equalSlot P Q) xs))
    (left : D B Γ (programGraph P a xs)) (right : D B Γ (programGraph Q b xs)) :
    D B Γ (eqn a b) := by
  apply equalityOfAcceptance a b
  apply compositionRecover equalityTest ![P,Q] (suc z) xs ![a,b] hit
  exact fun i => Fin.cases left (Fin.cases right (fun j => Fin.elim0 j)) i

private theorem physical (q p r f bs g t l bs' es' : OTerm α)
    (source : D B Γ (eqn q (markInput f bs)))
    (target : D B Γ (eqn r (labelOutput g t l bs' es')))
    (held : MarkReport B Γ ![q,p,r]) :
    MarkEndpointReports B Γ q r f bs g t l bs' es' := by
  let xs : Fin 3 → OTerm α := ![q,p,r]
  let x := markInput f bs
  let y := labelOutput g t l bs' es'
  have left := (packedNode (body := B) (Γ := Γ) (literal 1 4) (numeral 4) [f,bs] (literalGraph 4 ![x])).2
  have right := (packedNode (body := B) (Γ := Γ) (literal 1 5) (numeral 5) [g,t,l,bs',es'] (literalGraph 5 ![y])).2
  have runLeft (n : Nat) (v : OTerm α) (got : D B Γ (unary (field n) v x)) :
      D B Γ (programGraph (frameSlot n 0) v xs) :=
    onTape (field n) 0 v xs (exchangeImageUnaryTape (field n) x q v (source.map symm) got)
  have runRight (n : Nat) (v : OTerm α) (got : D B Γ (unary (field n) v y)) :
      D B Γ (programGraph (frameSlot n 2) v xs) :=
    onTape (field n) 2 v xs (exchangeImageUnaryTape (field n) y r v (target.map symm) got)
  exact ⟨source,target,onTapeRecover (header 4 2) 0 (suc z) xs held.source,
    onTapeRecover (header 5 5) 2 (suc z) xs held.target,
    compareFields (frameSlot 0 0) (frameSlot 0 2) xs f g held.head
      (runLeft 0 f left.1) (runRight 0 g right.1),
    compareFields (frameSlot 1 0) (frameSlot 3 2) xs bs bs' held.base
      (runLeft 1 bs left.2.1) (runRight 3 bs' right.2.2.2.1),
    compareFields (frameSlot 4 2) (constantZero 3) xs es' z held.extras
      (runRight 4 es' right.2.2.2.2.1) (constantZeroValue xs)⟩

set_option maxHeartbeats 600000 in
theorem exact_OpenMarkEndpointReports : OpenMarkEndpointReports := by
  intro B α Γ q p r goal observed use
  have ordinary := onTapeRecover (header 4 2) 0 (suc z) ![q,p,r] observed.source
  apply openShape 4 2 q goal ordinary
  intro β j Δ fs keep len shape
  rcases fs with _ | ⟨f,_ | ⟨bs,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
  have step := moveMark q p r j Δ keep observed
  have numbered := onTapeRecover (header 5 5) 2 (suc z) ![q.relabel j,p.relabel j,r.relabel j] step.target
  apply openShape 5 5 (r.relabel j) (goal.relabel j) numbered
  intro γ k Θ gs stay count other
  rcases gs with _ | ⟨g,_ | ⟨t,_ | ⟨l,_ | ⟨bs',_ | ⟨es',_ | ⟨extra,rest⟩⟩⟩⟩⟩⟩ <;> simp at count
  let ren := k ∘ j
  have keep' (φ : Formula α) (h : φ ∈ Γ) : φ.relabel ren ∈ Θ := by
    simpa only [ren,formulaRelabelComposition] using stay _ (keep φ h)
  have shape' := renameInto shape k Θ stay
  simp only [eqnRelabel,rawConsRename,packedBodyRename,numeralRename,List.map_cons,List.map_nil,
    Term.relabel_relabel] at shape'
  have pair := physical (q.relabel ren) (p.relabel ren) (r.relabel ren) (f.relabel k) (bs.relabel k)
    g t l bs' es' shape' (by simpa only [ren,labelOutput,Term.relabel_relabel] using other)
    (moveMark q p r ren Θ keep' observed)
  simpa only [ren,formulaRelabelComposition] using use γ ren Θ (f.relabel k) (bs.relabel k)
    g t l bs' es' keep' pair

#print axioms exact_OpenMarkFrontLeafReport
#print axioms exact_OpenMarkEndpointReports

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedMarkReadProofV1
