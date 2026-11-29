module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatShapeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootPayloadProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Frozen target SHA-256 d89d802f971da7beec22cdfb9753d42fd3042a434ffd4882c774365f3a06eca3. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatShapeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAcceptance (conjunction constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalAdditionLawsProof (leftZero)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanProof (lessOfAcceptance)
open ID1Completion.InternalOriginalOrderProof (orderCases)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralRootPayloadProof (exact_OpenLiteralRootPayload)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelope (field nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
  (packedBody packedBodyRename rawConsRename moveReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markInput)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryTape)
open Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1 (exact_PackedEndpointCongruence)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedCopyOwnerGuardTargetsV1 (physicalCopyLabel)
open Paper16AccessibilityMilestoneWrappedJoinedStatShapeTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem keepTwo {β γ : Type} {Δ : List (Formula β)} {Ω : List (Formula γ)}
    {j : α → β} {k : β → γ} (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (stay : ∀ f ∈ Δ, f.relabel k ∈ Ω) : ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Ω := by
  intro f h
  simpa only [formulaRelabelComposition] using stay _ (keep f h)

private theorem moveHit {β : Type} (j : α → β) (Δ : List (Formula β))
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) (p : Program 3) (q w r : OTerm α)
    (hit : D B Γ (programGraph p (suc z) ![q,w,r])) :
    D B Δ (programGraph p (suc z) ![q.relabel j,w.relabel j,r.relabel j]) := by
  simpa only [programRename,tripleInputsRename,sucRelabel,zRelabel] using renameInto hit j Δ keep

private theorem movePack {β : Type} (j : α → β) (Δ : List (Formula β))
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) (n : OTerm α) (tag : Nat) (fs : List (OTerm α))
    (shape : D B Γ (eqn n (rawCons (numeral tag) (packedBody fs)))) :
    D B Δ (eqn (n.relabel j) (rawCons (numeral tag) (packedBody (fs.map fun x => x.relabel j)))) := by
  simpa only [eqnRelabel,rawConsRename,numeralRename,packedBodyRename] using renameInto shape j Δ keep

private theorem openShape (tag arity : Nat) (q : OTerm α) (goal : Formula α)
    (shape : D B Γ (unary (header tag arity) (suc z) q))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (fs : List (OTerm β)),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → fs.length = arity →
      D B Δ (eqn (q.relabel j) (rawCons (numeral tag) (packedBody fs))) →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  let xs : Fin 3 → OTerm α := ![z,q,z]
  have run : D B Γ (programGraph (guard tag arity) (suc z) xs) := by
    apply compositionValue (nodeGood (literal 1 tag) arity) ![.projection 1] (suc z) xs ![q] shape
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 xs
  apply exact_OpenLiteralRootPayload tag arity z q z goal run
  intro β j Δ fs keep len eq _
  exact use β j Δ fs keep len eq

private theorem onTapeRecover (p : Program 1) (slot : Fin 3) (xs : Fin 3 → OTerm α)
    (hit : D B Γ (programGraph (onRaw p slot) (suc z) xs)) :
    D B Γ (unary p (suc z) (xs slot)) := by
  apply compositionRecover p (fun _ : Fin 1 => .projection slot) (suc z) xs ![xs slot] hit
  intro i
  obtain rfl := Fin.eq_zero i
  exact projectionValue slot xs

private theorem withPredecessor (q p r f ann label base extra : OTerm α) (goal : Formula α)
    (shape : D B Γ (eqn q (labelOutput f ann label base extra)))
    (positive : D B Γ (programGraph physicalCopyLabel (suc z) ![q,p,r]))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (pre : OTerm β),
      (∀ h ∈ Γ, h.relabel j ∈ Δ) →
      D B Δ (eqn (q.relabel j)
        (labelOutput (f.relabel j) (ann.relabel j) (suc pre) (base.relabel j) (extra.relabel j))) →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  let node := labelOutput f ann label base extra
  let xs : Fin 3 → OTerm α := ![q,p,r]
  have fields := (packedNode (body := B) (Γ := Γ) (literal 1 5) (numeral 5)
    [f,ann,label,base,extra] (literalGraph 5 ![node])).2
  have read := exchangeImageUnaryTape (field 2) node q label (shape.map symm) fields.2.2.1
  have less : D B Γ (programGraph ltTest (suc z) ![z,label]) := by
    apply compositionRecover ltTest ![constantZero 3,frameSlot 2 0] (suc z) xs ![z,label] positive
    exact fun i => Fin.cases (constantZeroValue xs)
      (Fin.cases (onTape (field 2) 0 label xs read) (fun n => Fin.elim0 n)) i
  apply orderCases Γ z label goal (lessOfAcceptance z label less)
  intro β j Δ pre keep stepped
  rw [zRelabel] at stepped
  have labelEq : D B Δ (eqn (label.relabel j) (suc pre)) :=
    stepped.map (fun h => ID1Completion.InternalTagArithmeticSupportProof.trans (symm h) (leftZero (suc pre)))
  have source := movePack j Δ keep q 5 [f,ann,label,base,extra] shape
  have packed := exact_PackedEndpointCongruence B β Δ 5
    [f.relabel j,ann.relabel j,label.relabel j,base.relabel j,extra.relabel j]
    [f.relabel j,ann.relabel j,suc pre,base.relabel j,extra.relabel j]
    (.cons ⟨refl _⟩ (.cons ⟨refl _⟩ (.cons labelEq (.cons ⟨refl _⟩ (.cons ⟨refl _⟩ .nil)))))
  obtain ⟨sq⟩ := source
  obtain ⟨se⟩ := packed
  exact use β j Δ pre keep ⟨ID1Completion.InternalTagArithmeticSupportProof.trans sq se⟩

private theorem partitionCases (q payload r : OTerm α) (goal : Formula α)
    (outer : D B Γ (programGraph (guard 4 1) (suc z) ![q,payload,r]))
    (inner : D B Γ (programGraph statPartitionHeader (suc z) ![q,payload,r]))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (part kept removed added : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (payload.relabel j) (rawCons (numeral 4) (packedBody [part]))) →
      D B Δ (eqn part (rawCons (numeral 0) (packedBody [kept,removed,added]))) →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  apply exact_OpenLiteralRootPayload 4 1 q payload r goal outer
  intro β j Δ fs keep len packed fields
  rcases fs with _ | ⟨part,_ | ⟨excess,rest⟩⟩ <;> simp at len
  let xs : Fin 3 → OTerm β := ![q.relabel j,payload.relabel j,r.relabel j]
  have partRead : D B Δ (programGraph (frameSlot 0 1) part xs) :=
    onTape (field 0) 1 part xs fields.1
  have partShape : D B Δ (unary (header 0 3) (suc z) part) := by
    apply compositionRecover (header 0 3) ![frameSlot 0 1] (suc z) xs ![part]
      (moveHit j Δ keep statPartitionHeader q payload r inner)
    intro i
    obtain rfl := Fin.eq_zero i
    exact partRead
  apply openShape 0 3 part (goal.relabel j) partShape
  intro γ k Ω ps stay count split
  rcases ps with _ | ⟨kept,_ | ⟨removed,_ | ⟨added,_ | ⟨excess,rest⟩⟩⟩⟩ <;> simp at count
  have moved := movePack k Ω stay (payload.relabel j) 4 [part] packed
  have result := use γ (k ∘ j) Ω (part.relabel k) kept removed added (keepTwo keep stay)
    (by simpa only [Term.relabel_relabel,List.map_cons,List.map_nil] using moved) split
  simpa only [formulaRelabelComposition] using result

set_option maxHeartbeats 720000 in
theorem exact_OpenPhysicalStatShape : OpenPhysicalStatShape := by
  intro B α Γ q payload r goal outer mask use
  let xs : Fin 3 → OTerm α := ![q,payload,r]
  have whole := conjunctionRecover (onRaw (header 5 5) 0) _ xs mask
  have rest := conjunctionRecover (onRaw (header 4 2) 2) _ xs (andR whole)
  have tail := conjunctionRecover physicalCopyLabel statPartitionHeader xs (andR rest)
  have numbered := onTapeRecover (header 5 5) 0 xs (andL whole)
  have ordinary := onTapeRecover (header 4 2) 2 xs (andL rest)
  apply openShape 5 5 q goal numbered
  intro β j Δ fs keep len source
  rcases fs with _ | ⟨f,_ | ⟨ann,_ | ⟨label,_ | ⟨base,_ | ⟨extra,_ | ⟨excess,tail⟩⟩⟩⟩⟩⟩ <;> simp at len
  apply withPredecessor (q.relabel j) (payload.relabel j) (r.relabel j) f ann label base extra
    (goal.relabel j) source (moveHit j Δ keep physicalCopyLabel q payload r (andL tail))
  intro γ k Ω pre stay positive
  let ren := k ∘ j
  let keeps := keepTwo keep stay
  have rd := moveReport ren Ω keeps (header 4 2) (suc z) r ordinary
  simp only [sucRelabel,zRelabel] at rd
  rw [formulaRelabelComposition]
  apply openShape 4 2 (r.relabel ren) (goal.relabel ren) rd
  intro δ m Ξ ts retain size target
  rcases ts with _ | ⟨g,_ | ⟨rawTarget,_ | ⟨excess,rest⟩⟩⟩ <;> simp at size
  let full := m ∘ ren
  let scope := keepTwo keeps retain
  have outerHere := moveHit full Ξ scope (guard 4 1) q payload r outer
  have innerHere := moveHit full Ξ scope statPartitionHeader q payload r (andR tail)
  rw [formulaRelabelComposition]
  apply partitionCases (q.relabel full) (payload.relabel full) (r.relabel full) (goal.relabel full)
    outerHere innerHere
  intro ε n Θ part kept removed added remember wrapper fields
  let final := n ∘ full
  let more := n ∘ m
  have movedSource := movePack more Θ (keepTwo retain remember) ((q.relabel j).relabel k) 5
    [f.relabel k,ann.relabel k,suc pre,base.relabel k,extra.relabel k] positive
  have movedTarget := movePack n Θ remember ((r.relabel ren).relabel m) 4 [g,rawTarget] target
  have sourceEq : D B Θ (eqn (q.relabel final)
      (labelOutput ((f.relabel k).relabel more) ((ann.relabel k).relabel more) (suc (pre.relabel more))
        ((base.relabel k).relabel more) ((extra.relabel k).relabel more))) := by
    simpa only [final,full,more,ren,Term.relabel_relabel,Function.comp_assoc,labelOutput,
      List.map_cons,List.map_nil,sucRelabel] using movedSource
  have targetEq : D B Θ (eqn (r.relabel final) (markInput (g.relabel n) (rawTarget.relabel n))) := by
    simpa only [final,full,Term.relabel_relabel,Function.comp_assoc,markInput,List.map_cons,List.map_nil] using movedTarget
  have wrapperEq : D B Θ (eqn (payload.relabel final) (rawCons (numeral 4) (packedBody [part]))) := by
    simpa only [final,Term.relabel_relabel] using wrapper
  have result := use ε final Θ ((f.relabel k).relabel more) ((ann.relabel k).relabel more) (pre.relabel more)
    ((base.relabel k).relabel more) ((extra.relabel k).relabel more) (g.relabel n) (rawTarget.relabel n)
    part kept removed added (keepTwo scope remember) ⟨sourceEq,targetEq,wrapperEq,fields⟩
  simpa only [final,formulaRelabelComposition] using result

#print axioms exact_OpenPhysicalStatShape

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatShapeProofV1
