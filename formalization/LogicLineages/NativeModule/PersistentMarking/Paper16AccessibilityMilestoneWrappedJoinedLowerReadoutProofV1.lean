module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerReadoutTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootLeafProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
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

/-! Frozen targets SHA-256 `60f0398b356443e0f9559ae34e2574edf45925a76c44be4721c310bd8d21081d`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerReadoutProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalLessThan (ltTest)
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
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput lowerPayload)
open Paper16AccessibilityMilestoneWrappedJoinedLowerReadoutTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedRootLeafProofV1
  (exact_OpenStrictDualSelectedRootLeaf exact_OpenHeadFrontUnderlying)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryTape)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem leftConj {a b : Formula α} (h : D B Γ (a ⊓ b)) : D B Γ a :=
  h.map Derivation.conjunctionLeft

private theorem rightConj {a b : Formula α} (h : D B Γ (a ⊓ b)) : D B Γ b :=
  h.map Derivation.conjunctionRight

theorem exact_OpenLowerFrontLeafReport : OpenLowerFrontLeafReport := by
  intro leaves B α Γ q payload r selected
  let xs : Fin 3 → OTerm α := ![q,payload,r]
  have active : D B Γ (bit (conjunction (leaves 1) lowerChecks) xs) := by
    simpa [labelFrontLeaf, xs] using selected
  have opened := conjunctionRecover (leaves 1) lowerChecks xs active
  have s := conjunctionRecover numberedSource _ xs (rightConj opened)
  have t := conjunctionRecover numberedTarget _ xs (rightConj s)
  have head := conjunctionRecover (sameSlot 0) _ xs (rightConj t)
  have ty := conjunctionRecover (sameSlot 1) _ xs (rightConj head)
  have bs := conjunctionRecover (sameSlot 3) _ xs (rightConj ty)
  have es := conjunctionRecover (sameSlot 4) lowerLabel xs (rightConj bs)
  exact ⟨leftConj s,leftConj t,leftConj head,leftConj ty,leftConj bs,leftConj es,rightConj es⟩

private theorem onTapeRecover (p : Program 1) (slot : Fin 3) (out : OTerm α)
    (xs : Fin 3 → OTerm α) (seen : D B Γ (programGraph (onRaw p slot) out xs)) :
    D B Γ (unary p out (xs slot)) := by
  apply compositionRecover p (fun _ : Fin 1 => .projection slot) out xs ![xs slot] seen
  intro i
  obtain rfl := Fin.eq_zero i
  exact projectionValue slot xs

private theorem fiveFields (xs : List (OTerm α)) (size : xs.length = 5) :
    ∃ (a b c d e : OTerm α), xs = [a,b,c,d,e] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e,tail⟩⟩⟩⟩⟩ <;> simp at size
  subst tail
  exact ⟨a,b,c,d,e,rfl⟩

private theorem numberedCases (q : OTerm α) (goal : Formula α)
    (shape : D B Γ (unary (header 5 5) (suc z) q))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (f t l bs es : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (eqn (q.relabel j) (labelOutput f t l bs es)) → D B Δ (goal.relabel j)) :
    D B Γ goal := by
  let xs : Fin 3 → OTerm α := ![z,q,z]
  have bit : D B Γ (programGraph (guard 5 5) (suc z) xs) := by
    apply compositionValue (nodeGood (literal 1 5) 5) ![.projection 1] (suc z) xs ![q] shape
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 xs
  apply exact_OpenLiteralRootPayload 5 5 z q z goal bit
  intro β j Δ data keep size equation _
  obtain ⟨f,t,l,bs,es,rfl⟩ := fiveFields data size
  exact use β j Δ f t l bs es keep equation

private theorem labelOutputRename {β : Type} (f t l bs es : OTerm α) (j : α → β) :
    (labelOutput f t l bs es).relabel j =
      labelOutput (f.relabel j) (t.relabel j) (l.relabel j) (bs.relabel j) (es.relabel j) := by
  simp only [labelOutput,rawConsRename,packedBodyRename,numeralRename,List.map_cons,List.map_nil]

private theorem moveLower {β : Type} (q w r : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) (rep : LowerReport B Γ ![q,w,r]) :
    LowerReport B Δ ![q.relabel j,w.relabel j,r.relabel j] := by
  have moved (p : Program 3) (h : D B Γ (bit p ![q,w,r])) :
      D B Δ (bit p ![q.relabel j,w.relabel j,r.relabel j]) := by
    simpa only [bit,programRename,tripleInputsRename,sucRelabel,zRelabel] using renameInto h j Δ keep
  exact ⟨moved _ rep.source,moved _ rep.target,moved _ rep.head,moved _ rep.type,
    moved _ rep.base,moved _ rep.extras,moved _ rep.label⟩

private theorem fieldEquality (n : Nat) (q w r f g : OTerm α)
    (x : D B Γ (unary (field n) f q)) (y : D B Γ (unary (field n) g r))
    (compare : D B Γ (bit (sameSlot n) ![q,w,r])) :
    D B Γ (eqn f g) := by
  let xs : Fin 3 → OTerm α := ![q,w,r]
  have accepted : D B Γ (programGraph equalityTest (suc z) ![f,g]) := by
    apply compositionRecover equalityTest ![frameSlot n 0,frameSlot n 2] (suc z) xs ![f,g] compare
    exact fun i => Fin.cases (onTape (field n) 0 f xs x)
      (Fin.cases (onTape (field n) 2 g xs y) (fun j => Fin.elim0 j)) i
  exact equalityOfAcceptance f g accepted

private theorem strictlyLower (q w r l l' : OTerm α)
    (x : D B Γ (unary (field 2) l q)) (y : D B Γ (unary (field 2) l' r))
    (compare : D B Γ (bit lowerLabel ![q,w,r])) :
    D B Γ (Accepted ltTest l' l) := by
  let xs : Fin 3 → OTerm α := ![q,w,r]
  apply compositionRecover ltTest ![frameSlot 2 2,frameSlot 2 0] (suc z) xs ![l',l] compare
  exact fun i => Fin.cases (onTape (field 2) 2 l' xs y)
    (Fin.cases (onTape (field 2) 0 l xs x) (fun j => Fin.elim0 j)) i

private theorem rawReports (q w r f t l bs es g t' l' bs' es' : OTerm α)
    (qReport : D B Γ (eqn q (labelOutput f t l bs es)))
    (rReport : D B Γ (eqn r (labelOutput g t' l' bs' es')))
    (rep : LowerReport B Γ ![q,w,r]) :
    LowerEndpointReports B Γ q r f t l bs es g t' l' bs' es' := by
  let u := labelOutput f t l bs es
  let v := labelOutput g t' l' bs' es'
  have qHeader : D B Γ (unary (header 5 5) (suc z) q) :=
    onTapeRecover (header 5 5) 0 (suc z) ![q,w,r] rep.source
  have rHeader : D B Γ (unary (header 5 5) (suc z) r) :=
    onTapeRecover (header 5 5) 2 (suc z) ![q,w,r] rep.target
  have uq := (packedNode (body := B) (Γ := Γ) (literal 1 5) (numeral 5) [f,t,l,bs,es]
    (literalGraph 5 ![u])).2
  have vr := (packedNode (body := B) (Γ := Γ) (literal 1 5) (numeral 5) [g,t',l',bs',es']
    (literalGraph 5 ![v])).2
  have src (n : Nat) (out : OTerm α) (inside : D B Γ (unary (field n) out u)) :
      D B Γ (unary (field n) out q) :=
    exchangeImageUnaryTape (field n) u q out (qReport.map symm) inside
  have dst (n : Nat) (out : OTerm α) (inside : D B Γ (unary (field n) out v)) :
      D B Γ (unary (field n) out r) :=
    exchangeImageUnaryTape (field n) v r out (rReport.map symm) inside
  have xLabel := src 2 l uq.2.2.1
  have yLabel := dst 2 l' vr.2.2.1
  obtain ⟨qHeaderProof⟩ := qHeader
  obtain ⟨rHeaderProof⟩ := rHeader
  refine ⟨qReport,rReport,xLabel.map (.conjunctionIntroduction qHeaderProof),
    yLabel.map (.conjunctionIntroduction rHeaderProof),?_,?_,?_,?_,strictlyLower q w r l l' xLabel yLabel rep.label⟩
  · exact fieldEquality 0 q w r f g (src 0 f uq.1) (dst 0 g vr.1) rep.head
  · exact fieldEquality 1 q w r t t' (src 1 t uq.2.1) (dst 1 t' vr.2.1) rep.type
  · exact fieldEquality 3 q w r bs bs' (src 3 bs uq.2.2.2.1) (dst 3 bs' vr.2.2.2.1) rep.base
  · exact fieldEquality 4 q w r es es' (src 4 es uq.2.2.2.2.1) (dst 4 es' vr.2.2.2.2.1) rep.extras

set_option maxHeartbeats 600000 in
theorem exact_OpenLowerEndpointReports : OpenLowerEndpointReports := by
  intro B α Γ q w r goal rep use
  have qHeader : D B Γ (unary (header 5 5) (suc z) q) :=
    onTapeRecover (header 5 5) 0 (suc z) ![q,w,r] rep.source
  apply numberedCases q goal qHeader
  intro β j Δ f t l bs es keep qEq
  have right := moveLower q w r j Δ keep rep
  have rHeader : D B Δ (unary (header 5 5) (suc z) (r.relabel j)) :=
    onTapeRecover (header 5 5) 2 (suc z) ![q.relabel j,w.relabel j,r.relabel j] right.target
  apply numberedCases (r.relabel j) (goal.relabel j) rHeader
  intro γ k Θ g t' l' bs' es' stay rEq
  let Both := k ∘ j
  have all (p : Formula α) (hp : p ∈ Γ) : p.relabel Both ∈ Θ := by
    simpa only [Both,formulaRelabelComposition] using stay (p.relabel j) (keep p hp)
  have qEq' := renameInto qEq k Θ stay
  simp only [eqnRelabel,labelOutputRename,Term.relabel_relabel] at qEq' rEq
  have report := rawReports (q.relabel Both) (w.relabel Both) (r.relabel Both)
    (f.relabel k) (t.relabel k) (l.relabel k) (bs.relabel k) (es.relabel k) g t' l' bs' es'
    qEq' rEq (moveLower q w r Both Θ all rep)
  have closed := use γ Both Θ (f.relabel k) (t.relabel k) (l.relabel k) (bs.relabel k) (es.relabel k)
    g t' l' bs' es' all report
  simpa only [Both,formulaRelabelComposition] using closed

theorem exact_OpenStrictDualLowerEndpointReports : OpenStrictDualLowerEndpointReports := by
  intro C s leaf underlying other rawBase base rawT V T B α Γ ctx ty q w r goal front cert held use
  have check := exact_OpenStrictDualSelectedRootLeaf C s leaf other rawBase base rawT V T B α Γ
    ctx ty q w r 1 [] (by decide) cert held
  rw [front] at check
  have paid := exact_OpenHeadFrontUnderlying (labelFrontLeaf underlying) 1 B α Γ
    ![q,lowerPayload,r] (by decide) check
  exact exact_OpenLowerEndpointReports B α Γ q lowerPayload r goal
    (exact_OpenLowerFrontLeafReport underlying B α Γ q lowerPayload r paid) use

#print axioms exact_OpenLowerFrontLeafReport
#print axioms exact_OpenLowerEndpointReports
#print axioms exact_OpenStrictDualLowerEndpointReports

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerReadoutProofV1
