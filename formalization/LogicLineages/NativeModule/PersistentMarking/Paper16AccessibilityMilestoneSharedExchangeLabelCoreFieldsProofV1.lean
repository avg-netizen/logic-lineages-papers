module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLabelRootReadTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedMarkReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerReadoutProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Frozen target SHA-256 `a7344f0e7fa24544a85452b143d3f9c42c3452a28986b85053dd5fd3dd501b4b`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLabelCoreFieldsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAcceptance (conjunction constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCases)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (withHyp)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue programRename valueUnique zeroSuccessorCases outputTransport)
open ID1Completion.InternalEqualityTest (equalityTest predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanSupportProof (rejectOfEqual)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc eqnRelabel zRelabel sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans congSuc sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename packedBodyRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot onRaw)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeLabelRootReadTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImagePairEqual exchangeImageUnaryTape)
open Paper16AccessibilityMilestoneWrappedJoinedLowerReadoutProofV1
  (exact_OpenLowerFrontLeafReport exact_OpenLowerEndpointReports)
open Paper16AccessibilityMilestoneWrappedJoinedMarkReadProofV1 (exact_OpenMarkFrontLeafReport exact_OpenMarkEndpointReports)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

private theorem markRename (head bs : OTerm α) (j : α → β) :
    (markInput head bs).relabel j = markInput (head.relabel j) (bs.relabel j) := by
  simp only [markInput,rawConsRename,numeralRename,packedBodyRename,List.map_cons,List.map_nil]

private theorem labelRename (head ty k bs es : OTerm α) (j : α → β) :
    (labelOutput head ty k bs es).relabel j =
      labelOutput (head.relabel j) (ty.relabel j) (k.relabel j) (bs.relabel j) (es.relabel j) := by
  simp only [labelOutput,rawConsRename,numeralRename,packedBodyRename,List.map_cons,List.map_nil]

private theorem stampPayloadRename (k : OTerm α) (j : α → β) :
    (markPayload k).relabel j = markPayload (k.relabel j) := by
  simp only [markPayload,rawConsRename,packedBodyRename,zRelabel,List.map_cons,List.map_nil]

private theorem emptyPayloadRename (j : α → β) :
    (lowerPayload : OTerm α).relabel j = (lowerPayload : OTerm β) := by
  simp only [lowerPayload,rawConsRename,sucRelabel,zRelabel]

private theorem markView (V Decl : Program 1) (origin : Nat → Program 3) :
    forwardLabelLeaf V Decl origin 0 = replaceMarkLeaf V Decl := rfl

private theorem lowerView (V Decl : Program 1) (origin : Nat → Program 3) :
    forwardLabelLeaf V Decl origin 1 = replaceLowerLeaf V := rfl

private theorem markFront (leaves : Nat → Program 3) :
    labelFrontLeaf leaves 0 = conjunction (leaves 0) markChecks := rfl

private theorem lowerFront (leaves : Nat → Program 3) :
    labelFrontLeaf leaves 1 = conjunction (leaves 1) lowerChecks := rfl

private theorem renameBit (p : Program 3) (x w y : OTerm α) (j : α → β)
    (Δ : List (Formula β)) (keep : ∀ φ ∈ Γ, φ.relabel j ∈ Δ)
    (h : D B Γ (bit p ![x,w,y])) :
    D B Δ (bit p ![x.relabel j,w.relabel j,y.relabel j]) := by
  simpa only [bit,programRename,tripleInputsRename,sucRelabel,zRelabel] using renameInto h j Δ keep

private theorem pairEq (a b c d : OTerm α) (head : D B Γ (eqn a c)) (tail : D B Γ (eqn b d)) :
    D B Γ (eqn (rawCons a b) (rawCons c d)) :=
  (exchangeImagePairEqual a b c d head tail).map congSuc

private theorem changeStamp (f t k j bs es : OTerm α) (same : D B Γ (eqn k j)) :
    D B Γ (eqn (labelOutput f t k bs es) (labelOutput f t j bs es)) := by
  let rest := rawCons bs (rawCons es z)
  exact pairEq (numeral 5) _ (numeral 5) _ ⟨refl _⟩
    (pairEq f _ f _ ⟨refl _⟩ (pairEq t _ t _ ⟨refl _⟩ (pairEq k rest j rest same ⟨refl _⟩)))

private theorem changeSource (p : Program 3) (x x' w y : OTerm α)
    (eq : D B Γ (eqn x x')) (h : D B Γ (bit p ![x,w,y])) :
    D B Γ (bit p ![x',w,y]) := by
  apply inputsTransport p (suc z) ![x,w,y] ![x',w,y] _ h
  intro i
  exact Fin.cases eq (fun _ => ⟨refl _⟩) i

private theorem emitGraph (head ty label base extras : Program 3) (xs : Fin 3 → OTerm α)
    (f t k bs es : OTerm α)
    (h : D B Γ (programGraph head f xs)) (u : D B Γ (programGraph ty t xs))
    (l : D B Γ (programGraph label k xs)) (b : D B Γ (programGraph base bs xs))
    (e : D B Γ (programGraph extras es xs)) :
    D B Γ (programGraph (emitNumbered head ty label base extras) (labelOutput f t k bs es) xs) := by
  have empty := constantZeroValue (body := B) (Gamma := Γ) xs
  have tail := consOfGraph extras (constantZero 3) es z xs e empty
  have b' := consOfGraph base _ bs _ xs b tail
  have l' := consOfGraph label _ k _ xs l b'
  have t' := consOfGraph ty _ t _ xs u l'
  have f' := consOfGraph head _ f _ xs h t'
  exact consOfGraph (literal 3 5) _ (numeral 5) _ xs (literalGraph 5 xs) f'

private theorem readExpected (P : Program 3) (x w r out : OTerm α)
    (read : D B Γ (bit (rootExpected P) ![x,w,r]))
    (emitted : D B Γ (programGraph P out ![x,w,r])) :
    D B Γ (eqn r out) := by
  apply Nonempty.map symm
  apply equalityOfAcceptance
  apply compositionRecover equalityTest ![P,.projection 2] (suc z) ![x,w,r] ![out,r] read
  intro i
  exact Fin.cases emitted (Fin.cases (projectionValue 2 ![x,w,r]) (fun n => Fin.elim0 n)) i

private theorem markExpected (V Decl : Program 1) (xs : Fin 3 → OTerm α)
    (h : D B Γ (bit (replaceMarkLeaf V Decl) xs)) :
    D B Γ (bit (rootExpected (markResult Decl)) xs) := by
  have a := conjunctionRecover (onRaw V 0) _ xs h
  have b := conjunctionRecover (onRaw V 2) _ xs (a.map Derivation.conjunctionRight)
  have c := conjunctionRecover (guard 0 1) _ xs (b.map Derivation.conjunctionRight)
  have d := conjunctionRecover markSource _ xs (c.map Derivation.conjunctionRight)
  exact d.map Derivation.conjunctionRight

private theorem lowerExpected (V : Program 1) (xs : Fin 3 → OTerm α)
    (h : D B Γ (bit (replaceLowerLeaf V) xs)) :
    D B Γ (bit positiveLabel xs) ∧ D B Γ (bit (rootExpected lowerResult) xs) := by
  have a := conjunctionRecover (onRaw V 0) _ xs h
  have b := conjunctionRecover (onRaw V 2) _ xs (a.map Derivation.conjunctionRight)
  have c := conjunctionRecover (guard 1 0) _ xs (b.map Derivation.conjunctionRight)
  have d := conjunctionRecover numberedSource _ xs (c.map Derivation.conjunctionRight)
  have e := conjunctionRecover positiveLabel (rootExpected lowerResult) xs (d.map Derivation.conjunctionRight)
  exact ⟨e.map Derivation.conjunctionLeft,e.map Derivation.conjunctionRight⟩

private theorem readMark (V Decl : Program 1) (f t k bs r : OTerm α)
    (declared : D B Γ (unary Decl t f))
    (h : D B Γ (bit (replaceMarkLeaf V Decl) ![markInput f bs,markPayload k,r])) :
    D B Γ (eqn r (labelOutput f t k bs z)) := by
  let xs : Fin 3 → OTerm α := ![markInput f bs,markPayload k,r]
  have source := (packedNode (body := B) (Γ := Γ) (literal 1 4) (numeral 4) [f,bs]
    (literalGraph 4 ![markInput f bs])).2
  have payload := (packedNode (body := B) (Γ := Γ) (literal 1 0) z [k]
    (literalGraph 0 ![markPayload k])).2
  have head := onTape _ 0 f xs source.1
  have base := onTape _ 0 bs xs source.2.1
  have label := onTape _ 1 k xs payload.1
  have typed : D B Γ (programGraph (.composition Decl ![frameSlot 0 0]) t xs) := by
    apply compositionValue Decl ![frameSlot 0 0] t xs ![f] declared
    intro i
    obtain rfl := Fin.eq_zero i
    exact head
  have made : D B Γ (programGraph (markResult Decl) (labelOutput f t k bs z) xs) :=
    emitGraph (frameSlot 0 0) (.composition Decl ![frameSlot 0 0])
      (frameSlot 0 1) (frameSlot 1 0) (constantZero 3) xs f t k bs z head typed label base (constantZeroValue xs)
  exact readExpected (markResult Decl) (markInput f bs) (markPayload k) r _ (markExpected V Decl xs h) made

private theorem readLower (V : Program 1) (f t k bs es r : OTerm α)
    (h : D B Γ (bit (replaceLowerLeaf V) ![labelOutput f t (suc k) bs es,lowerPayload,r])) :
    D B Γ (eqn r (labelOutput f t k bs es)) := by
  let q := labelOutput f t (suc k) bs es
  let xs : Fin 3 → OTerm α := ![q,lowerPayload,r]
  have fields := (packedNode (body := B) (Γ := Γ) (literal 1 5) (numeral 5)
    [f,t,suc k,bs,es] (literalGraph 5 ![q])).2
  have readLabel := onTape _ 0 (suc k) xs fields.2.2.1
  have k' : D B Γ (programGraph (.composition predecessor ![frameSlot 2 0]) k xs) := by
    apply compositionValue predecessor ![frameSlot 2 0] k xs ![suc k] (predecessorSuccessor k)
    intro i
    obtain rfl := Fin.eq_zero i
    exact readLabel
  have made : D B Γ (programGraph lowerResult (labelOutput f t k bs es) xs) :=
    emitGraph (frameSlot 0 0) (frameSlot 1 0) (.composition predecessor ![frameSlot 2 0])
      (frameSlot 3 0) (frameSlot 4 0) xs f t k bs es (onTape _ 0 f xs fields.1)
      (onTape _ 0 t xs fields.2.1) k' (onTape _ 0 bs xs fields.2.2.2.1) (onTape _ 0 es xs fields.2.2.2.2.1)
  exact readExpected lowerResult q lowerPayload r _ (lowerExpected V xs h).2 made

private theorem zeroLower (V : Program 1) (f t bs es r : OTerm α) (goal : Formula α)
    (h : D B Γ (bit (replaceLowerLeaf V) ![labelOutput f t z bs es,lowerPayload,r])) : D B Γ goal := by
  let q := labelOutput f t z bs es
  let xs : Fin 3 → OTerm α := ![q,lowerPayload,r]
  have fields := (packedNode (body := B) (Γ := Γ) (literal 1 5) (numeral 5)
    [f,t,z,bs,es] (literalGraph 5 ![q])).2
  have a : D B Γ (programGraph ltTest (suc z) ![z,z]) := by
    apply compositionRecover ltTest ![constantZero 3,frameSlot 2 0] (suc z) xs ![z,z] (lowerExpected V xs h).1
    intro i
    exact Fin.cases (constantZeroValue xs)
      (Fin.cases (onTape _ 0 z xs fields.2.2.1) (fun n => Fin.elim0 n)) i
  have zero : D B Γ (programGraph ltTest z ![z,z]) := rejectOfEqual z z ⟨refl _⟩
  exact (valueUnique ltTest (suc z) z ![z,z] a zero).map (fun e => Derivation.explosion (sucNeZeroApply e))

private theorem readLowerBefore (V : Program 1) (q r f t l bs es : OTerm α) (goal : Formula α)
    (source : D B Γ (eqn q (labelOutput f t l bs es)))
    (h : D B Γ (bit (replaceLowerLeaf V) ![q,lowerPayload,r]))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (k : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D B Δ (eqn (q.relabel j) (labelOutput (f.relabel j) (t.relabel j) (suc k) (bs.relabel j) (es.relabel j))) →
      D B Δ (eqn (r.relabel j) (labelOutput (f.relabel j) (t.relabel j) k (bs.relabel j) (es.relabel j))) →
      D B Δ (goal.relabel j)) :
    D B Γ goal := by
  apply zeroSuccessorCases Γ l goal
  · let test := eqn l z
    have eq : D B (test :: Γ) (eqn l z) := ⟨.hypothesis List.mem_cons_self⟩
    have moved := changeStamp f t l z bs es eq
    obtain ⟨a⟩ := withHyp source test
    have changed : D B (test :: Γ) (eqn q (labelOutput f t z bs es)) := moved.map (trans a)
    exact zeroLower V f t bs es r goal (changeSource _ q _ lowerPayload r changed (withHyp h test))
  · intro β j Δ k keep eq
    have src := renameInto source j Δ keep
    simp only [eqnRelabel,labelRename] at src
    obtain ⟨a⟩ := src
    have moved := changeStamp (f.relabel j) (t.relabel j) (l.relabel j) (suc k) (bs.relabel j) (es.relabel j) eq
    have changed := moved.map (trans a)
    have run := renameBit _ q lowerPayload r j Δ keep h
    simp only [emptyPayloadRename] at run
    have paid := changeSource _ (q.relabel j) _ lowerPayload (r.relabel j) changed run
    exact use β j Δ k keep changed (readLower V _ _ k _ _ _ paid)

theorem exact_OpenForwardMarkFields : OpenForwardMarkFields := by
  intro V Decl origin leaves installed B α Γ q r stamp goal h use
  let xs : Fin 3 → OTerm α := ![q,markPayload stamp,r]
  have base : D B Γ (bit (conjunction (leaves 0) markChecks) xs) := markFront leaves ▸ h
  have check := (conjunctionRecover (leaves 0) markChecks xs base).map Derivation.conjunctionLeft
  have bare : D B Γ (bit (replaceMarkLeaf V Decl) xs) := (installed.trans (markView V Decl origin)) ▸ check
  apply exact_OpenMarkEndpointReports B α Γ q (markPayload stamp) r goal
    (exact_OpenMarkFrontLeafReport leaves B α Γ q (markPayload stamp) r h)
  intro β j Δ f bs g t l bs' es' keep read
  let ψ := goal.relabel j
  apply programCases Decl ![f] ψ
  intro γ k Θ stored stay declared
  let j' := k ∘ j
  have all (φ : Formula α) (hφ : φ ∈ Γ) : φ.relabel j' ∈ Θ := by
    simpa only [j',formulaRelabelComposition] using stay _ (keep φ hφ)
  have source : D B Θ (eqn (q.relabel j') (markInput (f.relabel k) (bs.relabel k))) := by
    simpa only [eqnRelabel,markRename,Term.relabel_relabel,j'] using renameInto read.source k Θ stay
  have positive := renameBit _ q (markPayload stamp) r j' Θ all bare
  simp only [stampPayloadRename] at positive
  have run := changeSource _ (q.relabel j') (markInput (f.relabel k) (bs.relabel k)) _ (r.relabel j') source positive
  have inputs : (fun i : Fin 1 => ((![f] : Fin 1 → OTerm β) i).relabel k) =
      (![f.relabel k] : Fin 1 → OTerm γ) := by
    funext i
    obtain rfl := Fin.eq_zero i
    rfl
  have d : D B Θ (unary Decl stored (f.relabel k)) := by
    rw [inputs] at declared
    exact declared
  have target := readMark V Decl (f.relabel k) stored (stamp.relabel j') (bs.relabel k) (r.relabel j') d run
  simpa only [ψ,j',formulaRelabelComposition] using use γ j' Θ (f.relabel k) stored (bs.relabel k) all source target d

theorem exact_OpenForwardLowerFields : OpenForwardLowerFields := by
  intro V Decl origin leaves installed B α Γ q r goal h use
  let xs : Fin 3 → OTerm α := ![q,lowerPayload,r]
  have base : D B Γ (bit (conjunction (leaves 1) lowerChecks) xs) := lowerFront leaves ▸ h
  have check := (conjunctionRecover (leaves 1) lowerChecks xs base).map Derivation.conjunctionLeft
  have bare : D B Γ (bit (replaceLowerLeaf V) xs) := (installed.trans (lowerView V Decl origin)) ▸ check
  apply exact_OpenLowerEndpointReports B α Γ q lowerPayload r goal
    (exact_OpenLowerFrontLeafReport leaves B α Γ q lowerPayload r h)
  intro β j Δ f t l bs es g t' l' bs' es' keep read
  have active := renameBit _ q lowerPayload r j Δ keep bare
  simp only [emptyPayloadRename] at active
  apply readLowerBefore V (q.relabel j) (r.relabel j) f t l bs es (goal.relabel j) read.qPacked active
  intro γ k Θ stamp stay source target
  let j' := k ∘ j
  have all (φ : Formula α) (hφ : φ ∈ Γ) : φ.relabel j' ∈ Θ := by
    simpa only [j',formulaRelabelComposition] using stay _ (keep φ hφ)
  have s : D B Θ (eqn (q.relabel j') (labelOutput (f.relabel k) (t.relabel k) (suc stamp) (bs.relabel k) (es.relabel k))) := by
    simpa only [j',Term.relabel_relabel] using source
  have u : D B Θ (eqn (r.relabel j') (labelOutput (f.relabel k) (t.relabel k) stamp (bs.relabel k) (es.relabel k))) := by
    simpa only [j',Term.relabel_relabel] using target
  simpa only [j',formulaRelabelComposition] using use γ j' Θ
    (f.relabel k) (t.relabel k) stamp (bs.relabel k) (es.relabel k) all s u

#print axioms exact_OpenForwardMarkFields
#print axioms exact_OpenForwardLowerFields

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLabelCoreFieldsProofV1
