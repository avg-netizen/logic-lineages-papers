module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralBetaTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsBetaOutputProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsRawAppendProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchControlChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralBetaProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph3Rename)
open ID1Completion.InternalControlGraphSupportProof (compositionValue outputTransport headTransport valueUnique programRename)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (refl trans)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel eqnRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNamedLeavesOpenDataProof (namedRename)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open NumberedWindowInternalFreshProbeDispatchControlChecks (exact_DispatchControlAST)
open NumberedWindowInternalFreshProbeDispatchProgram (literal predOne)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename tripleInputsRename)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename rawConsRename packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftRaw)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsBetaOutputProofV1 (exact_FAbsBetaOutput)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsBetaOutputTargetsV1 (FAbsBetaInputs)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontOpenProofV1 (exact_FAbsClosedFrontOpen)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsSourceExtras)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralBetaTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenTargetsV1 (fAbsLambdaTerm FAbsLiteralReports)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsRawAppendProofV1 (exact_FAbsRawAppend)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem consEq (h t a b : OTerm α)
    (eh : D B Γ (eqn h a)) (et : D B Γ (eqn t b)) : D B Γ (eqn (rawCons h t) (rawCons a b)) := by
  have read := inputsTransport fieldCons (rawCons h t) ![h,t] ![a,b]
    (fun i => Fin.cases eh (Fin.cases et (fun j => Fin.elim0 j)) i) (consGraph h t)
  exact valueUnique fieldCons (rawCons h t) (rawCons a b) ![a,b] read (consGraph a b)

private structure SourceReads (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (f d c l bs es w r : OTerm α) : Prop where
  head : D B Γ (programGraph (frameSlot 0 0) f ![numberedTerm f (rawCons d c) (suc l) bs es,w,r])
  domain : D B Γ (programGraph fAbsDomain d ![numberedTerm f (rawCons d c) (suc l) bs es,w,r])
  codomain : D B Γ (programGraph fAbsCodomain c ![numberedTerm f (rawCons d c) (suc l) bs es,w,r])
  label : D B Γ (programGraph fAbsLabel l ![numberedTerm f (rawCons d c) (suc l) bs es,w,r])
  base : D B Γ (programGraph (frameSlot 3 0) bs ![numberedTerm f (rawCons d c) (suc l) bs es,w,r])
  extras : D B Γ (programGraph (frameSlot 4 0) es ![numberedTerm f (rawCons d c) (suc l) bs es,w,r])

private theorem lambdaRename {β : Type} (f d c l bs es : OTerm α) (j : α → β) :
    (fAbsLambdaTerm f d c l bs es).relabel j =
      fAbsLambdaTerm (f.relabel j) (d.relabel j) (c.relabel j) (l.relabel j) (bs.relabel j) (es.relabel j) := by
  simp only [fAbsLambdaTerm,packedBody,rawConsRename,numeralRename,zRelabel]

private theorem readSource (f d c l bs es w r : OTerm α) : SourceReads B Γ f d c l bs es w r := by
  let ty := rawCons d c
  let q := numberedTerm f ty (suc l) bs es
  let xs : Fin 3 → OTerm α := ![q,w,r]
  have tag : D B Γ (unary (literal 1 5) (numeral 5) q) := literalGraph 5 ![q]
  have fieldRun := (packedNode (literal 1 5) (numeral 5) [f,ty,suc l,bs,es] tag).2
  have head := onTape (field 0) 0 f xs fieldRun.1
  have type := onTape (field 1) 0 ty xs fieldRun.2.1
  have label := onTape (field 2) 0 (suc l) xs fieldRun.2.2.1
  have base := onTape (field 3) 0 bs xs fieldRun.2.2.2.1
  have extra := onTape (field 4) 0 es xs fieldRun.2.2.2.2.1
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) d c
  have dom : D B Γ (programGraph fAbsDomain d xs) := by
    apply compositionValue cellHead ![frameSlot 1 0] d xs ![ty]
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩
    intro i
    obtain rfl := Fin.eq_zero i
    exact type
  have cod : D B Γ (programGraph fAbsCodomain c xs) := by
    apply compositionValue cellTail ![frameSlot 1 0] c xs ![ty]
      ⟨Derivation.conjunctionRight (Derivation.conjunctionRight cell)⟩
    intro i
    obtain rfl := Fin.eq_zero i
    exact type
  have predecessor : D B Γ (programGraph predOne l ![suc l]) := by
    rw [exact_DispatchControlAST.2.2.1]
    exact predecessorSuccessor l
  have pred : D B Γ (programGraph fAbsLabel l xs) := by
    apply compositionValue predOne (Fin.cons (frameSlot 2 0) Fin.elim0) l xs ![suc l] predecessor
    intro i
    obtain rfl := Fin.eq_zero i
    exact label
  exact ⟨head,dom,cod,pred,base,extra⟩

private theorem retape {n : Nat} (P : Program 1) (p : Program n) (o a : OTerm α)
    (xs : Fin n → OTerm α) (computed : D B Γ (programGraph (.composition P ![p]) o xs))
    (fieldRead : D B Γ (programGraph p a xs)) : D B Γ (unary P o a) := by
  apply compositionRecover P ![p] o xs ![a] computed
  intro i
  obtain rfl := Fin.eq_zero i
  exact fieldRead

private theorem align (V : Program 1) (f d c l bs es w r f' d' c' l' lifted lambda : OTerm α)
    (run : FAbsLiteralReports B Γ (numberedTerm f (rawCons d c) (suc l) bs es) w r f' d' c' l' lifted lambda)
    (typed : D B Γ (unary V (suc z) (numberedTerm f' c' l' lifted lambda))) :
    D B Γ (programGraph fAbsDomain d ![numberedTerm f (rawCons d c) (suc l) bs es,w,r]) ∧
    D B Γ (eqn r (fAbsLambdaTerm f d c l lifted lambda)) ∧
    D B Γ (unary V (suc z) (numberedTerm f c l lifted lambda)) := by
  let q := numberedTerm f (rawCons d c) (suc l) bs es
  let xs : Fin 3 → OTerm α := ![q,w,r]
  have wanted := readSource (B := B) (Γ := Γ) f d c l bs es w r
  have hf := valueUnique (frameSlot 0 0) f' f xs run.head wanted.head
  have hd := valueUnique fAbsDomain d' d xs run.domain wanted.domain
  have hc := valueUnique fAbsCodomain c' c xs run.codomain wanted.codomain
  have hl := valueUnique fAbsLabel l' l xs run.lowerLabel wanted.label
  let lists := rawCons lifted (rawCons lambda z)
  have atLabel := consEq l' lists l lists hl ⟨refl lists⟩
  have atType := consEq c' _ c _ hc atLabel
  have atHead := consEq f' _ f _ hf atType
  have body : D B Γ (eqn (numberedTerm f' c' l' lifted lambda) (numberedTerm f c l lifted lambda)) :=
    consEq (numeral 5) _ (numeral 5) _ ⟨refl _⟩ atHead
  have lamTail := consEq (numberedTerm f' c' l' lifted lambda) z (numberedTerm f c l lifted lambda) z body ⟨refl z⟩
  have lamBody := consEq d' _ d _ hd lamTail
  obtain ⟨outer⟩ := consEq (numeral 2) _ (numeral 2) _ ⟨refl _⟩ lamBody
  obtain ⟨source⟩ := run.lambda
  exact ⟨wanted.domain,⟨trans source outer⟩,headTransport V (suc z) _ _ Fin.elim0 body typed⟩

theorem exact_FAbsLiteralBeta : FAbsLiteralBeta := by
  intro V H leaves B α Γ f d c l bs es w r arg goal q sourceZero argGood leaf use
  let xs : Fin 3 → OTerm α := ![q,w,r]
  apply programCases fAbsShiftedExtras xs goal
  intro β j Δ raised keep shifted
  simp only [xs,tripleInputsRename] at shifted
  have front := renameInto leaf j Δ keep
  simp only [bit,programRename,tripleInputsRename,sucRelabel,zRelabel] at front
  apply exact_FAbsClosedFrontOpen V leaves B β Δ (q.relabel j) (w.relabel j) (r.relabel j) (goal.relabel j) front
  intro γ k Θ newHead newDom newCod newLabel lifted lambda old stay _ literal parsedSource typedBody
  let m := k ∘ j
  have scope (p : Formula α) (mem : p ∈ Γ) : p.relabel m ∈ Θ := by
    simpa only [m,formulaRelabelComposition] using stay _ (keep p mem)
  let f₀ := f.relabel m
  let d₀ := d.relabel m
  let c₀ := c.relabel m
  let l₀ := l.relabel m
  let b₀ := bs.relabel m
  let e₀ := es.relabel m
  let w₀ := w.relabel m
  let r₀ := r.relabel m
  let a₀ := arg.relabel m
  let q₀ := numberedTerm f₀ (rawCons d₀ c₀) (suc l₀) b₀ e₀
  let raisedExtras := raised.relabel k
  have exactQ : (q.relabel j).relabel k = q₀ := by
    simp only [q,q₀,f₀,d₀,c₀,l₀,b₀,e₀,m,Term.relabel_relabel,numberedRename,rawConsRename,sucRelabel]
  have actual : FAbsLiteralReports B Θ q₀ w₀ r₀ newHead newDom newCod newLabel lifted lambda := by
    simpa only [exactQ,w₀,r₀,m,Term.relabel_relabel] using literal
  have oldParse : D B Θ (programGraph fAbsSourceExtras (suc old) ![q₀,w₀,r₀]) := by
    simpa only [exactQ,w₀,r₀,m,Term.relabel_relabel] using parsedSource
  have quality := align V f₀ d₀ c₀ l₀ b₀ e₀ w₀ r₀ newHead newDom newCod newLabel lifted lambda actual typedBody
  let tape : Fin 3 → OTerm γ := ![q₀,w₀,r₀]
  have prior := readSource (B := B) (Γ := Θ) f₀ d₀ c₀ l₀ b₀ e₀ w₀ r₀
  have shiftRead := renameInto shifted k Θ stay
  simp only [programRename,tripleInputsRename] at shiftRead
  have shiftedReport : D B Θ (programGraph fAbsShiftedExtras raisedExtras tape) := by
    simpa only [tape,raisedExtras,exactQ,w₀,r₀,m,Term.relabel_relabel] using shiftRead
  have oldRead := retape parser (frameSlot 4 0) (suc old) e₀ tape oldParse prior.extras
  have openBase := retape shiftArgsOne (frameSlot 3 0) lifted b₀ tape actual.shiftedBase prior.base
  have openExtra := retape shiftArgsOne (frameSlot 4 0) raisedExtras e₀ tape shiftedReport prior.extras
  have zero := renameInto sourceZero m Θ scope
  simp only [zeroShiftRaw,graph3Rename,zRelabel,sucRelabel,q,numberedRename,rawConsRename] at zero
  have argType := renameInto argGood m Θ scope
  simp only [unaryRename,sucRelabel,zRelabel] at argType
  rw [formulaRelabelComposition]
  apply exact_FAbsRawAppend B γ Θ q₀ w₀ r₀ d₀ raisedExtras lambda (goal.relabel m)
    quality.1 shiftedReport actual.appendedExtras actual.parsedExtras
  intro δ p Ξ liftedScratch binder lambdaScratch keep₀ liftedRead newCell appendRun lambdaRead
  let s := p ∘ m
  have keepSource (f : Formula α) (mem : f ∈ Γ) : f.relabel s ∈ Ξ := by
    simpa only [s,formulaRelabelComposition] using keep₀ _ (scope f mem)
  let sourceType := rawCons (d₀.relabel p) (c₀.relabel p)
  have data : FAbsBetaInputs V B Ξ (f₀.relabel p) sourceType (d₀.relabel p) (c₀.relabel p) (l₀.relabel p)
      (b₀.relabel p) (e₀.relabel p) (lifted.relabel p) (raisedExtras.relabel p) (lambda.relabel p) (a₀.relabel p)
      (old.relabel p) liftedScratch lambdaScratch binder := by
    refine ⟨?_,?_,?_,?_,liftedRead,lambdaRead,newCell,appendRun,?_,?_⟩
    · have read := renameInto zero p Ξ keep₀
      simp only [graph3Rename,zRelabel,sucRelabel,numberedRename,rawConsRename] at read
      exact read
    · simpa only [unaryRename] using renameInto openBase p Ξ keep₀
    · simpa only [unaryRename] using renameInto openExtra p Ξ keep₀
    · have read := renameInto oldRead p Ξ keep₀
      change D B Ξ ((parserGraph (suc old) e₀).relabel p) at read
      rw [parserRename,sucRelabel] at read
      exact read
    · simpa only [unaryRename,sucRelabel,zRelabel] using renameInto argType p Ξ keep₀
    · simpa only [unaryRename,sucRelabel,zRelabel,numberedRename] using renameInto quality.2.2 p Ξ keep₀
  rw [formulaRelabelComposition]
  apply exact_FAbsBetaOutput V H B δ Ξ (f₀.relabel p) sourceType (d₀.relabel p) (c₀.relabel p) (l₀.relabel p)
    (b₀.relabel p) (e₀.relabel p) (lifted.relabel p) (raisedExtras.relabel p) (lambda.relabel p) (a₀.relabel p)
    (old.relabel p) liftedScratch lambdaScratch binder (goal.relabel s) data
  intro ε t Ω inserted joined extraRaw retain single merged decoded beta
  let n := t ∘ s
  have all (φ : Formula α) (mem : φ ∈ Γ) : φ.relabel n ∈ Ω := by
    simpa only [n,formulaRelabelComposition] using retain _ (keepSource φ mem)
  have rawEq := renameInto quality.2.1 (t ∘ p) Ω (fun φ mem => by
    rw [← formulaRelabelComposition]
    exact retain _ (keep₀ φ mem))
  have priorParse := renameInto oldRead (t ∘ p) Ω (fun φ mem => by
    rw [← formulaRelabelComposition]
    exact retain _ (keep₀ φ mem))
  change D B Ω ((parserGraph (suc old) e₀).relabel (t ∘ p)) at priorParse
  simp only [parserRename,sucRelabel] at priorParse
  have eqNow : D B Ω (eqn (r.relabel n) (fAbsLambdaTerm (f.relabel n) (d.relabel n) (c.relabel n)
    (l.relabel n) ((lifted.relabel p).relabel t) ((lambda.relabel p).relabel t))) := by
    simp only [eqnRelabel,lambdaRename,r₀,f₀,d₀,c₀,l₀,n,s,Term.relabel_relabel,Function.comp_assoc] at rawEq ⊢
    exact rawEq
  rw [formulaRelabelComposition]
  exact use ε n Ω ((lifted.relabel p).relabel t) ((lambda.relabel p).relabel t) ((old.relabel p).relabel t)
    inserted joined extraRaw all eqNow
    (by simpa only [e₀,n,s,Term.relabel_relabel,Function.comp_assoc] using priorParse)
    (by simpa only [a₀,n,s,Term.relabel_relabel] using single) merged decoded
    (by simpa only [f₀,c₀,l₀,b₀,a₀,n,s,Term.relabel_relabel] using beta)

#print axioms exact_FAbsLiteralBeta

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralBetaProofV1
