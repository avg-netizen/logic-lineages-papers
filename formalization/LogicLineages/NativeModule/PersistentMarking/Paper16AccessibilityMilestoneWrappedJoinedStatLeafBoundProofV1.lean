module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLeafBoundTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPairingSumBoundsArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionCancellationProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairReverseBoundsArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof

/-! Frozen target a45056553cdaeaa7427b448a77f321401131ae44788f7fe1517ac89258993bd7. Original full-language dense-list induction. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLeafBoundProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb bindTerm bindEmbedding liftBind varBind suc sucSubst z zRelabel sucRelabel)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding)
open ID1Completion.InternalRawListRecursion (recGraph)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalQuotientComparisonSyntaxProof (orderSubst)
open ID1Completion.InternalQuotientComparisonProof (zeroLessSuccessor equalToNext)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalAdditionLawsProof (add leftZero)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (weakStrictTrans)
open ID1Completion.InternalPairingSumBoundsArithmeticProof (addWeakRight)
open ID1Completion.InternalTagArithmeticSupportProof (congSuc)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderLeft strictWeakTrans strictTrans)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open SourceComputabilityFormulaSupportProof (numeral)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderRight rightSuccessor)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (weakTrans)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalListInduction (atCode atIndex constructorBody constructors premises)
open ID1Completion.InternalListInductionProof (actualOriginalListInductionAtCode)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (addOne)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph statLambdaWrap)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1 (statLambdaWrapRename exact_OpenStatLambdaWrapCons exact_StatLambdaWrapRows)
open Paper16AccessibilityMilestoneRawDepthChildProofV1 (exact_PackedRawFieldBound)
open Paper16AccessibilityMilestoneWrappedJoinedStatLeafBoundTargetsV1
attribute [local irreducible] programGraph

private def clause {α : Type} (code leaf out : OTerm α) : Formula α :=
  (statLambdaWrapGraph out code leaf).imp (ltF leaf (suc out))
private def matrix {α : Type} (code leaf : OTerm α) : Formula (α ⊕ Fin 1) :=
  clause (code.relabel Sum.inl) (leaf.relabel Sum.inl) (.var (.inr 0))
private def row {α : Type} (code leaf : OTerm α) : Formula α := allBlock (matrix code leaf)

private theorem clauseSubst {α β : Type} (code leaf out : OTerm α) (ts : α → OTerm β) :
    (clause code leaf out).subst (fun a => emb (ts a)) =
      clause (code.subst ts) (leaf.subst ts) (out.subst ts) := by
  simp only [clause,impSubst,statLambdaWrapGraph,recGraph,programSubst,consTermSubst,emptySubst,orderSubst,sucSubst]
private theorem rowSubst {α β : Type} (code leaf : OTerm α) (ts : α → OTerm β) :
    (row code leaf).subst (fun a => emb (ts a)) = row (code.subst ts) (leaf.subst ts) := by
  unfold row matrix
  rw [allBlockSubst,liftedEmbedding]
  simp only [clauseSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]
private theorem rowRename {α β : Type} (code leaf : OTerm α) (j : α → β) :
    (row code leaf).relabel j = row (code.relabel j) (leaf.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (row code leaf).subst (fun a => emb (.var (j a))) = _
  rw [rowSubst]
  simp only [← termRelabelAsSubst]
private theorem matrixWitness {α : Type} (code leaf out : OTerm α) :
    (matrix code leaf).subst (Sum.elim FirstOrder.Language.Term.var (fun _ : Fin 1 => emb out)) =
      clause code leaf out := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun _ : Fin 1 => emb out) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var (fun _ : Fin 1 => out) a)) := by
    funext a
    cases a <;> rfl
  unfold matrix
  rw [he,clauseSubst]
  simp only [witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]

private abbrev invariant {α : Type} (leaf : OTerm α) : Formula (α ⊕ Fin 1) :=
  row (.var (.inr 0)) (leaf.relabel Sum.inl)
private theorem invariantCode {α : Type} (leaf code : OTerm α) :
    atCode (invariant leaf) code = row code leaf := by
  rw [atCode,instantiate,bindEmbedding]
  change (row (.var (.inr 0)) (leaf.relabel Sum.inl)).subst _ = _
  rw [rowSubst]
  simp only [liftBind,varBind]
private theorem invariantIndex {α : Type} (leaf : OTerm α) (i : Fin 3) :
    atIndex (invariant leaf) i = row (.var (.inr i)) (leaf.relabel Sum.inl) := by
  unfold atIndex
  change (row (.var (.inr 0)) (leaf.relabel Sum.inl)).relabel _ = _
  rw [rowRename]
  simp only [FirstOrder.Language.Term.relabel_relabel,FirstOrder.Language.Term.relabel] <;> rfl

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
private theorem rowUse (code leaf out : OTerm α) (held : D B Γ (row code leaf)) : D B Γ (clause code leaf out) := by
  have use := actualFiniteUniversalElimination B α 1 Γ (matrix code leaf) (fun _ => emb out) held
  rw [matrixWitness] at use
  exact use
private theorem rowIntro (code leaf : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (out : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (clause (code.relabel j) (leaf.relabel j) out)) :
    D B Γ (row code leaf) := by
  unfold row
  apply actualFiniteUniversalIntroduction B α 1 Γ
  let j : α → α ⊕ Fin 1 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  exact step (α ⊕ Fin 1) j Δ (.var (.inr 0)) (fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩)

private theorem baseRow (leaf : OTerm α) : D B Γ (row z leaf) := by
  apply rowIntro z leaf
  intro β j Δ out keep
  rw [zRelabel]
  let x := leaf.relabel j
  let P := statLambdaWrapGraph out z x
  let Ω := P :: Δ
  have found : D B Ω P := ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨same⟩ := valueUnique statLambdaWrap out x (Fin.cons z (Fin.cons x Fin.elim0))
    found ((exact_StatLambdaWrapRows B β Ω).1 x)
  exact ⟨Derivation.implicationIntroduction (equalToNext (symm same))⟩

private theorem consRow (n d t leaf : OTerm α) (cell : D B Γ (consGraph n d t))
    (previous : D B Γ (row t leaf)) : D B Γ (row n leaf) := by
  apply rowIntro n leaf
  intro β j Δ out keep
  have c := renameInto cell j Δ keep
  rw [consGraphRename] at c
  have earlier := renameInto previous j Δ keep
  rw [rowRename] at earlier
  let H := statLambdaWrapGraph out (n.relabel j) (leaf.relabel j)
  have result : D B (H :: Δ) (ltF (leaf.relabel j) (suc out)) := by
    apply exact_OpenStatLambdaWrapCons B β (H :: Δ) (n.relabel j) (d.relabel j) (t.relabel j)
      (leaf.relabel j) out _ (addOne H c) ⟨Derivation.hypothesis List.mem_cons_self⟩
    intro γ k Ω inner stay child equal
    rw [orderRename,sucRelabel]
    have before := renameInto (addOne H earlier) k Ω stay
    rw [rowRename] at before
    obtain ⟨rule⟩ := rowUse ((t.relabel j).relabel k) ((leaf.relabel j).relabel k) inner before
    obtain ⟨child⟩ := child
    let x := (leaf.relabel j).relabel k
    let dom := (d.relabel j).relabel k
    have tailBound : D B Ω (ltF x (suc inner)) :=
      ⟨Derivation.implicationElimination rule child⟩
    have bodyBound : D B Ω (ltF inner (rawLambdaTerm dom inner)) :=
      exact_PackedRawFieldBound B γ Ω (numeral 2) [dom,inner] inner (by simp)
    obtain ⟨lower⟩ := weakStrictTrans x inner (rawLambdaTerm dom inner) tailBound bodyBound
    obtain ⟨same⟩ := equal
    exact rightSuccessor x (out.relabel k) ⟨orderRight x (symm same) lower⟩
  obtain ⟨result⟩ := result
  exact ⟨Derivation.implicationIntroduction result⟩

private theorem constructorsAt (leaf : OTerm α) : D B Γ (constructors (invariant leaf)) := by
  apply actualFiniteUniversalIntroduction B α 3 Γ (constructorBody (invariant leaf))
  let j : α → α ⊕ Fin 3 := Sum.inl
  let n : OTerm (α ⊕ Fin 3) := .var (.inr 0)
  let d : OTerm (α ⊕ Fin 3) := .var (.inr 1)
  let t : OTerm (α ⊕ Fin 3) := .var (.inr 2)
  let C := consGraph n d t
  let R := row t (leaf.relabel j)
  let Δ := R :: C :: Γ.map (fun f => f.relabel j)
  change D B (Γ.map (fun f => f.relabel j))
    (C.imp ((atIndex (invariant leaf) 2).imp (atIndex (invariant leaf) 0)))
  simp only [invariantIndex]
  obtain ⟨done⟩ := consRow (B := B) (Γ := Δ) n d t (leaf.relabel j)
    ⟨Derivation.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  exact ⟨Derivation.implicationIntroduction (Derivation.implicationIntroduction done)⟩

theorem exact_OpenStatWrappedLeafBound : OpenStatWrappedLeafBound := by
  intro B α Γ binders leaf out held
  have base : D B Γ (atCode (invariant leaf) z) := by
    rw [invariantCode]
    exact baseRow leaf
  obtain ⟨base⟩ := base
  obtain ⟨step⟩ := constructorsAt leaf
  have original : D B Γ (premises (invariant leaf)) := ⟨Derivation.conjunctionIntroduction base step⟩
  have all := actualOriginalListInductionAtCode B α Γ (invariant leaf) binders original
  rw [invariantCode] at all
  obtain ⟨use⟩ := rowUse binders leaf out all
  obtain ⟨held⟩ := held
  exact ⟨Derivation.implicationElimination use held⟩
theorem exact_OpenStatStampCapBound : OpenStatStampCapBound := by
  intro B α Γ binders head stored stamp bs es out cap wrapped below
  let leaf := labelOutput head stored stamp bs es
  have stampLess : D B Γ (ltF stamp leaf) :=
    exact_PackedRawFieldBound B α Γ (numeral 5) [head,stored,stamp,bs,es] stamp (by simp)
  have leafWeak := exact_OpenStatWrappedLeafBound B α Γ binders leaf out wrapped
  exact strictTrans stamp out cap (strictWeakTrans stamp leaf out stampLess leafWeak) below

theorem exact_OpenStatPositiveGapBound : OpenStatPositiveGapBound := by
  intro B α Γ low high extra cap equation bound
  let gap := suc extra
  obtain ⟨sum⟩ := addWeakRight z low gap (show D B Γ (ltF z (suc low)) from ⟨zeroLessSuccessor low⟩)
  have atSum : D B Γ (ltF gap (suc (add low gap))) := ⟨orderLeft _ (leftZero gap) sum⟩
  obtain ⟨same⟩ := equation
  obtain ⟨gapBound⟩ := atSum
  have weak : D B Γ (ltF gap (suc high)) := ⟨orderRight _ (congSuc (symm same)) gapBound⟩
  exact weakStrictTrans gap high cap weak bound

#print axioms exact_OpenStatWrappedLeafBound
#print axioms exact_OpenStatStampCapBound
#print axioms exact_OpenStatPositiveGapBound

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLeafBoundProofV1
