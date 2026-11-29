module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFocusBoundTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusZeroReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusAdvanceProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunLiftOwnProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphExtensionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureLogicProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Frozen target SHA-256 `2e9e4d1e3ce95c4e2a01a0d9809ed5c53c77036a06a253f570d3b97b800334e1`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFocusBoundProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof
open ID1Completion.InternalControlGraphSupportProof (equalEqn outputTransport programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst)
open ID1Completion.InternalRecursionClosureLogicProof (closedApply)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst conjunctionSubst liftedEmbedding)
open ID1Completion.InternalRecursionGraphSyntaxProof (liftSubst witnessLift)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb eqn eqnSubst eqnRelabel bindTerm bindEmbedding nextEmbedding nextTerm suc sucSubst sucRelabel z zRelabel varBind)
open ID1Completion.InternalTagArithmeticSupportProof (natInduction refl symm trans)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof (rawConsSubst)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (weakStrictTrans)
open ID1Completion.InternalQuotientComparisonProof (zeroLessSuccessor)
open ID1Completion.InternalQuotientComparisonSyntaxProof (orderSubst)
open ID1Completion.InternalRecursionGraphExtensionSupportProof (successorOrder)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderLeft orderRight strictTrans)
open NumberedWindowInternalSparseRawRunLiftOwnProof (headLess tailLess)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePair (fieldCons pairTerm)
open NumberedWindowInternalSparsePairChecks (exact_OpenFieldConsInjective)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneCommonTupleContextFocusAdvanceProofV1 (exact_OpenContextFocusSuccessorParts)
open Paper16AccessibilityMilestoneCommonTupleContextFocusZeroReadProofV1 (exact_OpenContextFocusZeroParts)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (contextFocus)
open Paper16AccessibilityMilestoneSharedExchangeContextFocusBoundTargetsV2

attribute [local irreducible] programGraph

private def focusBoundClause {α : Type} (index left right a b : OTerm α) : Formula α :=
  (programGraph contextFocus (rawCons a b) ![index,left,right]).imp (contextFocusBounds index left right a b)

private def focusBoundValues {α : Type} (index : OTerm α) (v : Fin 4 → OTerm α) : Formula α :=
  focusBoundClause index (v 0) (v 1) (v 2) (v 3)

private def focusBoundMatrix {α : Type} (index : OTerm α) : Formula (α ⊕ Fin 4) :=
  focusBoundValues (index.relabel Sum.inl) (fun i => .var (.inr i))

private def focusBoundRow {α : Type} (index : OTerm α) : Formula α :=
  allBlock (focusBoundMatrix index)

private theorem inputSubst {α β : Type} (x y z : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 3 => ((![x,y,z] : Fin 3 → OTerm α) i).subst ts) =
      ![x.subst ts,y.subst ts,z.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i

private theorem valuesSubst {α β : Type} (index : OTerm α) (v : Fin 4 → OTerm α) (ts : α → OTerm β) :
    (focusBoundValues index v).subst (fun x => emb (ts x)) =
      focusBoundValues (index.subst ts) (fun i => (v i).subst ts) := by
  simp only [focusBoundValues,focusBoundClause,impSubst,conjunctionSubst,programSubst,inputSubst,rawConsSubst,contextFocusBounds,orderSubst]

private theorem rowSubst {α β : Type} (index : OTerm α) (ts : α → OTerm β) :
    (focusBoundRow index).subst (fun x => emb (ts x)) = focusBoundRow (index.subst ts) := by
  unfold focusBoundRow focusBoundMatrix
  rw [allBlockSubst,liftedEmbedding]
  simp only [valuesSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

private theorem rowRename {α β : Type} (index : OTerm α) (j : α → β) :
    (focusBoundRow index).relabel j = focusBoundRow (index.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (focusBoundRow index).subst (fun x => emb (.var (j x))) = _
  rw [rowSubst,← termRelabelAsSubst]

private theorem matrixWitness {α : Type} (index : OTerm α) (v : Fin 4 → OTerm α) :
    (focusBoundMatrix index).subst (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
      focusBoundValues index v := by
  have context : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var v a)) := by
    funext a
    cases a <;> rfl
  unfold focusBoundMatrix
  rw [context,valuesSubst]
  simp only [witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]

private theorem rowInstantiate {α : Type} (index : OTerm (α ⊕ Fin 1)) (t : OTerm α) :
    instantiate (focusBoundRow index) (emb t) = focusBoundRow (index.subst (bindTerm t)) := by
  rw [instantiate,bindEmbedding,rowSubst]

private theorem rowSuccessor {α : Type} (index : OTerm (α ⊕ Fin 1)) :
    successorInstance (focusBoundRow index) = focusBoundRow (index.subst nextTerm) := by
  rw [successorInstance,nextEmbedding,rowSubst]

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem rowUse (index : OTerm α) (v : Fin 4 → OTerm α)
    (held : D B Γ (focusBoundRow index)) : D B Γ (focusBoundValues index v) := by
  have result := actualFiniteUniversalElimination B α 4 Γ (focusBoundMatrix index) (fun i => emb (v i)) held
  rwa [matrixWitness] at result

private theorem rowIntro (index : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (v : Fin 4 → OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (focusBoundValues (index.relabel j) v)) :
    D B Γ (focusBoundRow index) := by
  unfold focusBoundRow
  apply actualFiniteUniversalIntroduction B α 4 Γ
  let j : α → α ⊕ Fin 4 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  exact step (α ⊕ Fin 4) j Δ (fun i => .var (.inr i))
    (fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩)

private theorem cellCoordinates (a b x y : OTerm α)
    (same : D B Γ (eqn (rawCons a b) (rawCons x y))) :
    D B Γ (eqn a x ⊓ eqn b y) := by
  have moved := outputTransport fieldCons (rawCons x y) (rawCons a b) ![x,y] (same.map symm) (consGraph x y)
  have inj := exact_OpenFieldConsInjective B α (rawCons a b) a b x y
  simp only [equalEqn] at inj
  obtain ⟨first⟩ := consGraph (body := B) (Γ := Γ) a b
  obtain ⟨second⟩ := moved
  exact closedApply inj ⟨Derivation.conjunctionIntroduction first second⟩

private theorem atZero (left right a b : OTerm α)
    (focus : D B Γ (programGraph contextFocus (rawCons a b) ![z,left,right])) :
    D B Γ (contextFocusBounds z left right a b) := by
  apply exact_OpenContextFocusZeroParts B α Γ left right (pairTerm a b)
    (contextFocusBounds z left right a b) focus
  intro β j Δ x y tail keep shapeL shapeR packed
  have fields : D B Δ (eqn (rawCons (a.relabel j) (b.relabel j)) (rawCons x y)) := by
    have moved : D B Δ (eqn ((rawCons a b).relabel j) (rawCons x y)) := by
      simpa only [rawCons,sucRelabel] using packed
    rwa [rawConsRename] at moved
  obtain ⟨coords⟩ := cellCoordinates (a.relabel j) (b.relabel j) x y fields
  obtain ⟨l⟩ := shapeL
  obtain ⟨r⟩ := shapeR
  obtain ⟨hx⟩ := headLess (body := B) (Γ := Δ) x tail
  obtain ⟨hy⟩ := headLess (body := B) (Γ := Δ) y tail
  simp only [contextFocusBounds,conjunctionRename,orderRename,zRelabel]
  exact andI
    ⟨orderRight _ (symm l) (orderLeft _ (symm (Derivation.conjunctionLeft coords)) hx)⟩
    (andI ⟨orderRight _ (symm r) (orderLeft _ (symm (Derivation.conjunctionRight coords)) hy)⟩
      (andI ⟨orderRight _ (symm l) (zeroLessSuccessor (pairTerm x tail))⟩
        ⟨orderRight _ (symm r) (zeroLessSuccessor (pairTerm y tail))⟩))

private theorem atSuccessor (index left right a b : OTerm α) (ih : D B Γ (focusBoundRow index))
    (focus : D B Γ (programGraph contextFocus (rawCons a b) ![suc index,left,right])) :
    D B Γ (contextFocusBounds (suc index) left right a b) := by
  apply exact_OpenContextFocusSuccessorParts B α Γ index left right (pairTerm a b)
    (contextFocusBounds (suc index) left right a b) focus
  intro β j Δ head lTail rTail keep shapeL shapeR lower
  have next := renameInto ih j Δ keep
  rw [rowRename] at next
  obtain ⟨rule⟩ := rowUse (index.relabel j) ![lTail,rTail,a.relabel j,b.relabel j] next
  have now : D B Δ (programGraph contextFocus (rawCons (a.relabel j) (b.relabel j))
      ![index.relabel j,lTail,rTail]) := by
    have moved : D B Δ (programGraph contextFocus ((rawCons a b).relabel j)
        ![index.relabel j,lTail,rTail]) := by
      simpa only [rawCons,sucRelabel] using lower
    rwa [rawConsRename] at moved
  obtain ⟨run⟩ := now
  have prior : D B Δ (contextFocusBounds (index.relabel j) lTail rTail (a.relabel j) (b.relabel j)) :=
    ⟨Derivation.implicationElimination rule run⟩
  obtain ⟨l⟩ := shapeL
  obtain ⟨r⟩ := shapeR
  obtain ⟨lt⟩ := tailLess (body := B) (Γ := Δ) head lTail
  obtain ⟨rt⟩ := tailLess (body := B) (Γ := Δ) head rTail
  have lowL : D B Δ (ltF lTail (left.relabel j)) := ⟨orderRight _ (symm l) lt⟩
  have lowR : D B Δ (ltF rTail (right.relabel j)) := ⟨orderRight _ (symm r) rt⟩
  have a' : D B Δ (ltF (a.relabel j) lTail) := andL prior
  have b' : D B Δ (ltF (b.relabel j) rTail) := andL (andR prior)
  have li : D B Δ (ltF (index.relabel j) lTail) := andL (andR (andR prior))
  have ri : D B Δ (ltF (index.relabel j) rTail) := andR (andR (andR prior))
  simp only [contextFocusBounds,conjunctionRename,orderRename,sucRelabel]
  exact andI (strictTrans _ _ _ a' lowL)
    (andI (strictTrans _ _ _ b' lowR)
      (andI (weakStrictTrans _ _ _ (successorOrder _ _ li) lowL)
        (weakStrictTrans _ _ _ (successorOrder _ _ ri) lowR)))

private theorem rowZero : D B Γ (focusBoundRow z) := by
  apply rowIntro z
  intro β j Δ v keep
  rw [zRelabel]
  let t := programGraph contextFocus (rawCons (v 2) (v 3)) ![z,v 0,v 1]
  have h : Derivation B (t :: Δ) t := Derivation.hypothesis List.mem_cons_self
  obtain ⟨result⟩ := atZero (v 0) (v 1) (v 2) (v 3) ⟨h⟩
  exact ⟨Derivation.implicationIntroduction result⟩

private theorem rowStep (index : OTerm α) (ih : D B Γ (focusBoundRow index)) :
    D B Γ (focusBoundRow (suc index)) := by
  apply rowIntro (suc index)
  intro β j Δ v keep
  rw [sucRelabel]
  let t := programGraph contextFocus (rawCons (v 2) (v 3)) ![suc (index.relabel j),v 0,v 1]
  have keep' : ∀ f ∈ Γ, f.relabel j ∈ t :: Δ := fun f mem => List.mem_cons_of_mem _ (keep f mem)
  have next := renameInto ih j (t :: Δ) keep'
  rw [rowRename] at next
  have h : Derivation B (t :: Δ) t := Derivation.hypothesis List.mem_cons_self
  obtain ⟨result⟩ := atSuccessor (index.relabel j) (v 0) (v 1) (v 2) (v 3) next ⟨h⟩
  exact ⟨Derivation.implicationIntroduction result⟩

private theorem allRows (index : OTerm α) : D B Γ (focusBoundRow index) := by
  let theta : Formula (α ⊕ Fin 1) := focusBoundRow (.var (.inr 0))
  have base : D B Γ (instantiate theta (emb z)) := by
    simpa only [theta,rowInstantiate,varBind] using (rowZero (B := B) (Γ := Γ))
  have step : D B (theta :: Γ.map weaken) (successorInstance theta) := by
    have next := rowStep (B := B) (Γ := theta :: Γ.map weaken) (.var (.inr (0 : Fin 1)))
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    simpa only [theta,rowSuccessor,nextTerm,FirstOrder.Language.Term.subst,Sum.elim_inr] using next
  obtain ⟨start⟩ := base
  obtain ⟨advance⟩ := step
  have result := Derivation.universalElimination (emb index) (natInduction theta start advance)
  simpa only [theta,rowInstantiate,varBind] using (Nonempty.intro result)

theorem exact_OpenContextFocusBounds : OpenContextFocusBounds := by
  intro B α Γ index left right a b focus
  obtain ⟨rule⟩ := rowUse index ![left,right,a,b] (allRows index)
  obtain ⟨live⟩ := focus
  exact ⟨Derivation.implicationElimination rule live⟩

#print axioms exact_OpenContextFocusBounds

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFocusBoundProofV1
