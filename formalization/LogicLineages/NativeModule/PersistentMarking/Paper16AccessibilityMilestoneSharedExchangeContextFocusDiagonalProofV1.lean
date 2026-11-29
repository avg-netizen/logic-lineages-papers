module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFocusDiagonalTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusZeroReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusAdvanceProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictForkRetapeProof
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

/-! Frozen target SHA-256 `62575eb4a82740c461f6f713edbbade48d6353f53d57e336300c1ce2aa2f3067`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFocusDiagonalProofV1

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
open NumberedWindowInternalLiteralStrictForkRetapeProof (exact_OpenStrictArrowRetape)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePair (fieldCons pairTerm)
open NumberedWindowInternalSparsePairChecks (exact_OpenFieldConsInjective)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneCommonTupleContextFocusAdvanceProofV1 (exact_OpenContextFocusSuccessorParts)
open Paper16AccessibilityMilestoneCommonTupleContextFocusZeroReadProofV1 (exact_OpenContextFocusZeroParts)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (contextFocus)
open Paper16AccessibilityMilestoneSharedExchangeContextFocusDiagonalTargetsV1

attribute [local irreducible] programGraph

private def diagonalClause {α : Type} (index left right a b : OTerm α) : Formula α :=
  (programGraph contextFocus (rawCons a b) ![index,left,right] ⊓ eqn a b).imp (eqn left right)

private def diagonalValues {α : Type} (index : OTerm α) (v : Fin 4 → OTerm α) : Formula α :=
  diagonalClause index (v 0) (v 1) (v 2) (v 3)

private def diagonalMatrix {α : Type} (index : OTerm α) : Formula (α ⊕ Fin 4) :=
  diagonalValues (index.relabel Sum.inl) (fun i => .var (.inr i))

private def diagonalRow {α : Type} (index : OTerm α) : Formula α :=
  allBlock (diagonalMatrix index)

private theorem inputSubst {α β : Type} (x y z : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 3 => ((![x,y,z] : Fin 3 → OTerm α) i).subst ts) =
      ![x.subst ts,y.subst ts,z.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i

private theorem valuesSubst {α β : Type} (index : OTerm α) (v : Fin 4 → OTerm α) (ts : α → OTerm β) :
    (diagonalValues index v).subst (fun x => emb (ts x)) =
      diagonalValues (index.subst ts) (fun i => (v i).subst ts) := by
  simp only [diagonalValues,diagonalClause,impSubst,conjunctionSubst,programSubst,inputSubst,rawConsSubst,eqnSubst]

private theorem rowSubst {α β : Type} (index : OTerm α) (ts : α → OTerm β) :
    (diagonalRow index).subst (fun x => emb (ts x)) = diagonalRow (index.subst ts) := by
  unfold diagonalRow diagonalMatrix
  rw [allBlockSubst,liftedEmbedding]
  simp only [valuesSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

private theorem rowRename {α β : Type} (index : OTerm α) (j : α → β) :
    (diagonalRow index).relabel j = diagonalRow (index.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (diagonalRow index).subst (fun x => emb (.var (j x))) = _
  rw [rowSubst,← termRelabelAsSubst]

private theorem matrixWitness {α : Type} (index : OTerm α) (v : Fin 4 → OTerm α) :
    (diagonalMatrix index).subst (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
      diagonalValues index v := by
  have context : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var v a)) := by
    funext a
    cases a <;> rfl
  unfold diagonalMatrix
  rw [context,valuesSubst]
  simp only [witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]

private theorem rowInstantiate {α : Type} (index : OTerm (α ⊕ Fin 1)) (t : OTerm α) :
    instantiate (diagonalRow index) (emb t) = diagonalRow (index.subst (bindTerm t)) := by
  rw [instantiate,bindEmbedding,rowSubst]

private theorem rowSuccessor {α : Type} (index : OTerm (α ⊕ Fin 1)) :
    successorInstance (diagonalRow index) = diagonalRow (index.subst nextTerm) := by
  rw [successorInstance,nextEmbedding,rowSubst]

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem rowUse (index : OTerm α) (v : Fin 4 → OTerm α)
    (held : D B Γ (diagonalRow index)) : D B Γ (diagonalValues index v) := by
  have result := actualFiniteUniversalElimination B α 4 Γ (diagonalMatrix index) (fun i => emb (v i)) held
  rwa [matrixWitness] at result

private theorem rowIntro (index : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (v : Fin 4 → OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (diagonalValues (index.relabel j) v)) :
    D B Γ (diagonalRow index) := by
  unfold diagonalRow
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

private theorem joinCons (left right a b s t : OTerm α)
    (shapeL : D B Γ (eqn left (rawCons a s))) (shapeR : D B Γ (eqn right (rawCons b t)))
    (heads : D B Γ (eqn a b)) (tails : D B Γ (eqn s t)) :
    D B Γ (eqn left right) := by
  obtain ⟨l⟩ := shapeL
  obtain ⟨r⟩ := shapeR
  obtain ⟨joined⟩ := exact_OpenStrictArrowRetape a s b t heads tails
  exact ⟨trans l (trans joined (symm r))⟩

private theorem atZero (left right a b : OTerm α)
    (focus : D B Γ (programGraph contextFocus (rawCons a b) ![z,left,right]))
    (same : D B Γ (eqn a b)) : D B Γ (eqn left right) := by
  apply exact_OpenContextFocusZeroParts B α Γ left right (pairTerm a b) (eqn left right) focus
  intro β j Δ x y tail keep shapeL shapeR packed
  have fields : D B Δ (eqn (rawCons (a.relabel j) (b.relabel j)) (rawCons x y)) := by
    have moved : D B Δ (eqn ((rawCons a b).relabel j) (rawCons x y)) := by
      simpa only [rawCons,sucRelabel] using packed
    rwa [rawConsRename] at moved
  obtain ⟨coords⟩ := cellCoordinates (a.relabel j) (b.relabel j) x y fields
  have same' := renameInto same j Δ keep
  simp only [eqnRelabel] at same'
  obtain ⟨ab⟩ := same'
  have head : D B Δ (eqn x y) := ⟨trans (symm (Derivation.conjunctionLeft coords))
    (trans ab (Derivation.conjunctionRight coords))⟩
  rw [eqnRelabel]
  exact joinCons (left.relabel j) (right.relabel j) x y tail tail shapeL shapeR head ⟨refl tail⟩

private theorem atSuccessor (index left right a b : OTerm α) (ih : D B Γ (diagonalRow index))
    (focus : D B Γ (programGraph contextFocus (rawCons a b) ![suc index,left,right]))
    (same : D B Γ (eqn a b)) : D B Γ (eqn left right) := by
  apply exact_OpenContextFocusSuccessorParts B α Γ index left right (pairTerm a b) (eqn left right) focus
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
  have same' := renameInto same j Δ keep
  simp only [eqnRelabel] at same'
  obtain ⟨run⟩ := now
  obtain ⟨ab⟩ := same'
  have result : D B Δ (eqn lTail rTail) :=
    ⟨Derivation.implicationElimination rule (Derivation.conjunctionIntroduction run ab)⟩
  rw [eqnRelabel]
  exact joinCons (left.relabel j) (right.relabel j) head head lTail rTail shapeL shapeR ⟨refl head⟩ result

private theorem rowZero : D B Γ (diagonalRow z) := by
  apply rowIntro z
  intro β j Δ v keep
  rw [zRelabel]
  let t := programGraph contextFocus (rawCons (v 2) (v 3)) ![z,v 0,v 1] ⊓ eqn (v 2) (v 3)
  have h : Derivation B (t :: Δ) t := Derivation.hypothesis List.mem_cons_self
  obtain ⟨result⟩ := atZero (v 0) (v 1) (v 2) (v 3)
    ⟨Derivation.conjunctionLeft h⟩ ⟨Derivation.conjunctionRight h⟩
  exact ⟨Derivation.implicationIntroduction result⟩

private theorem rowStep (index : OTerm α) (ih : D B Γ (diagonalRow index)) :
    D B Γ (diagonalRow (suc index)) := by
  apply rowIntro (suc index)
  intro β j Δ v keep
  rw [sucRelabel]
  let t := programGraph contextFocus (rawCons (v 2) (v 3)) ![suc (index.relabel j),v 0,v 1] ⊓ eqn (v 2) (v 3)
  have keep' : ∀ f ∈ Γ, f.relabel j ∈ t :: Δ := fun f mem => List.mem_cons_of_mem _ (keep f mem)
  have next := renameInto ih j (t :: Δ) keep'
  rw [rowRename] at next
  have h : Derivation B (t :: Δ) t := Derivation.hypothesis List.mem_cons_self
  obtain ⟨result⟩ := atSuccessor (index.relabel j) (v 0) (v 1) (v 2) (v 3) next
    ⟨Derivation.conjunctionLeft h⟩ ⟨Derivation.conjunctionRight h⟩
  exact ⟨Derivation.implicationIntroduction result⟩

private theorem allRows (index : OTerm α) : D B Γ (diagonalRow index) := by
  let theta : Formula (α ⊕ Fin 1) := diagonalRow (.var (.inr 0))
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

theorem exact_ContextFocusDiagonal : ContextFocusDiagonal := by
  intro B α Γ index left right a b focus same
  obtain ⟨rule⟩ := rowUse index ![left,right,a,b] (allRows index)
  obtain ⟨live⟩ := focus
  obtain ⟨ab⟩ := same
  exact ⟨Derivation.implicationElimination rule (Derivation.conjunctionIntroduction live ab)⟩

#print axioms exact_ContextFocusDiagonal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFocusDiagonalProofV1
