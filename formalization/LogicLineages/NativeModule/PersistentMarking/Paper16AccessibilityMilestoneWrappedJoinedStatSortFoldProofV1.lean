module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatSortTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatSortSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.Continuation20261114.ArgumentEntryCount.InternalProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.SixSol20261113.Erasure.SortWeightedFoldProof

/-! Frozen 49538cd6. The two actual entry-count branches add the
corresponding equality-indicator weight in the original object calculus. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatSortFoldProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalAdditionLawsProof (add leftZero leftSuccessor)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique outputTransport)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalListInduction (atCode atIndex constructors constructorBody premises)
open ID1Completion.InternalListInductionProof (actualOriginalListInductionAtCode)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (formulaCases)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (trans congSuc)
open ID1Completion.SourceComputabilityCompletion.Continuation20261114.ArgumentEntryCount
open ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof (equalityReject)
open ID1Completion.SourceComputabilityCompletion.SixSol20261113.Erasure.SortWeightedDefinitions (weighted)
open ID1Completion.SourceComputabilityCompletion.SixSol20261113.Erasure.SortWeightedFoldProof (consValue)
open NumberedWindowInternalLiteralCount (entryCount entryStep)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk mp impI andI)
open Paper16AccessibilityMilestoneWrappedJoinedStatSortSyntaxProofV1
open Paper16AccessibilityMilestoneWrappedJoinedStatSortTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem finTwo (a b : OTerm α) :
    (Fin.cons a (Fin.cons b Fin.elim0) : Fin 2 → OTerm α) = ![a,b] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

private theorem numeralZero : SourceComputabilityFormulaSupportProof.numeral (α := α) 0 = z := rfl

private theorem countNil (key : OTerm α) : D B Γ (programGraph entryCount z ![z,key]) := by
  simpa only [graph2,finTwo,entryCount,entryStep,count,step,numeralZero] using InternalProof.internalNil B α Γ key

private theorem baseRow : D B Γ (entryRow z) := by
  apply entryIntro z
  intro β j Δ key result _
  rw [zRelabel]
  change D B Δ (entryClause z key result)
  unfold entryClause
  apply impI
  let scope := programGraph entryCount result ![z,key] :: Δ
  have own : D B scope (programGraph entryCount result ![z,key]) := hyp
  have same := valueUnique entryCount z result ![z,key] (countNil key) own
  have weightedNil : D B scope (programGraph (weighted statEntryWeight) z ![z,key]) := by
    simpa only [finTwo] using
      (ID1Completion.SourceComputabilityCompletion.SixSol20261113.Erasure.SortWeightedFoldProof.nilValue
        (body := B) (Delta := scope) statEntryWeight (Fin.cons key Fin.elim0))
  exact outputTransport _ z result ![z,key] same weightedNil

private theorem atCell (raw head tail key result sub : OTerm α)
    (cell : D B Γ (consGraph raw head tail))
    (run : D B Γ (programGraph entryCount result ![raw,key]))
    (prior : D B Γ (entryRow tail))
    (tailCount : D B Γ (programGraph entryCount sub ![tail,key])) :
    D B Γ (programGraph (weighted statEntryWeight) result ![raw,key]) := by
  let psi := programGraph (weighted statEntryWeight) result ![raw,key]
  have tailWeight := mp (entryUse tail key sub prior) tailCount
  apply formulaCases (eqn head key) psi
  · let scope := eqn head key :: Γ
    have eq : D B scope (eqn head key) := hyp
    have expected : D B scope (programGraph entryCount (suc sub) ![raw,key]) := by
      simpa only [graph2,finTwo,entryCount,entryStep,count,step] using
        InternalProof.internalEqualCons B α scope raw head tail key sub (wk cell)
          (by simpa only [graph2,finTwo,entryCount,entryStep,count,step] using wk tailCount) eq
    have full : D B scope (programGraph (weighted statEntryWeight) (add (suc z) sub) ![raw,key]) := by
      simpa only [finTwo] using consValue statEntryWeight raw head tail (suc z) sub
        (Fin.cons key Fin.elim0) (wk cell) (equalityOfEqual head key eq)
        (by simpa only [finTwo] using wk tailWeight)
    have same := valueUnique entryCount (suc sub) result ![raw,key] expected (wk run)
    have addOne : Derivation B scope (eqn (add (suc z) sub) (suc sub)) :=
      trans (leftSuccessor z sub) (congSuc (leftZero sub))
    exact outputTransport _ (add (suc z) sub) result ![raw,key]
      (same.map (fun e => trans addOne e)) full
  · let scope := (eqn head key).not :: Γ
    have neq : D B scope (eqn head key).not := hyp
    have expected : D B scope (programGraph entryCount sub ![raw,key]) := by
      simpa only [graph2,finTwo,entryCount,entryStep,count,step] using
        InternalProof.internalUnequalCons B α scope raw head tail key sub (wk cell)
          (by simpa only [graph2,finTwo,entryCount,entryStep,count,step] using wk tailCount) neq
    have full : D B scope (programGraph (weighted statEntryWeight) (add z sub) ![raw,key]) := by
      simpa only [finTwo] using consValue statEntryWeight raw head tail z sub
        (Fin.cons key Fin.elim0) (wk cell) (equalityReject head key neq)
        (by simpa only [finTwo] using wk tailWeight)
    have same := valueUnique entryCount sub result ![raw,key] expected (wk run)
    have zeroAdd : Derivation B scope (eqn (add z sub) sub) := leftZero sub
    exact outputTransport _ (add z sub) result ![raw,key] (same.map (fun e => trans zeroAdd e)) full

private theorem consRow (raw head tail : OTerm α) (cell : D B Γ (consGraph raw head tail))
    (prior : D B Γ (entryRow tail)) : D B Γ (entryRow raw) := by
  apply entryIntro raw
  intro β j Δ key result keep
  have c := renameInto cell j Δ keep
  rw [consGraphRename] at c
  have p := renameInto prior j Δ keep
  rw [entryRowRename] at p
  let n := raw.relabel j
  let d := tail.relabel j
  let toe := programGraph entryCount result ![n,key]
  let goal := programGraph (weighted statEntryWeight) result ![n,key]
  change D B Δ (toe.imp goal)
  apply impI
  let scope := toe :: Δ
  have whole : D B scope toe := hyp
  have c' : D B scope (consGraph n (head.relabel j) d) := wk c
  have prev : D B scope (entryRow d) := wk p
  apply programCases entryCount ![d,key] goal
  intro γ k Ω sub stay tk
  rw [binaryInputsRename] at tk
  rw [programRename,binaryInputsRename]
  have c'' := renameInto c' k Ω stay
  rw [consGraphRename] at c''
  have prev' := renameInto prev k Ω stay
  rw [entryRowRename] at prev'
  have observed := renameInto whole k Ω stay
  simp only [toe,programRename,binaryInputsRename] at observed
  exact atCell (n.relabel k) ((head.relabel j).relabel k) (d.relabel k)
    (key.relabel k) (result.relabel k) sub c'' observed prev' tk

private theorem stepRow : D B Γ (constructors (entryMotive (α := α))) := by
  apply actualFiniteUniversalIntroduction B α 3 Γ (constructorBody (entryMotive (α := α)))
  let n : OTerm (α ⊕ Fin 3) := .var (.inr 0)
  let head : OTerm (α ⊕ Fin 3) := .var (.inr 1)
  let tail : OTerm (α ⊕ Fin 3) := .var (.inr 2)
  let H := consGraph n head tail
  let Ξ := Γ.map (fun f => f.relabel (Sum.inl : α → α ⊕ Fin 3))
  change D B Ξ (H.imp ((atIndex (entryMotive (α := α)) 2).imp (atIndex (entryMotive (α := α)) 0)))
  rw [entryAtIndex,entryAtIndex]
  apply impI
  apply impI
  exact consRow n head tail (wk hyp) hyp

theorem exact_OpenStatEntryWeight : OpenStatEntryWeight := by
  intro B α Γ code key count run
  have base : D B Γ (atCode (entryMotive (α := α)) z) := by
    rw [entryAtCode]
    exact baseRow
  have all := actualOriginalListInductionAtCode B α Γ (entryMotive (α := α)) code (andI base stepRow)
  rw [entryAtCode] at all
  exact mp (entryUse code key count all) run

#print axioms exact_OpenStatEntryWeight

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatSortFoldProofV1
