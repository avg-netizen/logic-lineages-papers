module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationScopeProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermReportProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceInversionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique outputTransport)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl cancelSuc)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermReportProofV1 (exact_MatrixTermReportCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationScopeProofV2
  (exact_CancellationEarlierRaw exact_CancellationAtRawUse cancellationAtRawRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1

attribute [local irreducible] programGraph

theorem matrixColumnReportRename {α β : Type} (term : Bool) (bound : Program 3)
    (input depth raw out : OTerm α) (j : α → β) :
    (matrixColumnReport term bound input depth raw out).relabel j =
      matrixColumnReport term bound (input.relabel j) (depth.relabel j) (raw.relabel j) (out.relabel j) := by
  cases term <;>
    simp only [matrixColumnReport,Bool.false_eq_true,if_false,if_true,programRename,
      tripleInputsRename,sucRelabel]

theorem exact_MatrixColumnReports : MatrixColumnReports := by
  intro term bound B α Γ input depth raw goal use
  cases term with
  | false =>
    apply programCases (matrixArgumentValue bound) ![input,depth,raw] goal
    intro β j Δ out keep report
    simp only [tripleInputsRename] at report
    exact use β j Δ out keep report
  | true =>
    exact exact_MatrixTermReportCases bound B α Γ input depth raw goal
      (fun β j Δ row out keep selected head report => use β j Δ out keep report)

private theorem preserved {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (term : Bool) (H : Program 2) (raw arg amount cutoff raised expected : OTerm α)
    (atRaw : D B Γ (Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationTargetsV2.cancellationAtRaw H raw))
    (hi : D B Γ (matrixColumnReport term matrixShiftBound (suc amount) cutoff raw raised))
    (lo : D B Γ (matrixColumnReport term matrixShiftBound amount cutoff raw expected)) :
    D B Γ (matrixColumnReport term (boundInstance H) arg
      (OrdinaryArithmetic.addTerm amount cutoff) raised expected) := by
  obtain ⟨rules⟩ := exact_CancellationAtRawUse H raw arg amount cutoff raised expected atRaw
  obtain ⟨h⟩ := hi
  obtain ⟨l⟩ := lo
  cases term with
  | false => exact ⟨Derivation.implicationElimination (Derivation.conjunctionRight rules)
      (Derivation.conjunctionIntroduction h l)⟩
  | true => exact ⟨Derivation.implicationElimination (Derivation.conjunctionLeft rules)
      (Derivation.conjunctionIntroduction h l)⟩

theorem exact_MatrixCancellationChild : MatrixCancellationChild := by
  intro term H B α Γ raw child arg amount cutoff goal smaller earlier use
  have inductionAt := exact_CancellationEarlierRaw H raw child smaller earlier
  apply exact_MatrixColumnReports term matrixShiftBound B α Γ (suc amount) cutoff child goal
  intro β j Δ raised keep high
  simp only [sucRelabel] at high
  apply exact_MatrixColumnReports term matrixShiftBound B β Δ (amount.relabel j) (cutoff.relabel j)
    (child.relabel j) (goal.relabel j)
  intro γ k Θ expected stay low
  let n := k ∘ j
  have across : ∀ f ∈ Γ, f.relabel n ∈ Θ := by
    intro f mem
    simpa only [n,formulaRelabelComposition] using stay _ (keep f mem)
  have source := renameInto inductionAt n Θ across
  rw [cancellationAtRawRename] at source
  have h := renameInto high k Θ stay
  simp only [matrixColumnReportRename,sucRelabel,Term.relabel_relabel] at h
  have l : D B Θ (matrixColumnReport term matrixShiftBound (amount.relabel n)
      (cutoff.relabel n) (child.relabel n) expected) := by
    simpa only [n,Term.relabel_relabel] using low
  have done := preserved term H (child.relabel n) (arg.relabel n) (amount.relabel n)
    (cutoff.relabel n) (raised.relabel k) expected source h l
  rw [formulaRelabelComposition]
  exact use γ n Θ (raised.relabel k) expected across h l done

private theorem replaceRaw {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (Q : Program 3) (arg depth old updated out : OTerm α)
    (equal : D B Γ (eqn old updated))
    (run : D B Γ (programGraph Q out ![arg,depth,old])) :
    D B Γ (programGraph Q out ![arg,depth,updated]) := by
  unfold programGraph at run ⊢
  apply graphInputTransport B α 3 Γ _ out ![arg,depth,old] ![arg,depth,updated] _ run
  intro i
  rw [onEquality]
  exact Fin.cases ⟨refl arg⟩ (Fin.cases ⟨refl depth⟩ (Fin.cases equal (fun j => Fin.elim0 j))) i

theorem exact_MatrixCancellationParent : MatrixCancellationParent := by
  intro term H B α Γ raw arg amount cutoff hi lo raised expected actualHi actualLo combined observedHi observedLo
  let depth := OrdinaryArithmetic.addTerm amount cutoff
  cases term with
  | false =>
    let P := matrixArgumentValue matrixShiftBound
    let Q := matrixArgumentValue (boundInstance H)
    have sameIn := valueUnique P hi raised ![suc amount,cutoff,raw] actualHi observedHi
    have sameOut := valueUnique P lo expected ![amount,cutoff,raw] actualLo observedLo
    exact outputTransport Q lo expected ![arg,depth,raised] sameOut
      (replaceRaw Q arg depth hi raised lo sameIn combined)
  | true =>
    let P := singletonMatrixValue matrixShiftBound
    let Q := singletonMatrixValue (boundInstance H)
    have sameIn := (valueUnique P (suc hi) (suc raised) ![suc amount,cutoff,raw] actualHi observedHi).map cancelSuc
    have sameOut := valueUnique P (suc lo) (suc expected) ![amount,cutoff,raw] actualLo observedLo
    exact outputTransport Q (suc lo) (suc expected) ![arg,depth,raised] sameOut
      (replaceRaw Q arg depth hi raised (suc lo) sameIn combined)

#print axioms exact_MatrixColumnReports
#print axioms exact_MatrixCancellationChild
#print axioms exact_MatrixCancellationParent

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
