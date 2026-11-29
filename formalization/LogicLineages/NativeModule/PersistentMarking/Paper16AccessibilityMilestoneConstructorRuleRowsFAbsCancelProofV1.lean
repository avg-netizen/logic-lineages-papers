module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsCancelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationRawProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationScopeProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceInversionSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsCancelProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCases)
open ID1Completion.InternalApplicationCertificateConstructors (graph3)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph3Rename)
open ID1Completion.InternalControlGraphSupportProof
  (programRename compositionValue projectionValue outputTransport valueUnique headTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm cancelSuc addZero)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalLiteralTypedContextMemoProof (selectedContextMemo)
open NumberedWindowInternalSparseFieldCell (cellTail)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (Reports unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationRawProofV1 (exact_OpenMatrixShiftCancellation)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationScopeProofV2 (exact_CancellationAtRawUse)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1 (exact_MatrixProjectedNumbered)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound matrixShiftValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftRaw)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixStage)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1 (shiftArgsOne)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsCancelTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_FAbsShiftArgsOneReport : FAbsShiftArgsOneReport := by
  intro B α Γ raw result selected
  let memo := selectedContextMemo (singletonMatrixStage matrixShiftBound)
  let read : Fin 3 → Program 1 := ![literal 1 1,constantZero 1,.projection 0]
  change D B Γ (programGraph (matrixArgumentValue matrixShiftBound) result ![suc z,z,raw])
  apply programCases memo ![suc z,z,raw] _
  intro β j Δ row keep actual
  simp only [tripleInputsRename,sucRelabel,zRelabel] at actual
  let tape := ![raw.relabel j]
  have nested : D B Δ (programGraph (.composition memo read) row tape) := by
    apply compositionValue memo read row tape ![suc z,z,raw.relabel j] actual
    intro i
    exact Fin.cases (literalGraph 1 tape) (Fin.cases (constantZeroValue tape)
      (Fin.cases (projectionValue 0 tape) (fun e => Fin.elim0 e))) i
  have reported := renameInto selected j Δ keep
  rw [unaryRename] at reported
  have value : D B Δ (unary cellTail (result.relabel j) row) := by
    apply compositionRecover cellTail (fun _ : Fin 1 => .composition memo read)
      (result.relabel j) tape ![row] reported
    intro i
    obtain rfl := Fin.eq_zero i
    exact nested
  simp only [programRename,tripleInputsRename,sucRelabel,zRelabel]
  apply compositionValue cellTail (fun _ : Fin 1 => memo) (result.relabel j)
    ![suc z,z,raw.relabel j] ![row] value
  intro i
  obtain rfl := Fin.eq_zero i
  exact actual

private theorem numberedFields (f ty l bs es : OTerm α) :
    Reports B Γ (numberedTerm f ty l bs es) cellTail [f,ty,l,bs,es] :=
  (packedNode (literal 1 5) (numeral 5) [f,ty,l,bs,es] (literalGraph 5 _)).2

theorem exact_FAbsZeroArgumentColumns : FAbsZeroArgumentColumns := by
  intro B α Γ f ty label bs es fixed
  let M := matrixArgumentValue matrixShiftBound
  let goal := shiftArgsReport bs z bs ⊓ shiftArgsReport es z es
  apply programCases M ![z,z,bs] goal
  intro β j Δ left keep leftRun
  simp only [tripleInputsRename,zRelabel] at leftRun
  apply programCases M ![z,z,es.relabel j] (goal.relabel j)
  intro γ k Θ right stay rightRun
  let m := k ∘ j
  have joined (φ : Formula α) (mem : φ ∈ Γ) : φ.relabel m ∈ Θ := by
    simpa only [m,formulaRelabelComposition] using stay _ (keep φ mem)
  let f' := f.relabel m
  let t' := ty.relabel m
  let l' := label.relabel m
  let a := bs.relabel m
  let b := es.relabel m
  let v := left.relabel k
  let raw := numberedTerm f' t' l' a b
  let image := numberedTerm f' t' l' v right
  have original := renameInto fixed m Θ joined
  simp only [zeroShiftRaw,graph3Rename,numberedRename,sucRelabel,zRelabel] at original
  have baseMemo : D B Θ (programGraph M v ![z,z,a]) := by
    have moved := renameInto leftRun k Θ stay
    simpa only [programRename,tripleInputsRename,zRelabel,Term.relabel_relabel,m] using moved
  have extrasMemo : D B Θ (programGraph M right ![z,z,b]) := by
    simpa only [tripleInputsRename,zRelabel,Term.relabel_relabel,m] using rightRun
  have shifted : D B Θ (programGraph matrixShiftValue (suc image) ![z,z,raw]) :=
    exact_MatrixProjectedNumbered matrixShiftBound B γ Θ z z f' t' l' a b v right baseMemo extrasMemo
  obtain ⟨eq⟩ := valueUnique matrixShiftValue (suc raw) (suc image) ![z,z,raw] original shifted
  have invert := symm (cancelSuc eq)
  have atRaw := numberedFields (B:=B) (Γ:=Θ) f' t' l' a b
  have atImage := numberedFields (B:=B) (Γ:=Θ) f' t' l' v right
  have knownBase : D B Θ (unary (field 3) v raw) :=
    headTransport (field 3) v image raw ![] ⟨invert⟩ atImage.2.2.2.1
  have knownExtra : D B Θ (unary (field 4) right raw) :=
    headTransport (field 4) right image raw ![] ⟨invert⟩ atImage.2.2.2.2.1
  have sameBase := valueUnique (field 3) v a ![raw] knownBase atRaw.2.2.2.1
  have sameExtra := valueUnique (field 4) right b ![raw] knownExtra atRaw.2.2.2.2.1
  obtain ⟨zBase⟩ := outputTransport M v a ![z,z,a] sameBase baseMemo
  obtain ⟨zExtra⟩ := outputTransport M right b ![z,z,b] sameExtra extrasMemo
  rw [formulaRelabelComposition]
  change D B Θ ((shiftArgsReport bs z bs).relabel m ⊓ (shiftArgsReport es z es).relabel m)
  simp only [shiftArgsReport,graph3Rename,zRelabel]
  exact ⟨Derivation.conjunctionIntroduction zBase zExtra⟩

private theorem cancelArgs (H : Program 2) (arg raw raised : OTerm α)
    (high : D B Γ (shiftArgsReport raised (suc z) raw)) (low : D B Γ (shiftArgsReport raw z raw)) :
    D B Γ (graph3 (matrixArgumentValue (boundInstance H)) raw arg z raised) := by
  have both := exact_OpenMatrixShiftCancellation H B α Γ raw
  obtain ⟨rule⟩ := exact_CancellationAtRawUse H raw arg z z raised raw both
  obtain ⟨upper⟩ := high
  obtain ⟨lower⟩ := low
  let depth : OTerm α := OrdinaryArithmetic.addTerm z z
  let P := matrixArgumentValue (boundInstance H)
  have result : D B Γ (graph3 P raw arg depth raised) :=
    ⟨Derivation.implicationElimination (Derivation.conjunctionRight rule)
      (Derivation.conjunctionIntroduction upper lower)⟩
  unfold graph3 programGraph at result ⊢
  apply graphInputTransport B α 3 Γ _ raw ![arg,depth,raised] ![arg,z,raised] _ result
  intro i
  rw [onEquality]
  exact Fin.cases ⟨refl arg⟩
    (Fin.cases ⟨addZero z⟩ (Fin.cases ⟨refl raised⟩ (fun j => Fin.elim0 j))) i

theorem exact_FAbsCancelArgumentColumns : FAbsCancelArgumentColumns := by
  intro H B α Γ f ty l bs es bs' es' arg native left right
  have previous := exact_FAbsZeroArgumentColumns B α Γ f ty l bs es native
  obtain ⟨base⟩ := cancelArgs H arg bs bs' (exact_FAbsShiftArgsOneReport B α Γ bs bs' left) (andL previous)
  obtain ⟨extras⟩ := cancelArgs H arg es es' (exact_FAbsShiftArgsOneReport B α Γ es es' right) (andR previous)
  exact ⟨Derivation.conjunctionIntroduction base extras⟩

#print axioms exact_FAbsShiftArgsOneReport
#print axioms exact_FAbsZeroArgumentColumns
#print axioms exact_FAbsCancelArgumentColumns

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsCancelProofV1
