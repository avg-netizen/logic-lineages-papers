module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsInstanceTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsFreshProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextComputabilityProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelUseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsNeutralProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsInstanceProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction)
open ID1Completion.InternalControlGraphSupportProof (projectionValue programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.SourcePresentation (sourceBody)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneConstructorInductionSyntaxV2 (argumentsRename)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (lexBelow)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (expectedLabelEarlier)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextComputabilityProofV2 (sourceArgumentComputable)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentProofV1 (exact_FAbsArgumentOrigin)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentTargetsV1 (fAbsArgumentsCheck)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsFreshProofV2 (exact_FAbsFreshComputable)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsInstanceTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelUseProofV1 (exact_EarlierFromLabelGate)
open Paper16AccessibilityMilestoneConstructorRuleRowsNeutralProofV1 (exact_EarlierConstructorComputable)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
  (andL andR wk hyp impI conjunctionIntro typedRename computableRename)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (argumentsOn argumentsMatrix argumentOf typedOn)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp)

attribute [local irreducible] programGraph

theorem exact_FAbsInstanceComputable : FAbsInstanceComputable := by
  intro S K W A c P Q slot bf ef σ τ listed headEq argEq belowEq
    α Γ x u y args prior sourceTyped sourceComp carrier typed tested
  let B := sourceBody A.presentation c
  let d := dCore A.scalar A.path permutation
  let p := windowApp A
  let h := chosenH A.probes W
  let types := K.map encodeTy
  let xs : Fin 3 → OTerm α := ![y,x,u]
  let check := fAbsArgumentsCheck A.scalar slot types
  have outer := conjunctionRecover (fAbsInstancePrior Q) (conjunction fAbsInstanceHead check) xs tested
  have inner := conjunctionRecover fAbsInstanceHead check xs (andR outer)
  have earlier : D A.presentation c Γ (Accepted (expectedLabelEarlier Q) y x) := by
    apply compositionRecover (expectedLabelEarlier Q) ![.projection 0,.projection 1]
      (suc z) xs ![y,x] (andL outer)
    intro i
    exact Fin.cases (projectionValue 0 xs) (Fin.cases (projectionValue 1 xs) (fun k => Fin.elim0 k)) i
  have below : D A.presentation c Γ (lexBelow Q y x) := by
    simpa only [lexBelow,belowEq,Accepted,d] using exact_EarlierFromLabelGate Q d bf ef B α Γ y x earlier
  have head : D A.presentation c Γ (atom P.head y) := by
    rw [headEq]
    apply compositionRecover constructorHead (fun _ => .projection 0) (suc z) xs ![y] (andL inner)
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 0 xs
  have targetArgs : D A.presentation c Γ (argumentsOn A P y) := by
    apply conjunctionIntro
    intro f found
    obtain ⟨t,tIn,rfl⟩ := List.mem_map.mp found
    obtain ⟨ρ,present,rfl⟩ := List.mem_map.mp tIn
    apply actualFiniteUniversalIntroduction B α 1 Γ (argumentsMatrix p h P (formulaType ρ) y)
    let j : α → α ⊕ Fin 1 := Sum.inl
    let a : OTerm (α ⊕ Fin 1) := .var (.inr 0)
    let premise := argumentOf P (y.relabel j) a ⊓ typedOn A ρ a
    let Δ := premise :: Γ.map (fun f => f.relabel j)
    have keep (f : Formula α) (found : f ∈ Γ) : f.relabel j ∈ Δ :=
      List.mem_cons_of_mem premise (List.mem_map.mpr ⟨f,found,rfl⟩)
    have data : D A.presentation c Δ premise := hyp
    have checked := renameInto (andR inner) j Δ keep
    simp only [programRename,tripleInputsRename,sucRelabel,zRelabel,xs] at checked
    have argument : D A.presentation c Δ
        (programGraph (constructorArgument A.scalar slot types) (suc z) ![y.relabel j,a]) := by
      simpa only [premise,argumentOf,argEq,types] using andL data
    have origin := exact_FAbsArgumentOrigin A.scalar slot types B _ Δ
      (y.relabel j) (x.relabel j) (u.relabel j) a checked argument
    have known := renameInto args j Δ keep
    rw [argumentsRename] at known
    have givenType := renameInto sourceTyped j Δ keep
    rw [typedRename] at givenType
    have given := renameInto sourceComp j Δ keep
    rw [computableRename] at given
    apply impI
    apply stationaryCases origin
    · let sourceMember := programGraph (constructorArgument A.scalar slot types) (suc z) ![x.relabel j,a]
      have checkedMember : D A.presentation c (sourceMember :: Δ) sourceMember := hyp
      have member : D A.presentation c (sourceMember :: Δ) (argumentOf P (x.relabel j) a) := by
        rw [argumentOf,argEq]
        exact checkedMember
      exact sourceArgumentComputable A c P ρ present (x.relabel j) a (wk known) member (wk (andR data))
    · exact exact_FAbsFreshComputable S K W A c σ ρ _ _
        (u.relabel j) a (wk givenType) (wk (andR data)) hyp (wk given)
  exact exact_EarlierConstructorComputable S K W A c P Q τ listed α Γ x y
    prior carrier head targetArgs below typed

#print axioms exact_FAbsInstanceComputable

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsInstanceProofV1
