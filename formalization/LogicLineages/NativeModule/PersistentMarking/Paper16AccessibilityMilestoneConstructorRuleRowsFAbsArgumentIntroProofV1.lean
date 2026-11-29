module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentIntroTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardIntroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectSourcePartitionRawGraphProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentIntroProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue conjunctionAccept)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalApplicationValidityStackAppend (append)
open ID1Completion.InternalControlGraphSupportProof (projectionValue compositionValue programRename)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalDirectSourcePartitionRawGraphProof (keepThrough)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchAppendOpenChecks (fromLeft fromRight)
open NumberedWindowInternalScratchAppendOpenSyntaxProof (appendRename)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof (headMember)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (scratchBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted compareValues)
open Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroProofV2 (compareValueAccepted)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardIntroProofV1 (exact_OpenCopyGuardIntro)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1 (allCopyRelations)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentIntroTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsExtraTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem unionMember (old fresh single union child : OTerm α)
    (one : D B Γ (consGraph single fresh z))
    (appended : D B Γ (appendGraph union old single))
    (origin : D B Γ (memberGraph old child ⊔ eqn fresh child)) :
    D B Γ (memberGraph union child) := by
  apply stationaryCases origin
  · exact fromLeft old single union child (wk appended)
      (show D B (memberGraph old child :: Γ) (memberGraph old child) from hyp)
  · have equal : D B (eqn fresh child :: Γ) (eqn fresh child) := hyp
    obtain ⟨eq⟩ := equal
    exact fromRight old single union child (wk appended)
      (headMember single fresh z child (wk one) ⟨symm eq⟩)

private theorem fromExactAppend (extra old fresh single union : OTerm α)
    (one : D B Γ (consGraph single fresh z)) (joined : D B Γ (appendGraph union old single))
    (held : ExtraImageOrigin B Γ extra old fresh) :
    D B Γ (programGraph fAbsExtraCover (suc z) ![extra,old,fresh]) := by
  let xs : Fin 3 → OTerm α := ![extra,old,fresh]
  let makeOne : Fin 2 → Program 3 := ![.projection 2,constantZero 3]
  have singleValue : D B Γ (programGraph (.composition consCode makeOne) single xs) := by
    apply compositionValue consCode makeOne single xs ![fresh,z] one
    intro j
    exact Fin.cases (projectionValue 2 xs) (Fin.cases (constantZeroValue xs) (fun k => Fin.elim0 k)) j
  let makeUnion : Fin 2 → Program 3 := ![.projection 1,.composition consCode makeOne]
  have appendValue : D B Γ (programGraph appendFresh union xs) := by
    apply compositionValue append makeUnion union xs ![old,single] joined
    intro j
    exact Fin.cases (projectionValue 1 xs) (Fin.cases singleValue (fun k => Fin.elim0 k)) j
  have test : D B Γ (programGraph (allCopyRelations memberOfUnion) (suc z) ![extra,union]) := by
    apply exact_OpenCopyGuardIntro memberOfUnion B α Γ extra union
    intro β j Δ child keep member
    let S := single.relabel j
    let U := union.relabel j
    have s := renameInto one j Δ keep
    rw [consGraphRename,zRelabel] at s
    have a := renameInto joined j Δ keep
    rw [appendRename] at a
    have m := unionMember (old.relabel j) (fresh.relabel j) S U child s a (held β j Δ child keep member)
    let tape : Fin 2 → OTerm β := ![child,U]
    apply compositionValue scratchMember ![.projection 1,.projection 0] (suc z) tape ![U,child] m
    intro k
    exact Fin.cases (projectionValue 1 tape) (Fin.cases (projectionValue 0 tape) (fun i => Fin.elim0 i)) k
  apply compositionValue (allCopyRelations memberOfUnion) ![.projection 0,appendFresh]
    (suc z) xs ![extra,union] test
  intro k
  exact Fin.cases (projectionValue 0 xs) (Fin.cases appendValue (fun i => Fin.elim0 i)) k

theorem exact_FAbsExtraIntro : FAbsExtraIntro := by
  intro B α Γ extra old fresh held
  let goal := programGraph fAbsExtraCover (suc z) ![extra,old,fresh]
  apply programCases consCode ![fresh,z] goal
  intro β j Δ single keep one
  simp only [binaryInputsRename,zRelabel] at one
  simp only [goal,programRename,tripleInputsRename,sucRelabel,zRelabel]
  let Y := extra.relabel j
  let X := old.relabel j
  let U := fresh.relabel j
  apply programCases append ![X,single] (programGraph fAbsExtraCover (suc z) ![Y,X,U])
  intro γ k Θ union retain joined
  rw [binaryInputsRename] at joined
  simp only [programRename,tripleInputsRename,sucRelabel,zRelabel]
  have one' := renameInto one k Θ retain
  simp only [programRename,binaryInputsRename,zRelabel] at one'
  apply fromExactAppend (Y.relabel k) (X.relabel k) (U.relabel k) (single.relabel k) union one' joined
  intro η l Ψ child preserve member
  have keep' := keepThrough j k keep retain
  have keep'' := keepThrough (k ∘ j) l keep' preserve
  have hit : D B Ψ (memberGraph (extra.relabel (l ∘ (k ∘ j))) child) := by
    simpa only [Y,Term.relabel_relabel] using member
  simpa only [X,U,Term.relabel_relabel] using held η (l ∘ (k ∘ j)) Ψ child keep'' hit

private theorem readAt (p : Program 1) (k : Fin 3) (tape : Fin 3 → OTerm α) (out : OTerm α)
    (held : D B Γ (unary p out (tape k))) :
    D B Γ (programGraph (.composition p (fun _ : Fin 1 => .projection k)) out tape) := by
  apply compositionValue p (fun _ : Fin 1 => .projection k) out tape ![tape k] held
  intro i
  obtain rfl := Fin.eq_zero i
  exact projectionValue k tape

theorem exact_FAbsArgumentsIntro : FAbsArgumentsIntro := by
  intro i slot types B α Γ y x fresh base extra old baseX baseY oldE newE origin
  let xs : Fin 3 → OTerm α := ![y,x,fresh]
  let b := scratchBag i slot types false
  let e := scratchBag i slot types true
  have same : D B Γ (Accepted (compareValues equalityTest b) y x) :=
    compareValueAccepted equalityTest b base base baseY baseX (equalitySelf base)
  have bTest : D B Γ (programGraph (fAbsBaseCheck i slot types) (suc z) xs) := by
    apply compositionValue (compareValues equalityTest b) ![.projection 0,.projection 1]
      (suc z) xs ![y,x] same
    intro k
    exact Fin.cases (projectionValue 0 xs) (Fin.cases (projectionValue 1 xs) (fun i => Fin.elim0 i)) k
  have cover := exact_FAbsExtraIntro B α Γ extra old fresh origin
  have eTest : D B Γ (programGraph (fAbsExtrasCheck i slot types) (suc z) xs) := by
    apply compositionValue fAbsExtraCover
      ![.composition e (fun _ => .projection 0),.composition e (fun _ => .projection 1),.projection 2]
      (suc z) xs ![extra,old,fresh] cover
    intro k
    exact Fin.cases (readAt e 0 xs extra newE) (Fin.cases (readAt e 1 xs old oldE)
      (Fin.cases (projectionValue 2 xs) (fun i => Fin.elim0 i))) k
  exact conjunctionAccept (fAbsBaseCheck i slot types) (fAbsExtrasCheck i slot types) xs bTest eTest

#print axioms exact_FAbsExtraIntro
#print axioms exact_FAbsArgumentsIntro

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentIntroProofV1
