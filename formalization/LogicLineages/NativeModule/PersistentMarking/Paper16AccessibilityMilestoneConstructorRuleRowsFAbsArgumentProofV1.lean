module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsExtraProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue programRename projectionValue outputTransport)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalQuotientComparisonProof (orLeft orRight)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel z suc zRelabel sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename moveReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesArgumentProofV2 (exact_ConstructorArgumentCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsProofV1 (exact_BagMemberArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (scratchBag constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2 (compareRecover)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted compareValues)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsExtraProofV1 (exact_FAbsExtraOrigin)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsExtraTargetsV1 (fAbsExtraCover)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR wk hyp)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem withBags (i : Program 1) (L : Program 3) (types : List Nat) (extra : Bool)
    (target x fresh a b d : OTerm α)
    (held : Nonempty (Derivation B Γ (programGraph (fAbsArgumentsCheck i L types) (suc z) ![target,x,fresh])))
    (used : Nonempty (Derivation B Γ (unary (scratchBag i L types extra) b target)))
    (old : Nonempty (Derivation B Γ (unary (scratchBag i L types extra) d x)))
    (member : Nonempty (Derivation B Γ (memberGraph b a))) :
    Nonempty (Derivation B Γ
      (programGraph (constructorArgument i L types) (suc z) ![x,a] ⊔ eqn fresh a)) := by
  let p := scratchBag i L types extra
  let xs : Fin 3 → OTerm α := ![target,x,fresh]
  have checked := conjunctionRecover (fAbsBaseCheck i L types) (fAbsExtrasCheck i L types) xs held
  cases extra
  · let cmp := compareValues equalityTest (scratchBag i L types false)
    have same : Nonempty (Derivation B Γ (Accepted cmp target x)) := by
      apply compositionRecover cmp ![.projection 0,.projection 1] (suc z) xs ![target,x] (andL checked)
      intro j
      exact Fin.cases (projectionValue 0 xs) (Fin.cases (projectionValue 1 xs) (fun k => Fin.elim0 k)) j
    obtain ⟨equal⟩ :=
      equalityOfAcceptance b d (compareRecover equalityTest (scratchBag i L types false) target x b d same used old)
    have source : Nonempty (Derivation B Γ (unary (scratchBag i L types false) b x)) :=
      outputTransport (scratchBag i L types false) d b ![x] ⟨symm equal⟩ old
    obtain ⟨before⟩ := exact_BagMemberArgument i L types false B α Γ x b a source member
    exact ⟨orLeft before⟩
  · let p := scratchBag i L types true
    have targetCode : Nonempty (Derivation B Γ (programGraph (.composition p (fun _ => .projection 0)) b xs)) := by
      apply compositionValue p (fun _ => .projection 0) b xs ![target] used
      intro j
      obtain rfl := Fin.eq_zero j
      exact projectionValue 0 xs
    have oldCode : Nonempty (Derivation B Γ (programGraph (.composition p (fun _ => .projection 1)) d xs)) := by
      apply compositionValue p (fun _ => .projection 1) d xs ![x] old
      intro j
      obtain rfl := Fin.eq_zero j
      exact projectionValue 1 xs
    have cover : Nonempty (Derivation B Γ (programGraph fAbsExtraCover (suc z) ![b,d,fresh])) := by
      apply compositionRecover fAbsExtraCover
        ![.composition p (fun _ => .projection 0),.composition p (fun _ => .projection 1),.projection 2]
        (suc z) xs ![b,d,fresh] (andR checked)
      intro j
      exact Fin.cases targetCode (Fin.cases oldCode
        (Fin.cases (projectionValue 2 xs) (fun k => Fin.elim0 k))) j
    have origin := exact_FAbsExtraOrigin B α Γ b d fresh a cover member
    apply stationaryCases origin
    · have oldMember : Nonempty (Derivation B (memberGraph d a :: Γ) (memberGraph d a)) := hyp
      obtain ⟨found⟩ := exact_BagMemberArgument i L types true B α (memberGraph d a :: Γ) x d a (wk old) oldMember
      exact ⟨orLeft found⟩
    · exact ⟨orRight (Derivation.hypothesis List.mem_cons_self)⟩

theorem exact_FAbsArgumentOrigin : FAbsArgumentOrigin := by
  intro i L types B α Γ target x fresh a check accepted
  let f := constructorArgument i L types
  apply exact_ConstructorArgumentCases i L types B α Γ target a
    (programGraph f (suc z) ![x,a] ⊔ eqn fresh a) accepted
  intro extra β j Δ b keep used member
  let p := scratchBag i L types extra
  let T := target.relabel j
  let X := x.relabel j
  let U := fresh.relabel j
  let A := a.relabel j
  change Nonempty (Derivation B Δ
    ((programGraph f (suc z) ![x,a]).relabel j ⊔ (eqn fresh a).relabel j))
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel,eqnRelabel]
  have held := renameInto check j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at held
  apply programCases p ![X] (programGraph f (suc z) ![X,A] ⊔ eqn U A)
  intro γ k Θ d retain old
  rw [inputsRename] at old
  change Nonempty (Derivation B Θ
    ((programGraph f (suc z) ![X,A]).relabel k ⊔ (eqn U A).relabel k))
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel,eqnRelabel]
  have still := renameInto held k Θ retain
  simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at still
  have found := renameInto member k Θ retain
  rw [graphRename] at found
  exact withBags i L types extra (T.relabel k) (X.relabel k) (U.relabel k) (A.relabel k)
    (b.relabel k) d still (moveReport k Θ retain p b T used) old found

#print axioms exact_FAbsArgumentOrigin

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentProofV1
