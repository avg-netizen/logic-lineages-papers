module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScanCompleteProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof

/-! Feed the original bounded scan's verified choice to the exact
multiset comparator graph.
Target SHA-256 45305eec3d6223b6eb01352ec86c4e18b35a68f20058b49f9a08bb7c3fb6d681. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsBoundedIntroProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (compositionValue programRename)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (moveReport)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2 (atEndpointValue)
open Paper16AccessibilityMilestoneConstructorCoordinatesScanTargetsV2
open Paper16AccessibilityMilestoneConstructorCoordinatesScanCompleteProofV2 (exact_ScanCompleteBelowBound)
open Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR hyp)

attribute [local irreducible] programGraph

theorem exact_MultisetEarlierFromBound : MultisetEarlierFromBound := by
  intro d coord fuel B α Γ x' x dst src bound witness left right budget cert checked
  obtain ⟨found⟩ := exact_ScanCompleteBelowBound d B α Γ bound src dst witness cert checked
  let j : α → α ⊕ Fin 1 := Sum.inl
  let w : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let H := goodScanBinder d bound src dst
  let Δ := H :: Γ.map weaken
  let l := x'.relabel j
  let r := x.relabel j
  let m := src.relabel j
  let m' := dst.relabel j
  let n := bound.relabel j
  let xs : Fin 2 → OTerm (α ⊕ Fin 1) := ![l,r]
  have eligible (f : Formula α) (hf : f ∈ Γ) : f.relabel j ∈ Δ :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,hf,rfl⟩)
  have values : Nonempty (Derivation B Δ (goodScanRow d n m m' w)) := hyp
  have size : Nonempty (Derivation B Δ (programGraph fuel n xs)) := by
    have moved := renameInto budget j Δ eligible
    simpa only [programRename,binaryInputsRename,l,r,n,xs] using moved
  have a := atEndpointValue coord 1 xs m (moveReport j Δ eligible coord src x right)
  have b := atEndpointValue coord 0 xs m' (moveReport j Δ eligible coord dst x' left)
  let run : Program 2 := .composition (scanWitness d) ![fuel,atEndpoint coord 1,atEndpoint coord 0]
  have ran : Nonempty (Derivation B Δ (programGraph run (suc w) xs)) := by
    apply compositionValue (scanWitness d) ![fuel,atEndpoint coord 1,atEndpoint coord 0]
      (suc w) xs ![n,m,m'] (andL values)
    intro i
    exact Fin.cases size (Fin.cases a (Fin.cases b (fun k => Fin.elim0 k))) i
  have selected : Nonempty (Derivation B Δ (programGraph (chosenWitness d coord fuel) w xs)) := by
    change Nonempty (Derivation B Δ (programGraph (.composition predecessor ![run]) w xs))
    apply compositionValue predecessor ![run] w xs ![suc w] (predecessorSuccessor w)
    intro i
    obtain rfl := Fin.eq_zero i
    exact ran
  have obtained : Nonempty (Derivation B Δ (Accepted (multisetEarlier d coord fuel) l r)) := by
    apply compositionValue d ![atEndpoint coord 1,chosenWitness d coord fuel,atEndpoint coord 0]
      (suc z) xs ![m,w,m'] (andR values)
    intro i
    exact Fin.cases a (Fin.cases selected (Fin.cases b (fun k => Fin.elim0 k))) i
  have final : Nonempty (Derivation B Δ ((Accepted (multisetEarlier d coord fuel) x' x).relabel j)) := by
    simpa only [Accepted,programRename,sucRelabel,zRelabel,binaryInputsRename,l,r] using obtained
  obtain ⟨final⟩ := final
  exact ⟨Derivation.existentialElimination found final⟩

#print axioms exact_MultisetEarlierFromBound

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsBoundedIntroProofV2
