module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackSlotReflectTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDropRepeatProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLexicalSlotOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCertifiedUnionProgressSupportProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionCancellationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationFusionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalFinalVariableCanonicalSupportProof

/-! Frozen target SHA-256 `5c54e222e6b730a1bdd9415a49f561010ef2c747ed60489127cde1089198f507`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackSlotReflectProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename valueUnique)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalOriginalOrderSyntaxProof (addRelabel)
open ID1Completion.InternalAdditionCancellationProof (commutativity)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (oneRename)
open NumberedWindowInternalCertifiedUnionProgressSupportProof (keepsComp)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open ID1Completion.InternalNumericIteration (repeatGraph)
open ID1Completion.InternalNumericIterationFusionProof (fusionValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.SourceComputabilityCompletion.OriginalFinalVariableCanonicalSupportProof (iffForward iffBackward)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLexicalSlotTargets
open NumberedWindowInternalCoverLexicalSlotOpenProof (exact_OpenCoverPhysicalLexicalSlot)
open NumberedWindowInternalSparseFieldCell (cellHead cellGood)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackLexicalTargetsV1 (dropOneContext)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDropRepeatProofV1 (exact_OpenLexicalDropRepeat)
open Paper16AccessibilityMilestoneStructuralStackSlotReflectTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem droppedAt (i ctx ty rest : OTerm α)
    (got : G B Γ dropContext rest ![i,ctx]) : G B Γ dropped rest ![i,ctx,ty] := by
  let xs : Fin 3 → OTerm α := ![i,ctx,ty]
  apply compositionValue dropContext (fun j : Fin 2 => Program.projection ((![0,1] : Fin 2 → Fin 3) j))
    rest xs ![i,ctx] got
  intro j
  exact Fin.cases (projectionValue 0 xs) (Fin.cases (projectionValue 1 xs) (fun k => Fin.elim0 k)) j

private theorem slotAt (i ctx ty rest value : OTerm α)
    (got : G B Γ dropContext rest ![i,ctx])
    (good : G B Γ cellGood (suc z) ![rest])
    (head : G B Γ cellHead value ![rest]) :
    G B Γ slotCheck (suc z) ![i,ctx,ty] ↔ Nonempty (Derivation B Γ (eqn value ty)) := by
  let xs : Fin 3 → OTerm α := ![i,ctx,ty]
  have descend := droppedAt i ctx ty rest got
  have good' : G B Γ inhabited (suc z) xs := by
    apply compositionValue cellGood (fun _ : Fin 1 => dropped) (suc z) xs ![rest] good
    intro j
    obtain rfl := Fin.eq_zero j
    exact descend
  have read : G B Γ atType value xs := by
    apply compositionValue cellHead (fun _ : Fin 1 => dropped) value xs ![rest] head
    intro j
    obtain rfl := Fin.eq_zero j
    exact descend
  let tests := NumberedWindowInternalCoverAuxApplicationsTargets.binary equalityTest atType (.projection 2)
  have fields : ∀ j, G B Γ ((![atType,.projection 2] : Fin 2 → Program 3) j)
      ((![value,ty] : Fin 2 → OTerm α) j) xs := by
    intro j
    exact Fin.cases read (Fin.cases (projectionValue 2 xs) (fun k => Fin.elim0 k)) j
  constructor
  · intro held
    obtain ⟨all⟩ := conjunctionRecover inhabited tests xs held
    exact equalityOfAcceptance value ty
      (compositionRecover equalityTest ![atType,.projection 2] (suc z) xs ![value,ty]
        ⟨Derivation.conjunctionRight all⟩ fields)
  · intro same
    exact conjunctionAccept inhabited tests xs good'
      (compositionValue equalityTest ![atType,.projection 2] (suc z) xs ![value,ty]
        (equalityOfEqual value ty same) fields)


private theorem slotCellMove (P : Program 1) (out before after : OTerm α)
    (same : Nonempty (Derivation B Γ (eqn before after))) (run : G B Γ P out ![before]) :
    G B Γ P out ![after] := by
  apply inputsTransport P out ![before] ![after] _ run
  intro i
  obtain rfl := Fin.eq_zero i
  exact same

theorem exact_SlotDropReflect : SlotDropReflect := by
  intro B α Γ depth index whole tail ty placed slot
  let key := OrdinaryArithmetic.addTerm depth index
  let goal := programGraph slotCheck (suc z) ![index,tail,ty]
  apply exact_OpenCoverPhysicalLexicalSlot B α Γ key whole ty goal slot
  intro β j Δ endOfWhole keep reports
  let n := index.relabel j
  let base := tail.relabel j
  apply programCases dropContext ![n,base] (goal.relabel j)
  intro γ l Ξ endOfTail stay read
  simp only [binaryInputsRename] at read
  let m := l ∘ j
  let d := depth.relabel m
  let ix := index.relabel m
  let w := whole.relabel m
  let t := tail.relabel m
  let v := ty.relabel m
  let old := endOfWhole.relabel l
  have retain := keepsComp Γ Δ Ξ j l keep stay
  have first := renameInto placed m Ξ retain
  simp only [programRename,binaryInputsRename] at first
  have second : G B Ξ dropContext endOfTail ![ix,t] := by
    simpa only [n,base,ix,t,m,Term.relabel_relabel] using read
  have firstWalk := iffForward (exact_OpenLexicalDropRepeat B γ Ξ t ![d,w]) first
  have lastWalk := iffForward (exact_OpenLexicalDropRepeat B γ Ξ endOfTail ![ix,t]) second
  let k := OrdinaryArithmetic.addTerm d ix
  have joined : G B Ξ dropContext endOfTail ![k,w] :=
    iffBackward (exact_OpenLexicalDropRepeat B γ Ξ endOfTail ![k,w])
      (fusionValue dropOneContext d ix w t endOfTail firstWalk lastWalk)
  have original := renameInto reports.1 l Ξ stay
  simp only [programRename,binaryInputsRename,key,addRelabel,Term.relabel_relabel] at original
  have same := valueUnique dropContext old endOfTail ![k,w] original joined
  have good := renameInto reports.2.1 l Ξ stay
  have typed := renameInto reports.2.2 l Ξ stay
  simp only [NumberedWindowInternalSparsePathEnvelopeTargets.unary,programRename,oneRename,
    sucRelabel,zRelabel,Term.relabel_relabel] at good typed
  have full := (slotAt ix t v endOfTail v second
    (slotCellMove cellGood (suc z) old endOfTail same good)
    (slotCellMove cellHead v old endOfTail same typed)).mpr ⟨refl v⟩
  rw [formulaRelabelComposition]
  simp only [goal,programRename,tripleInputsRename,sucRelabel,zRelabel]
  exact full

#print axioms exact_SlotDropReflect

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackSlotReflectProofV1
