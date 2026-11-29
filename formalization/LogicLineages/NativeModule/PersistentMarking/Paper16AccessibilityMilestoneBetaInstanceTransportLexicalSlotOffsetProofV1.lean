module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSlotOffsetTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDropRepeatProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLexicalSlotOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionCancellationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationFusionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalFinalVariableCanonicalSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSlotOffsetProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalOriginalOrderSyntaxProof (addRelabel)
open ID1Completion.InternalAdditionCancellationProof (commutativity)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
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
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSlotOffsetTargetsV1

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


theorem exact_OpenLexicalSlotOffset : OpenLexicalSlotOffset := by
  intro B α Γ index amount src dst ty drop slot
  apply exact_OpenCoverPhysicalLexicalSlot B α Γ index src ty _ slot
  intro β j Δ remaining keep reports
  have moved := renameInto drop j Δ keep
  simp only [programRename,binaryInputsRename] at moved
  simp only [programRename,tripleInputsRename,addRelabel,sucRelabel,zRelabel]
  let i := index.relabel j
  let a := amount.relabel j
  let sourceCtx := src.relabel j
  let destCtx := dst.relabel j
  let field := ty.relabel j
  have first := iffForward (exact_OpenLexicalDropRepeat B β Δ sourceCtx ![a,destCtx]) moved
  have second := iffForward (exact_OpenLexicalDropRepeat B β Δ remaining ![i,sourceCtx]) reports.1
  have joined : G B Δ dropContext remaining ![OrdinaryArithmetic.addTerm a i,destCtx] :=
    iffBackward (exact_OpenLexicalDropRepeat B β Δ remaining ![OrdinaryArithmetic.addTerm a i,destCtx])
      (fusionValue dropOneContext a i destCtx sourceCtx remaining first second)
  have adjusted : G B Δ dropContext remaining ![OrdinaryArithmetic.addTerm i a,destCtx] := by
    unfold G programGraph at joined ⊢
    apply graphInputTransport B β 2 Δ _ remaining ![OrdinaryArithmetic.addTerm a i,destCtx]
      ![OrdinaryArithmetic.addTerm i a,destCtx] _ joined
    intro k
    rw [onEquality]
    exact Fin.cases ⟨commutativity a i⟩ (Fin.cases ⟨refl destCtx⟩ (fun t => Fin.elim0 t)) k
  exact (slotAt (OrdinaryArithmetic.addTerm i a) destCtx field remaining field
    adjusted reports.2.1 reports.2.2).mpr ⟨refl field⟩

#print axioms exact_OpenLexicalSlotOffset

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSlotOffsetProofV1
