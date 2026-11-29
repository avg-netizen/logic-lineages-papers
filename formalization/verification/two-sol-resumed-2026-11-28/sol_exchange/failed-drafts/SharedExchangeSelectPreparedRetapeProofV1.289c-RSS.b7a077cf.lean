module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedRetapeTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbeProofV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedWitnessProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof

#eval IO.FS.writeFile "/tmp/lean-select-retape-28ef-stage.txt" "select retape: imports complete"

/-! Restore the changed physical endpoint and witness on the original tape. -/

set_option Elab.async false

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedRetapeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneSharedExchangeSelectPreparedRetapeTargetsV2
open Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbeProofV1 (exact_RetapeSelectFlag)
open Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2 (rawSelectFlag)
open SourceComputabilityFormulaSupportProof (numeral)

open Paper16AccessibilityMilestoneSharedExchangeSelectPreparedWitnessProofV1 (exact_SelectPreparedWitnessCongruence)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)

attribute [local irreducible] programGraph rawSelectFlag
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

#eval IO.FS.writeFile "/tmp/lean-select-retape-28ef-stage.txt" "select retape: imports and scope complete"

private theorem changeTerm (Q : Program 3) (ctx ty q q' : OTerm α)
    (same : D B Γ (eqn q q')) (held : D B Γ (windowAt Q ctx ty q)) :
    D B Γ (windowAt Q ctx ty q') :=
  inputsTransport Q (suc z) ![ctx,ty,q] ![ctx,ty,q']
    (fun i => Fin.cases ⟨refl _⟩ (Fin.cases ⟨refl _⟩ (Fin.cases same (fun n => Fin.elim0 n))) i) held

#eval IO.FS.writeFile "/tmp/lean-select-retape-28ef-stage.txt" "select retape: window transport complete"

private theorem changeFlag (q r q' r' payload p' flag index types : OTerm α)
    (physical : D B Γ (eqn payload (rawCons (numeral 2) (packedBody [flag,index,types]))))
    (same : D B Γ (eqn payload p'))
    (held : D B Γ (bit rawSelectFlag ![q,payload,r])) :
    D B Γ (bit rawSelectFlag ![q',p',r']) := by
  have retaped : D B Γ (bit rawSelectFlag ![q',payload,r']) :=
    exact_RetapeSelectFlag B α Γ q r q' r' payload flag index types physical held
  exact inputsTransport rawSelectFlag (suc z) ![q',payload,r'] ![q',p',r']
    (fun i => Fin.cases ⟨refl _⟩ (Fin.cases same (Fin.cases ⟨refl _⟩ (fun n => Fin.elim0 n))) i) retaped

#eval IO.FS.writeFile "/tmp/lean-select-retape-28ef-stage.txt" "select retape: flag transport complete"

private theorem restoreWitness (P : Program 5) (ctx ty q q' p p' r : OTerm α)
    (left : D B Γ (eqn q q')) (witness : D B Γ (eqn p p'))
    (checked : D B Γ (programGraph P (suc z) ![ctx,ty,q,rootWitnessTerm p,r])) :
    D B Γ (programGraph P (suc z) ![ctx,ty,q',rootWitnessTerm p',r]) := by
  have same : D B Γ (eqn (rootWitnessTerm p) (rootWitnessTerm p')) :=
    exact_SelectPreparedWitnessCongruence B α Γ p p' witness
  exact inputsTransport P (suc z) ![ctx,ty,q,rootWitnessTerm p,r]
    ![ctx,ty,q',rootWitnessTerm p',r]
    (fun i => Fin.cases ⟨refl _⟩ (Fin.cases ⟨refl _⟩ (Fin.cases left
      (Fin.cases same (Fin.cases ⟨refl _⟩ (fun n => Fin.elim0 n))))) i) checked

#eval IO.FS.writeFile "/tmp/lean-select-retape-28ef-stage.txt" "select retape: witness transport complete"

set_option maxHeartbeats 160000 in
theorem exact_OpenSelectPreparedRetape : OpenSelectPreparedRetape := by
  run_tac IO.FS.writeFile "/tmp/lean-select-retape-28ef-stage.txt" "before dispatch intro"
  intro K Q Wrapped B pointwise M domains τ α Γ arg depth ctx ty q payload r left right
    f ann label bs es flag index types picked decoded suffix image extra q' p'
    listed flagValue physical typeEq owner domainsEq rightEq leftEq flagOK atImage leftQ rightQ
  run_tac IO.FS.writeFile "/tmp/lean-select-retape-28ef-stage.txt" "entry parameters available"
  have fromQ : D B Γ (windowAt Q ctx ty q') := changeTerm Q ctx ty left q' leftEq leftQ
  run_tac IO.FS.writeFile "/tmp/lean-select-retape-28ef-stage.txt" "window retaped"
  have actualFlag : D B Γ (bit rawSelectFlag ![q',p',right]) :=
    changeFlag q r q' right payload p' flag index types physical physical flagOK
  run_tac IO.FS.writeFile "/tmp/lean-select-retape-28ef-stage.txt" "flag retaped"
  have accepted : D B Γ (programGraph Wrapped (suc z) ![ctx,ty,q',rootWitnessTerm p',right]) :=
    pointwise M domains τ α Γ arg depth ctx ty right f ann label bs es flag index types decoded suffix picked image
      extra listed flagValue typeEq owner domainsEq rightEq actualFlag atImage fromQ rightQ
  run_tac IO.FS.writeFile "/tmp/lean-select-retape-28ef-stage.txt" "image callback accepted"
  exact restoreWitness Wrapped ctx ty q' left p' payload right (leftEq.map symm) (physical.map symm) accepted

#print axioms exact_OpenSelectPreparedRetape

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedRetapeProofV1
