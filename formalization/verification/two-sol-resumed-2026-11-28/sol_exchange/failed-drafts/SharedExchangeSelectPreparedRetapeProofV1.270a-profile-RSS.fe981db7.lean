module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedRetapeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1

/-! Restore the changed physical endpoint and witness on the original tape. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedRetapeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph

open ID1Completion.InternalGraphComposition (OTerm)

open ID1Completion.InternalTagArithmeticSupportProof (refl symm congSuc)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc eqnRelabel zRelabel sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowScalarAlgorithm (Settings)

open NumberedWindowInternalLiteralRootDispatchOpenProof (bit)

open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody rawConsRename)

open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneSharedExchangeSelectPreparedDispatchTargetsV1
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)

open Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbeProofV1 (exact_RetapeSelectFlag)

open Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2 (rawSelectFlag)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageColumnTape exchangeImagePairEqual)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1 (rawSelectPrefixTerm)

open SourceComputabilityFormulaSupportProof (numeral)

open Paper16AccessibilityMilestoneSharedExchangeSelectPreparedRetapeTargetsV1

set_option profiler true
set_option profiler.threshold 20

attribute [local irreducible] programGraph rawSelectFlag rawSelectPrefixTerm
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

theorem selectWitnessCongr (p q : OTerm α) (h : D B Γ (eqn p q)) :
    D B Γ (eqn (rootWitnessTerm p) (rootWitnessTerm q)) := by
  run_tac IO.eprintln "select retape: witness congruence start"
  have inner := (exchangeImagePairEqual p z q z h ⟨refl _⟩).map congSuc
  exact (exchangeImagePairEqual z (rawCons p z) z (rawCons q z) ⟨refl _⟩ inner).map congSuc

theorem selectWitnessRename (p : OTerm α) (j : α → β) :
    (rootWitnessTerm p).relabel j = rootWitnessTerm (p.relabel j) := by
  run_tac IO.eprintln "select retape: witness rename start"
  simp only [rootWitnessTerm,rawConsRename,zRelabel]

private theorem changeTerm (Q : Program 3) (ctx ty q q' : OTerm α)
    (same : D B Γ (eqn q q')) (held : D B Γ (windowAt Q ctx ty q)) :
    D B Γ (windowAt Q ctx ty q') :=
  inputsTransport Q (suc z) ![ctx,ty,q] ![ctx,ty,q']
    (fun i => Fin.cases ⟨refl _⟩ (Fin.cases ⟨refl _⟩ (Fin.cases same (fun n => Fin.elim0 n))) i) held

private theorem changeFlag (q r q' r' payload p' flag index types : OTerm α)
    (physical : D B Γ (eqn payload (rawCons (numeral 2) (packedBody [flag,index,types]))))
    (same : D B Γ (eqn payload p'))
    (held : D B Γ (bit rawSelectFlag ![q,payload,r])) :
    D B Γ (bit rawSelectFlag ![q',p',r']) := by
  run_tac IO.eprintln "select retape: flag reset start"
  have retaped : D B Γ (bit rawSelectFlag ![q',payload,r']) :=
    exact_RetapeSelectFlag B α Γ q r q' r' payload flag index types physical held
  exact inputsTransport rawSelectFlag (suc z) ![q',payload,r'] ![q',p',r']
    (fun i => Fin.cases ⟨refl _⟩ (Fin.cases same (Fin.cases ⟨refl _⟩ (fun n => Fin.elim0 n))) i) retaped

set_option maxHeartbeats 240000 in
theorem exact_OpenSelectPreparedRetape : OpenSelectPreparedRetape := by
  run_tac IO.eprintln "select retape: pointwise start"
  intro K Q Wrapped B pointwise M domains τ α Γ arg depth ctx ty q payload r left right
    f ann label bs es flag index types picked decoded suffix image extra q' p'
    listed flagValue physical typeEq owner domainsEq rightEq leftEq flagOK atImage leftQ rightQ
  run_tac IO.eprintln "select retape: pointwise inputs live"
  have fromQ : D B Γ (windowAt Q ctx ty q') := changeTerm Q ctx ty left q' leftEq leftQ
  run_tac IO.eprintln "select retape: window moved"
  have actualFlag : D B Γ (bit rawSelectFlag ![q',p',right]) :=
    changeFlag q r q' right payload p' flag index types physical physical flagOK
  run_tac IO.eprintln "select retape: flag reset"
  have accepted : G B Γ Wrapped (suc z) ![ctx,ty,q',rootWitnessTerm p',right] :=
    pointwise M domains τ α Γ arg depth ctx ty right f ann label bs es flag index types decoded suffix picked image
      extra listed flagValue typeEq owner domainsEq rightEq actualFlag atImage fromQ rightQ
  run_tac IO.eprintln "select retape: pointwise replay"
  exact inputsTransport Wrapped (suc z) ![ctx,ty,q',rootWitnessTerm p',right]
    ![ctx,ty,left,rootWitnessTerm payload,right]
    (fun i => Fin.cases ⟨refl _⟩ (Fin.cases ⟨refl _⟩ (Fin.cases (leftEq.map symm)
      (Fin.cases (selectWitnessCongr p' payload (physical.map symm))
        (Fin.cases ⟨refl _⟩ (fun n => Fin.elim0 n))))) i) accepted

#print axioms selectWitnessCongr
#print axioms selectWitnessRename
#print axioms exact_OpenSelectPreparedRetape

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedRetapeProofV1
