module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedRetapeTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceInversionSupportProof

/-! Restore the changed physical endpoint and witness on the original tape. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedRetapeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneSharedExchangeSelectPreparedRetapeTargetsV2
open Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbeProofV1 (exact_RetapeSelectFlag)
open Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2 (rawSelectFlag)
open SourceComputabilityFormulaSupportProof (numeral)

variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

private theorem moveInputs {n : Nat} (P : Program n) (v : OTerm α) (xs ys : Fin n → OTerm α)
    (same : ∀ i, D B Γ (eqn (xs i) (ys i)))
    (held : D B Γ (programGraph P v xs)) : D B Γ (programGraph P v ys) := by
  apply graphInputTransport B α n Γ _ v xs ys _ held
  intro i
  rw [onEquality]
  exact same i

attribute [local irreducible] programGraph rawSelectFlag

private theorem consCongr (a b a' b' : OTerm α) (h₁ : D B Γ (eqn a a')) (h₂ : D B Γ (eqn b b')) :
    D B Γ (eqn (rawCons a b) (rawCons a' b')) := by
  have left : D B Γ (programGraph fieldCons (rawCons a b) ![a,b]) := consGraph a b
  have right : D B Γ (programGraph fieldCons (rawCons a' b') ![a',b']) := consGraph a' b'
  have atRight := moveInputs fieldCons (rawCons a b) ![a,b] ![a',b']
    (fun i => Fin.cases h₁ (Fin.cases h₂ (fun n => Fin.elim0 n)) i) left
  exact valueUnique fieldCons (rawCons a b) (rawCons a' b') ![a',b'] atRight right

theorem selectWitnessCongr (p q : OTerm α) (h : D B Γ (eqn p q)) :
    D B Γ (eqn (rootWitnessTerm p) (rootWitnessTerm q)) :=
  consCongr z (rawCons p z) z (rawCons q z) ⟨refl _⟩ (consCongr p z q z h ⟨refl _⟩)

theorem selectWitnessRename (p : OTerm α) (j : α → β) :
    (rootWitnessTerm p).relabel j = rootWitnessTerm (p.relabel j) := by
  simp only [rootWitnessTerm,rawConsRename,zRelabel]

private theorem changeTerm (Q : Program 3) (ctx ty q q' : OTerm α)
    (same : D B Γ (eqn q q')) (held : D B Γ (windowAt Q ctx ty q)) :
    D B Γ (windowAt Q ctx ty q') :=
  moveInputs Q (suc z) ![ctx,ty,q] ![ctx,ty,q']
    (fun i => Fin.cases ⟨refl _⟩ (Fin.cases ⟨refl _⟩ (Fin.cases same (fun n => Fin.elim0 n))) i) held

private theorem changeFlag (q r q' r' payload p' flag index types : OTerm α)
    (physical : D B Γ (eqn payload (rawCons (numeral 2) (packedBody [flag,index,types]))))
    (same : D B Γ (eqn payload p'))
    (held : D B Γ (bit rawSelectFlag ![q,payload,r])) :
    D B Γ (bit rawSelectFlag ![q',p',r']) := by
  have retaped : D B Γ (bit rawSelectFlag ![q',payload,r']) :=
    exact_RetapeSelectFlag B α Γ q r q' r' payload flag index types physical held
  exact moveInputs rawSelectFlag (suc z) ![q',payload,r'] ![q',p',r']
    (fun i => Fin.cases ⟨refl _⟩ (Fin.cases same (Fin.cases ⟨refl _⟩ (fun n => Fin.elim0 n))) i) retaped

private theorem restoreWitness (P : Program 5) (ctx ty q q' p p' r : OTerm α)
    (left : D B Γ (eqn q q')) (witness : D B Γ (eqn p p'))
    (checked : D B Γ (programGraph P (suc z) ![ctx,ty,q,rootWitnessTerm p,r])) :
    D B Γ (programGraph P (suc z) ![ctx,ty,q',rootWitnessTerm p',r]) := by
  have same := selectWitnessCongr p p' witness
  exact moveInputs P (suc z) ![ctx,ty,q,rootWitnessTerm p,r]
    ![ctx,ty,q',rootWitnessTerm p',r]
    (fun i => Fin.cases ⟨refl _⟩ (Fin.cases ⟨refl _⟩ (Fin.cases left
      (Fin.cases same (Fin.cases ⟨refl _⟩ (fun n => Fin.elim0 n))))) i) checked

set_option maxHeartbeats 160000 in
theorem exact_OpenSelectPreparedRetape : OpenSelectPreparedRetape := by
  intro K Q Wrapped B pointwise M domains τ α Γ arg depth ctx ty q payload r left right
    f ann label bs es flag index types picked decoded suffix image extra q' p'
    listed flagValue physical typeEq owner domainsEq rightEq leftEq flagOK atImage leftQ rightQ
  have fromQ : D B Γ (windowAt Q ctx ty q') := changeTerm Q ctx ty left q' leftEq leftQ
  have actualFlag : D B Γ (bit rawSelectFlag ![q',p',right]) :=
    changeFlag q r q' right payload p' flag index types physical physical flagOK
  have accepted : D B Γ (programGraph Wrapped (suc z) ![ctx,ty,q',rootWitnessTerm p',right]) :=
    pointwise M domains τ α Γ arg depth ctx ty right f ann label bs es flag index types decoded suffix picked image
      extra listed flagValue typeEq owner domainsEq rightEq actualFlag atImage fromQ rightQ
  exact restoreWitness Wrapped ctx ty q' left p' payload right (leftEq.map symm) (physical.map symm) accepted

#print axioms selectWitnessCongr
#print axioms selectWitnessRename
#print axioms exact_OpenSelectPreparedRetape

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedRetapeProofV1
