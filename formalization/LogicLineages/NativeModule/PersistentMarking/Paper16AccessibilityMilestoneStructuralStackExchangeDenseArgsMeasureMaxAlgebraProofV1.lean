module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedMeasureMaximumProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalCoprimeMultipleBoundedProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairArithmeticProof

/-! Internal maximum of three reported widths is unchanged by interchanging
the first two operands of the actual right fold. The two-coordinate
bound argument follows OriginalEnumerationMembership.MaximumProof and
OriginalExchangeBoundsPreservation.MaximumInterchangeProof. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureMaxAlgebraProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalControlGraphSupportProof (valueUnique projectionValue)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (withHyp formulaCases)
open ID1Completion.InternalApplicationStepPeelSupportProof (andIntro andLeft andRight)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open NumberedWindowInternalChosenAuxMeasureCombine (maximum)

attribute [local irreducible] programGraph
variable {body : Positive (Fin 1)} {alpha : Type} {Delta : List (Formula alpha)}

private theorem rightValue (a b : OTerm alpha)
    (hl : Nonempty (Derivation body Delta (ltF a b))) :
    Nonempty (Derivation body Delta (graph2 maximum b a b)) :=
  successorBranchIntro InternalLessThan.ltTest (.projection 0) (.projection 1) b z ![a,b]
    (InternalLessThanSupportProof.acceptOfLess a b hl) (projectionValue 1 ![a,b])

private theorem leftValue (a b : OTerm alpha)
    (hl : Nonempty (Derivation body Delta (ltF a b).not)) :
    Nonempty (Derivation body Delta (graph2 maximum a a b)) :=
  zeroBranchIntro InternalLessThan.ltTest (.projection 0) (.projection 1) a ![a,b]
    (InternalLessThanSupportProof.rejectOfNotLess a b hl) (projectionValue 0 ![a,b])

private theorem boundedOperands (a b m fuel : OTerm alpha)
    (hm : Nonempty (Derivation body Delta (graph2 maximum m a b)))
    (hb : Nonempty (Derivation body Delta (ltF m (suc fuel)))) :
    Nonempty (Derivation body Delta
      (ltF a (suc fuel) ⊓ ltF b (suc fuel))) := by
  let L := ltF a b
  apply formulaCases L
  · have hl : Nonempty (Derivation body (L :: Delta) L) := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have he := valueUnique maximum b m ![a,b] (rightValue a b hl) (withHyp hm L)
    have hbb := InternalOriginalPairingOrderArithmeticProof.strictTransport b (suc fuel) m (suc fuel) he ⟨refl _⟩ (withHyp hb L)
    exact andIntro (InternalSquareRootArithmeticSupportProof.strictTrans a b (suc fuel) hl hbb) hbb
  · have hl : Nonempty (Derivation body (L.not :: Delta) L.not) := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have he := valueUnique maximum a m ![a,b] (leftValue a b hl) (withHyp hm L.not)
    have hab := InternalOriginalPairingOrderArithmeticProof.strictTransport a (suc fuel) m (suc fuel) he ⟨refl _⟩ (withHyp hb L.not)
    exact andIntro hab (InternalOriginalPairingOrderArithmeticProof.weakStrictTrans b a (suc fuel)
      (InternalUnpairArithmeticProof.notLessWeak a b hl) hab)

private theorem boundedMaximum (a b m fuel : OTerm alpha)
    (hm : Nonempty (Derivation body Delta (graph2 maximum m a b)))
    (ha : Nonempty (Derivation body Delta (ltF a (suc fuel))))
    (hb : Nonempty (Derivation body Delta (ltF b (suc fuel)))) :
    Nonempty (Derivation body Delta (ltF m (suc fuel))) := by
  let L := ltF a b
  apply formulaCases L
  · have hl : Nonempty (Derivation body (L :: Delta) L) := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have he := valueUnique maximum m b ![a,b] (withHyp hm L) (rightValue a b hl)
    exact InternalOriginalPairingOrderArithmeticProof.strictTransport m (suc fuel) b (suc fuel) he ⟨refl _⟩ (withHyp hb L)
  · have hl : Nonempty (Derivation body (L.not :: Delta) L.not) := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have he := valueUnique maximum m a ![a,b] (withHyp hm L.not) (leftValue a b hl)
    exact InternalOriginalPairingOrderArithmeticProof.strictTransport m (suc fuel) a (suc fuel) he ⟨refl _⟩ (withHyp ha L.not)

private theorem weakAntisymmetric (a b : OTerm alpha)
    (hab : Nonempty (Derivation body Delta (ltF a (suc b))))
    (hba : Nonempty (Derivation body Delta (ltF b (suc a)))) :
    Nonempty (Derivation body Delta (eqn a b)) := by
  apply InternalOriginalPairingOrderArithmeticProof.weakCases a b _ hab
  · exact InternalOriginalPairingOrderArithmeticProof.strictWeakConflict a b _
      ⟨Derivation.hypothesis List.mem_cons_self⟩ (withHyp hba _)
  · exact ⟨Derivation.hypothesis List.mem_cons_self⟩

theorem exact_OpenMaximumInterchange (a b c bc ac left right : OTerm alpha)
    (hbc : Nonempty (Derivation body Delta (graph2 maximum bc b c)))
    (hac : Nonempty (Derivation body Delta (graph2 maximum ac a c)))
    (hl : Nonempty (Derivation body Delta (graph2 maximum left a bc)))
    (hr : Nonempty (Derivation body Delta (graph2 maximum right b ac))) :
    Nonempty (Derivation body Delta (eqn left right)) := by
  have hl1 := boundedOperands a bc left left hl (InternalCoprimeMultipleBoundedProof.selfLtSucc left)
  have hl2 := boundedOperands b c bc left hbc (andRight hl1)
  have hr1 := boundedOperands b ac right right hr (InternalCoprimeMultipleBoundedProof.selfLtSucc right)
  have hr2 := boundedOperands a c ac right hac (andRight hr1)
  exact weakAntisymmetric left right
    (boundedMaximum a bc left right hl (andLeft hr2)
      (boundedMaximum b c bc right hbc (andLeft hr1) (andRight hr2)))
    (boundedMaximum b ac right left hr (andLeft hl2)
      (boundedMaximum a c ac left hac (andLeft hl1) (andRight hl2)))


#print axioms exact_OpenMaximumInterchange

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureMaxAlgebraProofV1
