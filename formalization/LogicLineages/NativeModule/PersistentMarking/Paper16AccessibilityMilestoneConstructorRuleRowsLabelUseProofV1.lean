module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelUseTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof

/-! Link the actual root reports and actual accepted label triple. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelUseProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (bit)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawTick (rootTest rootCall)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (conjunctReport)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2
open Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroProofV2 (eitherAcceptLeft eitherAcceptRight)
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelUseTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)

attribute [local irreducible] programGraph

theorem exact_RawRootAtFromReports : RawRootAtFromReports := by
  intro tag arity B α Γ ctx ty q w r payload envelope slot held
  let xs : Fin 3 → OTerm α := ![q,w,r]
  let rawTape : Fin 5 → OTerm α := ![ctx,ty,q,w,r]
  let test := guard tag arity
  let ps : Fin 3 → Program 3 := ![.projection 0,frameSlot 0 1,.projection 2]
  have call : Nonempty (Derivation B Γ (bit (.composition test ps) xs)) := by
    apply compositionValue test ps (suc z) xs ![q,payload,r] held
    intro j
    exact Fin.cases (projectionValue 0 xs)
      (Fin.cases slot (Fin.cases (projectionValue 2 xs) (fun k => Fin.elim0 k))) j
  have yes : Nonempty (Derivation B Γ (bit (rootCall test) xs)) :=
    normalizeAccept _ xs call
  have both := conjunctionAccept rootTest (rootCall test) xs envelope yes
  apply compositionValue (conjunction rootTest (rootCall test))
    ![.projection 2,.projection 3,.projection 4] (suc z) rawTape xs both
  intro j
  exact Fin.cases (projectionValue 2 rawTape)
    (Fin.cases (projectionValue 3 rawTape) (Fin.cases (projectionValue 4 rawTape) (fun k => Fin.elim0 k))) j

theorem exact_EarlierFromLabelGate : EarlierFromLabelGate := by
  intro Q direct bf ef B α Γ y x held
  let eb := multisetEarlier direct Q.base bf
  let ee := multisetEarlier direct Q.extras ef
  let labelTail := conjunction labelSame ee
  let labels := either labelEarlier labelTail
  let baseTail := conjunction (baseSame Q) labels
  let bases := either eb baseTail
  let rankTail := conjunction (rankSame Q) bases
  have outer := conjunctReport (rankSame Q) (conjunction (baseSame Q) labelEarlier) y x held
  have inner := conjunctReport (baseSame Q) labelEarlier y x (andR outer)
  have label := eitherAcceptLeft labelEarlier labelTail (andR inner)
  have base := eitherAcceptRight eb baseTail (conjunctionAccept (baseSame Q) labels ![y,x] (andL inner) label)
  exact eitherAcceptRight (rankEarlier Q) rankTail
    (conjunctionAccept (rankSame Q) bases ![y,x] (andL outer) base)

#print axioms exact_RawRootAtFromReports
#print axioms exact_EarlierFromLabelGate

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelUseProofV1
