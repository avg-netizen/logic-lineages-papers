module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawWindowTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawWindowSlotsProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowAdmissionChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticSyntaxAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowTypingBitsChecks

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawWindowSourceProofV1

open Spine NumberedWindowSyntax NumberedWindowDomain NumberedWindowTypingBits
open NumberedWindowLexicalAlgorithm (typed)
open NumberedWindowScalarAlgorithm (admitted)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTermCode (decodeTerm)
open NumberedWindowArithmeticTermCodeChecks (exact_TermCodec)
open NumberedWindowArithmeticSyntaxAlgorithmChecks (exact_ExactTermArgsGuards)
open NumberedWindowArithmeticSyntaxAlgorithmTargets (OriginalRow)
open NumberedWindowAdmissionChecks (exact_DecodedAdmission)
open NumberedWindowAdmissionTargets (termGuard typesIn)
open NumberedWindowTypingBitsChecks (exact_WindowBit)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawWindowTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawWindowSlotsProofV1 (exact_DecodedSourceSlots)

theorem exact_FixedSourceAdmission : FixedSourceAdmission := by
  intro S K ctx ty q positive
  have parts := Bool.and_eq_true_iff.mp positive
  have lexical := parts.1
  simp only [typed,Bool.and_eq_true,exact_ExactTermArgsGuards,OriginalRow] at lexical
  cases parsed : decodeTerm q with
  | none => simp only [parsed,Option.isSome_none,Bool.false_eq_true] at lexical
  | some Q =>
    have code := (exact_TermCodec.1 q Q).mp parsed
    have holds := lexical.2
    rw [← code] at holds
    have scoped := exact_DecodedSourceSlots ctx Q holds
    have windowGuard := parts.2
    change (NumberedWindowAdmissionAlgorithm.bits (NumberedWindowAdmissionTargets.window S K) q).1 =
      true at windowGuard
    simp only [exact_DecodedAdmission,parsed,Option.any_some] at windowGuard
    refine ⟨Q,code,(exact_WindowBit S K (decodedBoundContext ctx) Q.type Q).mp ?_⟩
    simpa only [windowBit,typedBit,decide_true,Bool.true_and,scoped,termGuard,typesIn] using windowGuard

#print axioms exact_FixedSourceAdmission
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawWindowSourceProofV1
