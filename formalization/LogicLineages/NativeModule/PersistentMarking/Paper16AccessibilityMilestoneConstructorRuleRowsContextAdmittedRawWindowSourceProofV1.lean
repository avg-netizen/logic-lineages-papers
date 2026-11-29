module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawWindowTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawWindowSlotsProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowAdmissionChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowTypingBitsChecks

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawWindowSourceProofV1

open Spine NumberedWindowSyntax NumberedWindowDomain NumberedWindowTypingBits
open NumberedWindowLexicalAlgorithm (typed)
open NumberedWindowScalarAlgorithm (admitted)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTermCode (decodeTerm)
open NumberedWindowArithmeticTermCodeChecks (exact_TermCodec)
open NumberedWindowAdmissionChecks (exact_DecodedAdmission)
open NumberedWindowAdmissionTargets (termGuard typesIn)
open NumberedWindowTypingBitsChecks (exact_WindowBit)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawWindowTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawWindowSlotsProofV1 (exact_DecodedSourceSlots)

theorem exact_FixedSourceAdmission : FixedSourceAdmission := by
  intro S K ctx ty q positive
  have parts := Bool.and_eq_true_iff.mp positive
  have lexical := parts.1
  unfold typed at lexical
  have holds := (Bool.and_eq_true_iff.mp lexical).2
  have windowGuard := parts.2
  change (NumberedWindowAdmissionAlgorithm.bits (NumberedWindowAdmissionTargets.window S K) q).1 =
    true at windowGuard
  have guard : (decodeTerm q).any (termGuard S K) = true := by
    exact (congrArg Prod.fst (exact_DecodedAdmission S K q)).symm.trans windowGuard
  cases parsed : decodeTerm q with
  | none => simp [parsed,Option.any] at guard
  | some Q =>
    have code := (exact_TermCodec.1 q Q).mp parsed
    rw [← code] at holds
    have lexicalReport := exact_DecodedSourceSlots ctx Q holds
    have support : termGuard S K Q = true := by simpa only [parsed,Option.any_some] using guard
    refine ⟨Q,code,(exact_WindowBit S K (decodedBoundContext ctx) Q.type Q).mp ?_⟩
    simpa only [windowBit,typedBit,decide_true,Bool.true_and,lexicalReport,termGuard,typesIn] using support

#print axioms exact_FixedSourceAdmission
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawWindowSourceProofV1
