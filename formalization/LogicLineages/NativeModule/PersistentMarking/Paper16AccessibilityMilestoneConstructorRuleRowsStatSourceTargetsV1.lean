module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatPartitionTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelRawReportTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowPrimitiveWitnessTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatSourceTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open List.Vector
open NumberedWindowArithmeticLeastClass (finiteC)
open NumberedWindowArithmeticRawWitnessCode (encodeWitness)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowDomain (InWindow)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalSparseAddressPositiveCalibrationTargets (ActualContextGuard ActualTypeGuard)
open NumberedWindowInternalSparsePathAdvanceTargets (packedRaw)
open NumberedWindowPrimitiveWitnessBits (ReplacementWitness)
open NumberedWindowPrimitiveWitnessTargets (SuppliedReplacementMatrix)
open NumberedWindowSyntax (NArgs NTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (rawRootAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelTargetsV1 (scopedLabelTest)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatPartitionTargetsV1 (statPart)

def OriginalStatSource : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (cv tv : Program 1) (ctx ty q w r : Nat),
    ActualContextGuard cv → ActualTypeGuard tv →
    packedRaw S.entries (fixed S K) ctx ty q w r = true →
    evaluate (scopedLabelTest cv tv) (ctx ::ᵥ ty ::ᵥ q ::ᵥ w ::ᵥ r ::ᵥ nil) ≠ 0 →
    evaluate (rawRootAt 4 1) (ctx ::ᵥ ty ::ᵥ q ::ᵥ w ::ᵥ r ::ᵥ nil) ≠ 0 →
    ∃ (Γ : List Ty) (f g : Head) (k : Nat) (bs es target : NArgs) (part : ReplacementWitness),
      ctx = pack (Γ.map encodeTy) ∧ ty = encodeTy g.result ∧
      q = encodeTerm (.numbered f g.result (k+1) bs es) ∧
      r = encodeTerm (.ordinary g target) ∧ w = encodeWitness (.root (.stat part)) ∧
      InWindow S K (finiteC Γ) g.result (.numbered f g.result (k+1) bs es) ∧
      InWindow S K (finiteC Γ) g.result (.ordinary g target) ∧
      SuppliedReplacementMatrix bs target part ∧
      (∀ side (a : NTerm), a ∈ statPart part side → InWindow S K (finiteC Γ) a.type a)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatSourceTargetsV1
