module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticScalarTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveCalibrationTargets

/-! Original root payload and typed endpoints for the active numerical
mark/lower checks. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelRawReportTargetsV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open NumberedWindowArithmeticLeastClass (finiteC)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowDomain (InWindow)
open NumberedWindowFieldAlgorithm (pack unpackNode)
open NumberedWindowInternalSparseAddressPositiveCalibrationTargets (ActualContextGuard ActualTypeGuard)
open NumberedWindowInternalSparsePathAdvanceTargets (packedRaw)
open NumberedWindowSyntax (NTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (rawRootAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelTargetsV1 (scopedLabelTest)

def LabelRootPayloads : Prop :=
  ∀ tag arity ctx ty q w r,
    evaluate (rawRootAt tag arity) (ctx ::ᵥ ty ::ᵥ q ::ᵥ w ::ᵥ r ::ᵥ nil) ≠ 0 →
    ∃ payload fields, unpackNode w = some (0,[payload]) ∧
      unpackNode payload = some (tag,fields) ∧ fields.length = arity

def TypedRawLabelEndpoints : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (cv tv : Program 1) (ctx ty q w r payload : Nat),
    ActualContextGuard cv → ActualTypeGuard tv →
    packedRaw S.entries (fixed S K) ctx ty q w r = true →
    evaluate (scopedLabelTest cv tv) (ctx ::ᵥ ty ::ᵥ q ::ᵥ w ::ᵥ r ::ᵥ nil) ≠ 0 →
    unpackNode w = some (0,[payload]) →
    ∃ (Γ : List Ty) (τ : Ty) (Q R : NTerm),
      ctx = pack (Γ.map encodeTy) ∧ ty = encodeTy τ ∧ q = encodeTerm Q ∧ r = encodeTerm R ∧
      InWindow S K (finiteC Γ) τ Q ∧ InWindow S K (finiteC Γ) τ R ∧
      NumberedWindowConcreteCheckers.root S.entries (fixed S K) q payload r = true

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelRawReportTargetsV1
