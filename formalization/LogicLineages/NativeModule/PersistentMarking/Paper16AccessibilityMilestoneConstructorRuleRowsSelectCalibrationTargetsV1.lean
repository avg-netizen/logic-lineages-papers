module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectValuesTargetsV4
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectSourceApplicationTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopySourceTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectCalibrationTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open List.Vector
open NumberedWindowArithmeticLeastClass (finiteC)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowDomain (InWindow)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalProbeTargets (typeCode)
open NumberedWindowInternalSparseApplicationFrontendTargets (ActualScalarCalibration)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration)
open NumberedWindowInternalSparseTypedRawTargets (ActualPackedWindow)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open NumberedWindowSyntax (NTerm NArgs applications ownerCopies)
open NumberedWindowTypedProbe (typed)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (coordinateBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headRank)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (compiledSelect)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectValuesTargetsV4 (literalSelectTape)
open Spine (ArrowPrefix)

/-- Source-exact acceptance on the real Select witness. The selected argument
and ordered lower copies are recovered from the original witness and syntax. -/
def SelectOnOriginalSource : Prop :=
  ∀ (S : Spine.Signature) (K Γ : List Ty) (i : Program 1) (W L : Program 3) (H : Program 2)
    (Q : ConstructorPrograms) (f : Head) (τ : Ty) (k : Nat) (bs es : NArgs)
    (extra : Bool) (index : Nat) (domains : List Ty) (chosen r : NTerm),
    DecisionSourceUniverse.Closed K →
    ActualScalarCalibration (fixed S K) i →
    ActualPackedWindow (fixed S K) W →
    ActualLeastCalibration (fixed S K) L →
    (∀ ty p, evaluate H (ty ::ᵥ p ::ᵥ nil) = (typed (fixed S K) ty p).toNat) →
    Q.rank = headRank S K →
    Q.base = coordinateBag i (guardedChildLeast W L) (K.map encodeTy) false →
    InWindow S K (finiteC Γ) τ (.numbered f τ (k+1) bs es) →
    InWindow S K (finiteC Γ) τ r →
    (if extra then es else bs).get index = some chosen →
    chosen.type = ArrowPrefix domains τ →
    applications chosen (ownerCopies f k bs es domains) = some r →
    evaluate (compiledSelect i L (guardedChildLeast W L) K Q H)
      (literalSelectTape (pack (Γ.map encodeTy)) τ (.numbered f τ (k+1) bs es) extra index domains r) = 1

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectCalibrationTargetsV1
