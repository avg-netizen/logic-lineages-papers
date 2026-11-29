module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawDispatchTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFourRootsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatRawTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawWrappedCasesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparseRawTick (rootTest)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsFourRootsTargetsV1 (fourHeadRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatRawTargetsV1 (statRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1 (frameWitness)

/-- Open the exact installed five-root wrapper on ordinary acceptance.
A contextual witness runs the same underlying checker through all five
wrappers without invoking any protected root callback. -/
def OpenContextualFiveRootWrapper : Prop :=
  ∀ (cv tv i : Program 1) (L slot : Program 3) (K : List Ty) (H : Program 2)
    (Q : ConstructorPrograms) (old test : Program 5) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx ty q w r : OTerm α),
    let xs := ![ctx,ty,q,w,r]
    let raw := statRaw cv tv test (fourHeadRaw cv tv i L slot K H Q old)
    (D B Γ (programGraph raw (suc z) xs) → D B Γ (programGraph old (suc z) xs)) ∧
    (D B Γ (programGraph rootTest z ![q,w,r]) → D B Γ (programGraph old (suc z) xs) → D B Γ (programGraph raw (suc z) xs))

def OpenContextualWitnessNotRoot : Prop :=
  ∀ (tag : Nat), tag ≠ 0 →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q w r : OTerm α),
      D B Γ (bit (frameWitness tag) ![q,w,r]) → D B Γ (programGraph rootTest z ![q,w,r])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawWrappedCasesTargetsV1
