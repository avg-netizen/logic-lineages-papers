module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSourceFrontTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictDualChildProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTargets

/-! A genuine root witness in the actual guarded strict-dual checker
opens its selected original rule leaf at the same physical payload.
This applies to the Mark, Lower and abstraction-creation front leaves. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootLeafTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalSparseRawTick (rootTest)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)

def OpenRootWitnessEquation : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q w r payload : OTerm α),
    D B Γ (bit rootTest ![q,w,r]) →
    D B Γ (programGraph (frameSlot 0 1) payload ![q,w,r]) →
    D B Γ (eqn w (rootWitnessTerm payload))

def OpenStrictDualSelectedRootLeaf : Prop :=
  ∀ (C : Program 3) (s : Settings) (leaf : Nat → Program 3) (other : Program 3)
    (rawBase base : Program 2) (rawT V T : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q w r : OTerm α) (tag : Nat) (fields : List (OTerm α)),
    let payload := rawCons (numeral tag) (packedBody fields)
    tag < 6 →
    D B Γ (eqn w (rootWitnessTerm payload)) →
    D B Γ (programGraph (guardedRaw (strictDualRaw C s leaf other rawBase base rawT V T))
      (suc z) ![ctx,ty,q,w,r]) →
    D B Γ (bit (leaf tag) ![q,payload,r])

def OpenHeadFrontUnderlying : Prop :=
  ∀ (leaf : Nat → Program 3) (tag : Nat) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (xs : Fin 3 → OTerm α),
    tag < 6 → D B Γ (bit (headFrontLeaf leaf tag) xs) → D B Γ (bit (leaf tag) xs)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootLeafTargetsV1
