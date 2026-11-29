module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFourRootsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsInstalledStatTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatRestrictedRawTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextReductTargetsV2

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFiveRootsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawTick (rootTest)
open Paper16AccessibilityMilestoneCarrierDownwardTargetsV2 (CarrierDownward)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (coordinateBag constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (compareConstructors)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms smallerOn)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (rawRootAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsFourRootsTargetsV1 (fourHeadRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1 (statChildPath)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatRawTargetsV1 (compiledStat statRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statPairFuel)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
  (StackPrograms argumentsOn carrierOn typedOn computableOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)

/-- The five original root callbacks on one rebuilt and installed raw tape. -/
def FiveConstructorRootReducts : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (P : StackPrograms) (Q : ConstructorPrograms) (C W₀ : Program 3)
    (oldRaw : Program 5) (extrasFuel : Program 2) (τ : Ty),
    let slot := guardedChildLeast W₀ A.least
    let baseFuel := statPairFuel C (fixed S K) K
    let four := fourHeadRaw A.contextGuard A.typeGuard A.scalar A.least slot K (chosenH A.probes W) Q oldRaw
    let oldPath := statChildPath A.scalar A.contextGuard A.typeGuard four A.least
    let test := compiledStat S K C A.scalar W₀ A.least oldPath permutation Q
    DecisionSourceUniverse.Closed K → τ ∈ K → CarrierTypingCases A c → CarrierDownward A c →
    P.head = constructorHead →
    P.argument = constructorArgument A.scalar slot (K.map encodeTy) →
    Q.base = coordinateBag A.scalar slot (K.map encodeTy) false →
    Q.extras = coordinateBag A.scalar slot (K.map encodeTy) true →
    Q.below = compareConstructors (dCore A.scalar A.path permutation) Q baseFuel extrasFuel →
    A.raw = statRaw A.contextGuard A.typeGuard test four →
    ∀ (α : Type) (Γ : List (Formula α)) (ctx ty q w r src dst : OTerm α),
      let xs := ![ctx,ty,q,w,r]
      let x := addressTerm ctx ty src
      let y := addressTerm ctx ty dst
      D A.presentation c Γ (eqn ty (numeral (encodeTy τ))) →
      D A.presentation c Γ (programGraph A.contextGuard (suc z) ![ctx]) →
      D A.presentation c Γ (programGraph A.typeGuard (suc z) ![ty]) →
      D A.presentation c Γ (programGraph A.raw (suc z) ![ctx,ty,q,w,r]) →
      D A.presentation c Γ (programGraph A.least (suc src) ![ctx,ty,q]) →
      D A.presentation c Γ (programGraph A.least (suc dst) ![ctx,ty,r]) →
      D A.presentation c Γ (carrierOn A c y) → D A.presentation c Γ (typedOn A τ y) →
      D A.presentation c Γ (argumentsOn A P x) → D A.presentation c Γ (smallerOn A c P Q x) →
      ((D A.presentation c Γ (programGraph (rawRootAt 0 1) (suc z) xs) ∨
        D A.presentation c Γ (programGraph (rawRootAt 1 0) (suc z) xs) ∨
        D A.presentation c Γ (programGraph (rawRootAt 2 3) (suc z) xs) ∨
        D A.presentation c Γ (programGraph (rawRootAt 3 0) (suc z) xs)) ∨
        (∃ payload, D A.presentation c Γ (programGraph rootTest (suc z) ![q,w,r]) ∧
          D A.presentation c Γ (programGraph (frameSlot 0 1) payload ![q,w,r]) ∧
          D A.presentation c Γ (programGraph (guard 4 1) (suc z) ![q,payload,r]))) →
      D A.presentation c Γ (computableOn A τ y)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFiveRootsTargetsV1
