module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextLeafFuelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootCasesTargetsV1

/-! The original positive root witness family, retaining the actual
typed source and the actual budget for the three nonempty payloads. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextRootFuelTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalCoverSelectedValidityTargets (headersAt layout)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalSparseRawTick (rootTest)
open SourceComputabilityFormulaSupportProof (numeral)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markPayload)
open Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionTargetsV2 (boundedContextOutput)

structure ContextRootFuelInput (Q : Program 3) (old raw : Program 5) (B : Positive (Fin 1))
    {α : Type} (Γ : List (Formula α)) (ctx ty q incoming r n cap bound : OTerm α) : Prop where
  source : D B Γ (windowAt Q ctx ty q)
  target : D B Γ (windowAt Q ctx ty r)
  oldPositive : D B Γ (programGraph old (suc z) ![ctx,ty,q,incoming,r])
  actualPositive : D B Γ (programGraph raw (suc z) ![ctx,ty,q,incoming,r])
  sourceBound : D B Γ (ltF q (suc n))
  targetBound : D B Γ (ltF r (suc n))
  withinCap : D B Γ (ltF n (suc cap))
  funds : D B Γ (programGraph wrappedFuelLoop bound ![n,cap])

structure ContextRootFuelCases (Q : Program 3) (old raw : Program 5) (leaf : Nat → Program 3)
    (B : Positive (Fin 1)) : Prop where
  headers : ∀ (α : Type) (Γ : List (Formula α)) (ctx ty q : OTerm α),
    D B Γ (windowAt Q ctx ty q) → D B Γ (headersAt layout q)
  mark : ∀ (α : Type) (Γ : List (Formula α)) (ctx ty q w r n cap bound stamp : OTerm α),
    ContextRootFuelInput Q old raw B Γ ctx ty q w r n cap bound →
    D B Γ (eqn w (rootWitnessTerm (markPayload stamp))) →
    D B Γ (ltF w (suc bound))
  select : ∀ (α : Type) (Γ : List (Formula α)) (ctx ty q w r n cap bound flag index domains : OTerm α),
    ContextRootFuelInput Q old raw B Γ ctx ty q w r n cap bound →
    D B Γ (eqn w (rootWitnessTerm (rawCons (numeral 2) (packedBody [flag,index,domains])))) →
    D B Γ (ltF w (suc bound))
  stat : ∀ (α : Type) (Γ : List (Formula α)) (ctx ty q w r n cap bound payload index : OTerm α),
    ContextRootFuelInput Q old raw B Γ ctx ty q w r n cap bound →
    D B Γ (eqn payload (rawCons (numeral 4) (packedBody [index]))) →
    D B Γ (bit (guard 4 1) ![q,payload,r]) → D B Γ (bit (leafAtAuxiliary leaf 4) ![q,payload,r]) →
    D B Γ (boundedContextOutput raw ctx ty q r bound)

def OpenContextRootFuel : Prop :=
  ∀ (C : Program 3) (s : Settings) (leaf : Nat → Program 3) (other : Program 3)
    (rawBase base : Program 2) (rawT V T : Program 1) (Q : Program 3) (raw : Program 5)
    (B : Positive (Fin 1)),
    let old := guardedRaw (strictDualRaw C s leaf other rawBase base rawT V T)
    ContextRootFuelCases Q old raw leaf B →
    ∀ (α : Type) (Γ : List (Formula α)) (ctx ty q w r n cap bound : OTerm α),
    ContextRootFuelInput Q old raw B Γ ctx ty q w r n cap bound →
    D B Γ (bit rootTest ![q,w,r]) → D B Γ (boundedContextOutput raw ctx ty q r bound)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextRootFuelTargetsV1
