module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScanTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatRawTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof

/-! Turn the actual bounded direct certificate into the original selected
multiset comparison, and then the original canonical Stat base gate. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatGateTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (scratchBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted rankSame multisetEarlier)
open Paper16AccessibilityMilestoneConstructorCoordinatesScanTargetsV2 (checkedCertificate)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (ordinaryHeader)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (atCanonicalEndpoints)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextReductTargetsV2 (canonicalBaseStep)

def OpenStatMultisetEarlier : Prop :=
  ∀ (direct : Program 3) (coordinate : Program 1) (fuelProgram : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (x y source target fuel witness : OTerm α),
    D B Γ (unary coordinate source x) → D B Γ (unary coordinate target y) →
    D B Γ (programGraph fuelProgram fuel ![y,x]) →
    D B Γ (checkedCertificate direct source target witness) →
    D B Γ (ltF witness fuel) →
    D B Γ (Accepted (multisetEarlier direct coordinate fuelProgram) y x)

def OpenStatCanonicalBaseGate : Prop :=
  ∀ (least direct slot : Program 3) (i : Program 1) (types : List Nat)
    (Q : ConstructorPrograms) (fuelProgram : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty q w r a b : OTerm α),
    let x := addressTerm ctx ty a
    let y := addressTerm ctx ty b
    D B Γ (programGraph least (suc a) ![ctx,ty,q]) →
    D B Γ (programGraph least (suc b) ![ctx,ty,r]) →
    D B Γ (unary ordinaryHeader (suc z) y) →
    D B Γ (unary (scratchBag i slot types true) z y) →
    D B Γ (Accepted (rankSame Q) y x) →
    D B Γ (Accepted (multisetEarlier direct Q.base fuelProgram) y x) →
    D B Γ (programGraph (atCanonicalEndpoints least (canonicalBaseStep direct i slot types Q fuelProgram))
      (suc z) ![ctx,ty,q,w,r])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatGateTargetsV1
