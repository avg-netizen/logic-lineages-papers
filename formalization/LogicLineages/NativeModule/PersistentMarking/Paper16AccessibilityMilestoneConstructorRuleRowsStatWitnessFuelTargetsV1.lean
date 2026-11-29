module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectFuelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open LogicLineages.OrdinalComparison.TerminationOrdering
open List.Vector
open NumberedMultisetNumeric (numbersNumber)
open NumberedWindowArithmeticDirectCode (encodeDirectWitness)
open NumberedWindowArithmeticDirectMultisetBits (DirectMultisetWitness)
open NumberedWindowArithmeticLeastClass (finiteC)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowDomain (InWindow)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext)
open NumberedWindowInternalSparseCoverScratch (scratchVertices)
open NumberedWindowPrimary (Primary)
open NumberedWindowPrimitiveWitnessBits (ReplacementWitness)
open NumberedWindowPrimitiveWitnessTargets (SuppliedReplacementMatrix)
open NumberedWindowScalarAlgorithm (Settings vertices)
open NumberedWindowSyntax (NTerm NArgs)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (atEndpoint)
open Paper16AccessibilityMilestoneConstructorCoordinatesProfileTargetsV1 (sourceAddress)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatCapTargetsV1 (statOwnerCap)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectTargetsV1 (statDirectWitness)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectFuelTargetsV1 (statDirectFuel)

def statTypeCap (K : List Ty) : Nat := (K.map encodeTy).sum

/-- The actual earlier witness is read on [target,source], using the
common physical lexical context and the declared finite type codes. -/
def statPairFuel (C : Program 3) (s : Settings) (K : List Ty) : Program 2 :=
  .composition statDirectFuel ![statOwnerCap C s,atEndpoint rawContext 1,literal 2 (statTypeCap K)]

def StatWitnessFuel : Prop :=
  ∀ (S : Spine.Signature) (K Γ : List Ty) (C : Program 3)
    (f g : Head) (k : Nat) (bs es out : NArgs) (x y : NTerm)
    (part : ReplacementWitness) (w : DirectMultisetWitness),
    let s := fixed S K
    let source := NTerm.numbered f g.result (k+1) bs es
    let target := NTerm.ordinary g out
    DecisionSourceUniverse.Closed K →
    (∀ n, evaluate (scratchVertices C s) (n ::ᵥ nil) = numbersNumber (vertices s n)) →
    InWindow S K (finiteC Γ) g.result source → InWindow S K (finiteC Γ) g.result target →
    InWindow S K (finiteC Γ) g.result x → InWindow S K (finiteC Γ) g.result y →
    Primary S K (finiteC Γ) g.result source x → Primary S K (finiteC Γ) g.result target y →
    SuppliedReplacementMatrix bs out part → statDirectWitness S K Γ part = some w →
    encodeDirectWitness w < evaluate (statPairFuel C s K)
      (sourceAddress Γ g.result y ::ᵥ sourceAddress Γ g.result x ::ᵥ nil)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1
