module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLowerPathTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeEmitterDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLowerPathFuelTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptance (constantZero)
open List.Vector
open NumberedWindowArithmeticLeastClass (finiteC)
open NumberedWindowArithmeticPathCode (encodeClassPath)
open NumberedWindowArithmeticRawWitnessCode (encodeWitness)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowClassPathWitnessBits (ClassHop)
open NumberedWindowDomain (InWindow)
open NumberedWindowFieldAlgorithm (packNode)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowSyntax (NTerm NArgs)
open Paper16AccessibilityMilestoneConstructorRuleRowsLowerPathTargetsV2 (lowerClassHops)

def lowerCode : Nat := encodeWitness (.root .lower)

def hopBound (raw : Nat) : Nat :=
  packNode 2 [raw,packNode 1 [raw,raw,lowerCode]]

def pathBound (raw : Nat) : Nat → Nat
  | 0 => 0
  | count+1 => pair (hopBound raw) (pathBound raw count) + 1

/-- Actual bounded-search fuel on the tape [maximum number of lowering
steps, bound for the original raw representatives]. -/
def lowerWitnessFuelProgram : Program 2 :=
  let raw : Program 3 := .projection 2
  let z := constantZero 3
  let edge := consOf (literal 3 1) (consOf raw (consOf raw (consOf (literal 3 lowerCode) z)))
  let hop := consOf (literal 3 2) (consOf raw (consOf edge z))
  let previous : Program 3 := .projection 1
  .composition .succ ![.recursion (constantZero 1) (consOf hop previous) ]

def LowerWitnessFuelEvaluation : Prop :=
  ∀ count raw, evaluate lowerWitnessFuelProgram (count ::ᵥ raw ::ᵥ nil) = pathBound raw count + 1

/-- The actual canonical certificate fits the executable bound. No
external existential certificate is used to set its fuel. -/
def LowerWitnessWithinFuel : Prop :=
  ∀ (S : Spine.Signature) (K Γ : List Ty) (f : Head) (τ : Ty) (bs es : NArgs)
    (first last : Nat) (hops : List ClassHop),
    DecisionSourceUniverse.Closed K →
    InWindow S K (finiteC Γ) τ (.numbered f τ first bs es) →
    lowerClassHops S K Γ f τ bs es first last = some hops →
    encodeClassPath hops <
      evaluate lowerWitnessFuelProgram ((first-last) ::ᵥ encodeTerm (.numbered f τ first bs es) ::ᵥ nil)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLowerPathFuelTargetsV1
