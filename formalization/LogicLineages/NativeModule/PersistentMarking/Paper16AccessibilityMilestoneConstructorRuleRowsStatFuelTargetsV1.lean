module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatPathTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLowerPathFuelTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1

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
open NumberedWindowRules (MarkDecrease)
open NumberedWindowSyntax (NTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatPathTargetsV1 (addressEdges markEdges)

def markBound (cap : Nat) : Nat := encodeWitness (.root (.mark (cap+1)))

def wrappedBound (cap : Nat) : Nat → Nat
  | 0 => markBound cap
  | n+1 => packNode 1 [wrappedBound cap n]

def markHopBound (cap : Nat) : Nat :=
  packNode 2 [cap,packNode 1 [cap,cap,wrappedBound cap cap]]

def markPathBound (hop : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pair hop (markPathBound hop n)+1

def wrappedWitnessProgram : Program 1 :=
  let greater : Program 1 := .succ
  let z := constantZero 1
  let mark := consOf z (consOf greater z)
  let root := consOf z (consOf mark z)
  let step := consOf (literal 3 1) (consOf (.projection 1) (constantZero 3))
  .composition (.recursion root step) ![.projection 0,.projection 0]

/-- Executable exclusive search bound on the original replacement
hop tape. The input caps the two literal endpoints; the loop bounds
their common lambda prefix and every one-label descent. -/
def statPathFuel : Program 1 :=
  let raw : Program 1 := .projection 0
  let z := constantZero 1
  let edge := consOf (literal 1 1) (consOf raw (consOf raw (consOf wrappedWitnessProgram z)))
  let hop := consOf (literal 1 2) (consOf raw (consOf edge z))
  let scan := Program.recursion (constantZero 1) (consOf (.projection 2) (.projection 1))
  .composition .succ ![.composition scan ![.succ,hop] ]

def StatPathFuelEvaluation : Prop :=
  ∀ cap, evaluate statPathFuel (cap ::ᵥ nil) = markPathBound (markHopBound cap) (cap+1)+1

def StatPathWithinFuel : Prop :=
  ∀ (S : Spine.Signature) (K Γ : List Ty) (τ : Ty) (q r : NTerm) (cap : Nat) (hops : List ClassHop),
    DecisionSourceUniverse.Closed K → InWindow S K (finiteC Γ) τ q → MarkDecrease q r →
    encodeTerm q ≤ cap → encodeTerm r ≤ cap →
    addressEdges S K Γ τ (markEdges q r) = some hops →
    encodeClassPath hops < evaluate statPathFuel (cap ::ᵥ nil)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1
