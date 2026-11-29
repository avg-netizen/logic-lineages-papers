module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticRawWitnessCode

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectValuesTargetsV2

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (evaluate)
open List.Vector
open NumberedWindowArithmeticRawWitnessCode (encodeWitness)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowRawWitnessRootBits (RawRootWitness)
open NumberedWindowSyntax (NTerm NArgs)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV2

def literalSelectTape (ctx : Nat) (τ : Ty) (q : NTerm)
    (extra : Bool) (index : Nat) (domains : List Ty) (r : NTerm) : List.Vector Nat 5 :=
  ctx ::ᵥ encodeTy τ ::ᵥ encodeTerm q ::ᵥ encodeWitness (.root (.select extra index domains)) ::ᵥ
    encodeTerm r ::ᵥ nil

def OriginalSelectTapeValues : Prop :=
  ∀ (ctx : Nat) (τ : Ty) (f : Spine.Head) (k : Nat) (bs es : NArgs)
    (extra : Bool) (index : Nat) (domains : List Ty) (r : NTerm),
    let xs := literalSelectTape ctx τ (.numbered f τ (k+1) bs es) extra index domains r
    evaluate (selectRouteWitness domains τ) xs = 1 ∧
      (∀ q : NTerm, (if extra then es else bs).get index = some q →
        evaluate selectedSeed xs = encodeTerm q) ∧
      (∀ σ : Ty, evaluate (lowerSeed σ) xs = encodeTerm (.numbered f σ k bs es))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectValuesTargetsV2
