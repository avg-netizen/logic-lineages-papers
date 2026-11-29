module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticDirectCode
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowConstructorArgumentAddresses
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowPrimitiveWitnessBits

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatInsertionTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (evaluate)
open List.Vector
open NumberedWindowArithmeticAllContextBits (addressRSBit)
open NumberedWindowArithmeticDirectMultisetBits (InsertedOccurrence)
open NumberedWindowArithmeticLeastClass (finiteC)
open NumberedWindowArithmeticPathCode (encodeClassPath)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowConstructorArgumentAddresses (slot)
open NumberedWindowDomain (InWindow)
open NumberedWindowPrimitiveWitnessBits (markBit)
open NumberedWindowRules (MarkDecrease)
open NumberedWindowSyntax (NTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1 (statPathFuel)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatPathTargetsV1 (addressEdges markEdges)

/-- Use the first genuine dominator in the literal removed list. The
certificate contains the exact checked path and both original addresses. -/
def statInsertion (S : Spine.Signature) (K Γ : List Ty) (removed : List NTerm)
    (a : NTerm) : Option InsertedOccurrence := do
  let b ← removed.find? (fun b => markBit b a)
  let source ← slot S K Γ b
  let target ← slot S K Γ a
  let hops ← addressEdges S K Γ b.type (markEdges b a)
  pure ⟨target,source,encodeClassPath hops⟩

def StatInsertionChoice : Prop :=
  ∀ (S : Spine.Signature) (K Γ : List Ty) (removed : List NTerm) (a : NTerm) (cap : Nat),
    DecisionSourceUniverse.Closed K →
    (∀ b ∈ removed, InWindow S K (finiteC Γ) b.type b) →
    (∀ b ∈ removed, encodeTerm b ≤ cap) → encodeTerm a ≤ cap →
    (∃ b ∈ removed, MarkDecrease b a) →
    ∃ e b, statInsertion S K Γ removed a = some e ∧ b ∈ removed ∧
      slot S K Γ b = some e.dominator ∧ slot S K Γ a = some e.target ∧
      addressRSBit S K e.dominator e.certificate e.target = true ∧
      e.certificate < evaluate statPathFuel (cap ::ᵥ nil)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatInsertionTargetsV1
