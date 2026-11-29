module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDischargeTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowLexicalAlgorithm
public import LogicLineages.OrdinalComparison.TerminationOrdering.NumberedMultisetNumericDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalFitTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.NumberedMultisetNumeric (numbersNumber)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowLexicalAlgorithm (Requirement holds discharge)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1 (requirementCheck)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDischargeTargetsV1 (requirementDischarge)

def requirementCode (req : List (Nat × Nat)) : Nat :=
  numbersNumber (req.map fun p => Nat.pair p.1 p.2)

def positiveRequirementCode (req : Requirement) : Nat :=
  if req.1 then requirementCode req.2 + 1 else 0

def LexicalSlotFit : Prop :=
  ∀ (ctx : List Nat) (index ty : Nat),
    evaluate slotCheck (index ::ᵥ pack ctx ::ᵥ ty ::ᵥ nil) =
      if ctx[index]? = some ty then 1 else 0

def LexicalRequirementsFit : Prop :=
  ∀ (ctx : List Nat) (req : List (Nat × Nat)),
    evaluate requirementCheck (requirementCode req ::ᵥ pack ctx ::ᵥ nil) =
      if holds (fun index => ctx[index]?) (true,req) then 1 else 0

def LexicalDischargeFit : Prop :=
  ∀ (binder : Nat) (req : List (Nat × Nat)),
    evaluate requirementDischarge (requirementCode req ::ᵥ binder ::ᵥ nil) =
      positiveRequirementCode (discharge binder req)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalFitTargetsV1
