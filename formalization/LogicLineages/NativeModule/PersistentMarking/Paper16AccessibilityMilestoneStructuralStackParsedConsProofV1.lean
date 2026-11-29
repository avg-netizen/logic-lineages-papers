module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackParsedConsTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginalRawConsParserReverseProof

/-! Reuse the original native cons parser reversal.
Frozen target SHA-256 `8c73caca7c91a82ed9f4341987936fa7e10dbd053b37685a2fd6c71ede55629a`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackParsedConsProofV1

open NumberedWindowInternalOriginalRawConsParserReverseProof (exact_OriginalRawConsParserReverse)
open Paper16AccessibilityMilestoneStructuralStackParsedConsTargetsV1

theorem exact_ParsedConsScratch : ParsedConsScratch := by
  intro B α Γ entry bare code goal parsed use
  exact exact_OriginalRawConsParserReverse entry bare code goal parsed
    (fun β j Δ scratch keep tail cons _ => use β j Δ scratch keep tail cons)

#print axioms exact_ParsedConsScratch

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackParsedConsProofV1
