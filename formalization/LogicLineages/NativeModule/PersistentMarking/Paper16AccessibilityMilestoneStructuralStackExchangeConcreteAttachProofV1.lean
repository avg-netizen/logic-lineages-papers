module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeConcreteAttachTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureConcreteProofV1

/-! Use the exact actual chosen output, literal raw pair and original joined
typed windows, with all six observers attached. Frozen target SHA-256
`421b15470b5d0cc5e821fca1e62bfd66b4ff38675e3d2e52690e27324c8d0135`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeConcreteAttachProofV1

open Paper16AccessibilityMilestoneStructuralStackExchangeConcreteAttachTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachProofV1 (exact_OpenObservedJoinedMeasuredNonAuxAttach)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureConcreteProofV1 (exact_OpenStructuralChosenNonAuxMeasure)

theorem exact_OpenActualJoinedStructuralNonAuxAttach : OpenActualJoinedStructuralNonAuxAttach := by
  intro s P base T V TV fallback B α Γ ctx ty a b measure baseM X Va Q E
    positive reversePositive plain rawAB rawBA syntaxA syntaxB validA validB measureA typedA typedB
  have measureB := exact_OpenStructuralChosenNonAuxMeasure P fallback B α Γ a b measure
    syntaxA syntaxB plain rawAB measureA
  exact exact_OpenObservedJoinedMeasuredNonAuxAttach s P base T V TV baseM B α Γ ctx ty a b measure
    positive reversePositive plain rawAB rawBA syntaxA syntaxB validA validB measureA measureB typedA typedB

#print axioms exact_OpenActualJoinedStructuralNonAuxAttach

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeConcreteAttachProofV1
