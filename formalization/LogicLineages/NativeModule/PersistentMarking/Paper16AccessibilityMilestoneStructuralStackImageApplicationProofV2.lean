module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackImageApplicationTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryWindowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackDestinationScalarProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackImageWindowProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFilteredLeastProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnCoverageProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBiAuxWindowLiftProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralApplicationRebuildProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictMeasuredCanonicalImageProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! The actual image and both actual child minima produce the original application acceptance.
Frozen target SHA-256 `f1746f85165ca1dc243ef60d1ffcc95002b27fce0d18b7c6061e68d7d63d7b89`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackImageApplicationProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open NumberedWindowInternalLiteralApplicationRebuildProof (exact_OpenLiteralApplicationFromReportedLeast)
open NumberedWindowInternalLiteralBiAuxImageTransportProof (exact_OpenBiAuxCanonicalImage)
open NumberedWindowInternalLiteralBiAuxWindowLiftProof (exact_OpenJoinedWindowAssembly)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalLiteralLeastOnCoverageProof (exact_OpenLeastOnFromCoverage)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralStrictMeasuredCanonicalImageProof (exact_OpenLiteralAppAddressReport)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportFilteredLeastProofV1 (exact_FilteredLeastProjection)
open Paper16AccessibilityMilestoneStructuralStackAuxiliaryWindowsProofV1 (exact_CoveredMemoWindowReports)
open Paper16AccessibilityMilestoneStructuralStackDestinationScalarProofV1 (exact_ScalarAtImageLeast)
open Paper16AccessibilityMilestoneStructuralStackImageWindowProofV1 (exact_ImageAuxiliaryWindows)
open Paper16AccessibilityMilestoneStructuralStackImageApplicationTargetsV2

theorem exact_JoinedWindowMinimum : JoinedWindowMinimum := by
  intro s base T V TV M E B α Γ ctx ty raw C Q held
  have memo := ((exact_OpenJoinedAuxiliaryWindow s base T V TV M ctx ty raw).mp held).2
  have coverage := (exact_CoveredMemoWindowReports C s base T (unitAuxSyntax V TV)
    B α Γ ctx ty raw memo).1
  exact exact_OpenLeastOnFromCoverage C E s ctx ty raw coverage

theorem exact_ImageApplicationCanonicalIntro : ImageApplicationCanonicalIntro := by
  intro s X base T V TV M cv tv codes C Q Base E L i
    reverse ends stable report B α Γ ctx dom cod fn arg f a selected
    arrow qf qa out types context arrowType argumentType arrowListed argumentListed
    selectedTyped parent fLeast aLeast
  obtain ⟨fTyped,aTyped⟩ := exact_ImageAuxiliaryWindows s base T V TV M Base
    ends B α Γ ctx cod dom fn arg selected parent selectedTyped
  have parentLeast := exact_FilteredLeastProjection C Base s B α Γ ctx cod
    (auxiliaryTerm dom cod fn arg) selected parent
  have canonicalLeast := exact_OpenBiAuxCanonicalImage s X T V TV M Q
    (exact_OpenJoinedWindowAssembly s base T V TV M) ctx dom cod fn arg f a selected
    reverse ends stable types fTyped aTyped fLeast aLeast parentLeast
  obtain ⟨fScalar,fResult,_⟩ := exact_ScalarAtImageLeast s cv tv C Q Base codes
    ends stable report B α Γ ctx arrow fn f context arrowType arrowListed fTyped fLeast
  obtain ⟨aScalar,aResult,_⟩ := exact_ScalarAtImageLeast s cv tv C Q Base codes
    ends stable report B α Γ ctx dom arg a context argumentType argumentListed aTyped aLeast
  have app := exact_OpenLiteralApplicationFromReportedLeast i L qf qa out ctx dom cod f a selected
    (exact_OpenLiteralAppAddressReport ctx arrow f) (exact_OpenLiteralAppAddressReport ctx dom a)
    fScalar aScalar (report B α Γ ctx cod (auxiliaryTerm dom cod f a) selected canonicalLeast) ⟨refl out⟩
  exact ⟨fScalar,aScalar,fResult,aResult,app⟩

#print axioms exact_JoinedWindowMinimum
#print axioms exact_ImageApplicationCanonicalIntro

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackImageApplicationProofV2
