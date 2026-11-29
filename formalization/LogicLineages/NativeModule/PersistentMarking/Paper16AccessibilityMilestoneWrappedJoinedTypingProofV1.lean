module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedTypingTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneArrowTypingInstallProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneArrowTypingProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneFreshApplicationProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralApplicationRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralEnrichedApplicationScalarProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralApplicationNeutralOutputProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralInheritedApplicationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoordinateChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeAlignmentSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralForwardCoordinatesProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedTypingProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAccessibilityRules (carrier)
open ID1Completion.SourcePresentation (sourceBody)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalCoordinateChecks (exact_DomainRules)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalDirectTypedListTargets (jRaw)
open NumberedWindowInternalFreshProbeAlignmentSyntaxProof (carrierRename)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalFreshProbeParsedEmitter (rawResult)
open NumberedWindowInternalLiteralApplicationInputCoordinatesProof (exact_OpenLiteralApplicationInputCoordinates)
open NumberedWindowInternalLiteralApplicationNeutralOutputProof (exact_OpenLiteralApplicationNeutralOutput)
open NumberedWindowInternalLiteralApplicationRowsProof (exact_OpenLiteralApplicationRows)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralEnrichedApplicationScalarProof (exact_OpenEnrichedApplicationScalar)
open NumberedWindowInternalLiteralEnrichedEdgeProof (D)
open NumberedWindowInternalLiteralFiniteCodomainProof (exact_OpenLiteralFiniteCodomain)
open NumberedWindowInternalLiteralFiniteScalarGuardProof
  (finiteCodes exact_OpenLiteralFiniteScalar exact_MakeLiteralFiniteScalar)
open NumberedWindowInternalLiteralForwardCoordinatesProof
  (exact_OpenLiteralReportedAddress exact_OpenParsedOperandAddresses)
open NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof
  (fullAuxiliaryDecorator exact_FullAuxiliaryDecoratorOpen)
open NumberedWindowInternalLiteralInheritedApplicationProof (exact_OriginalApplicationAcceptedGraph)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (exact_OpenJoinedAuxiliaryParent)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (exact_OpenBiAuxTypeEvidence)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalSparseApplicationFrontend (applicationGuard)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons suc z unary)
open Paper16AccessibilityMilestoneArrowTypingInstallProofV2 (exact_StackedLiteralProbeReports)
open Paper16AccessibilityMilestoneArrowTypingProofV2 (exact_TypingCasesFromReports)
open Paper16AccessibilityMilestoneFreshApplicationProofV2 (exact_FreshApplicationFromLeast)
open Paper16AccessibilityMilestoneWrappedJoinedTypingTargetsV1

attribute [local irreducible] programGraph

theorem exact_ApplicationOutputOnJoinedWindow : ApplicationOutputOnJoinedWindow := by
  intro S K A X base T V baseM s Tg Q C Base E least shape endpoints stable guards c α Γ f u y accepted
  let B := sourceBody A.presentation c
  let P := sourceWindow K
  let L₀ := packedLeastOn C E s
  let scalar := addressScalar A.contextGuard A.typeGuard Q A.least
  have app : D B Γ (programGraph (applicationGuard A.scalar A.least) (suc z) ![f,u,y]) := by
    rw [← exact_OriginalApplicationAcceptedGraph]
    exact accepted
  refine ⟨?_, ?_⟩
  · apply exact_OpenLiteralApplicationRows A.scalar A.least f u y
      (carrier A.presentation false c y) app
    intro β j Δ ctx result dom cod fn arg k keep left right parsed selected emitted
    rw [carrierRename]
    obtain ⟨⟨fnReport⟩,⟨argReport⟩,_⟩ :=
      exact_OpenParsedOperandAddresses (f.relabel j) (u.relabel j) ctx result dom cod fn arg parsed
    have fnType : D B Δ (unary rawResult (rawCons dom cod) (f.relabel j)) :=
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight (Derivation.conjunctionRight fnReport))⟩
    have argType : D B Δ (unary rawResult dom (u.relabel j)) :=
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight (Derivation.conjunctionRight argReport))⟩
    rw [shape] at left right
    obtain ⟨fScalar,ft⟩ := exact_OpenLiteralFiniteScalar scalar (finiteCodes P)
      (f.relabel j) (rawCons dom cod) fnType left
    obtain ⟨uScalar,ut⟩ := exact_OpenLiteralFiniteScalar scalar (finiteCodes P)
      (u.relabel j) dom argType right
    have kt := exact_OpenLiteralFiniteCodomain P A.valid.2.1 dom cod ft
    have dT := (guards B β Δ dom ut).1
    obtain ⟨kT,kTV⟩ := guards B β Δ cod kt
    obtain ⟨gc,_,_,fnWindow,argWindow⟩ := exact_OpenLiteralApplicationInputCoordinates
      A.contextGuard A.typeGuard Q A.least (f.relabel j) (u.relabel j) ctx result dom cod fn arg
      fScalar uScalar parsed
    have evidence := exact_OpenBiAuxTypeEvidence s T A.typeGuard dom cod dT kT
    have parent := (exact_OpenJoinedAuxiliaryParent s base Tg V A.typeGuard baseM
      ctx dom cod fn arg evidence fnWindow argWindow).1
    rw [least] at selected
    have canonical := exact_OpenEnrichedApplicationScalar A.contextGuard A.typeGuard C Q E s
      fullAuxiliaryDecorator exact_FullAuxiliaryDecoratorOpen endpoints stable ctx cod _ k
      (y.relabel j) gc kTV parent selected emitted
    change D B Δ (unary (addressScalar A.contextGuard A.typeGuard Q (memoFilteredLeast C Base s))
      (suc z) (y.relabel j)) at canonical
    rw [← least] at canonical
    obtain ⟨atY⟩ := exact_OpenLiteralReportedAddress (y.relabel j) ctx cod k emitted
    have yType : D B Δ (unary rawResult cod (y.relabel j)) :=
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight (Derivation.conjunctionRight atY))⟩
    have yScalar := exact_MakeLiteralFiniteScalar scalar (finiteCodes P) (y.relabel j) cod
      yType canonical kt
    rw [← shape] at yScalar
    exact (exact_DomainRules A.scalar (jRaw A.scalar) A.path
      (dCore A.scalar A.path permutation) false c B β Δ (y.relabel j)).2 yScalar
  · rw [least] at app
    exact exact_OpenLiteralApplicationNeutralOutput A.scalar (fullAuxiliaryDecorator L₀) f u y app

theorem exact_LiteralProbeInstallation : LiteralProbeInstallation := by
  intro S K A B
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem exact_TypingFromLiteralFresh : TypingFromLiteralFresh := by
  intro S K A Q shape core guard fixedProbes c output k1 k2
  have reports := exact_StackedLiteralProbeReports S K A Q shape core c output
  rw [fixedProbes] at reports
  exact exact_TypingCasesFromReports A c reports (exact_FreshApplicationFromLeast S K _ A guard c k1 k2)

#print axioms exact_ApplicationOutputOnJoinedWindow
#print axioms exact_LiteralProbeInstallation
#print axioms exact_TypingFromLiteralFresh

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedTypingProofV1
