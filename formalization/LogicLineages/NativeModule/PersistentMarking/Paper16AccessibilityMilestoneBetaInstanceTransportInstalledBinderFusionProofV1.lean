module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledBinderFusionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonTableCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionRawProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionScopeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledBinderFusionProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1 (exact_MatrixValueFromRow)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonTableCasesProofV1 (exact_MatrixLambdaInvert)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveProofV1 (exact_OpenInstalledMatrixPositive)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionScopeProofV1 (fusionBoundPolicyRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionChildProofV1 (exact_MatrixFusionAtColumn)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionRawProofV1 (exact_OpenMatrixFusion)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledBinderFusionTargetsV1

attribute [local irreducible] programGraph

theorem exact_InstalledBinderFusion : InstalledBinderFusion := by
  intro V H F J headered B α Γ env arg push binder sourceBody lambdaImage pushedImage
    goal K policy old pushed use
  apply exact_MatrixLambdaInvert F B α Γ env z binder sourceBody lambdaImage goal old
  intro β j Δ child other keep row lambdaEq
  simp only [zRelabel,sucRelabel] at row
  let e := env.relabel j
  let a := arg.relabel j
  let p := push.relabel j
  let b := sourceBody.relabel j
  let out := pushedImage.relabel j
  have policy' := renameInto policy j Δ keep
  rw [fusionBoundPolicyRename] at policy'
  have last := renameInto pushed j Δ keep
  simp only [programRename,tripleInputsRename,zRelabel,sucRelabel] at last
  have first := exact_MatrixValueFromRow F B β Δ e (suc z) b child other row
  have middle := exact_MatrixFusionAtColumn true F K J b e a p z child out
    (exact_OpenMatrixFusion F K J B β Δ b) policy' first last
  apply use β j Δ child keep lambdaEq first
  intro result actual
  have elsewise := exact_OpenInstalledMatrixPositive V H headered B β Δ a child result actual
  obtain ⟨same⟩ := valueUnique (singletonMatrixValue K) (suc result) (suc out) ![a,z,child]
    elsewise middle
  exact ⟨cancelSuc same⟩

#print axioms exact_InstalledBinderFusion

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledBinderFusionProofV1
