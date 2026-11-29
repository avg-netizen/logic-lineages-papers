module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMappedAppendTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsMapAppendProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNeutralAtomProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof

/-! Frozen target SHA-256 `ccd24f5f8ad0fe3bd81b51e2793755557c24127910978eb09eca9238919f492c`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMappedAppendProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (compositionValue)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralNeutralAtomProof (zeroBelowSuccessor)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsProofV1 (exact_OpenLexicalSingletonRuns)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserProofV2 (exact_MatrixScratchParser)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2 (matrixScratchEntry)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1 (exact_MatrixValueAtBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapProofV1 (exact_OpenScratchMapNil exact_OpenScratchMapCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsMapAppendProofV1 (exact_OpenScratchMapAppend)
open Paper16AccessibilityMilestoneSharedExchangeFAbsMappedAppendTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI)

attribute [local irreducible] programGraph

theorem exact_OpenFAbsRetainedBinder : OpenFAbsRetainedBinder := by
  intro H B α Γ input depth dom
  have h := (exact_OpenLexicalSingletonRuns H B α Γ input (suc depth) dom z).1 (zeroBelowSuccessor depth)
  exact exact_MatrixValueAtBound (boundInstance H) B α Γ input (suc depth) dom z (boundTerm dom z) h

theorem exact_OpenFAbsMappedAppend : OpenFAbsMappedAppend := by
  intro H B α Γ input depth dom lifted whole leftImage wholeImage source suffix joined image exported M
    originalPrefix originalFull own originalAppend atPrefix atFull parsedPrefix parsedFull
  let P := matrixScratchEntry M
  let k := boundTerm dom z
  let d := suc depth
  let xs : Fin 3 → OTerm α := ![input,d,k]
  have binder := exact_OpenFAbsRetainedBinder H B α Γ input depth dom
  have actualBinder : D B Γ (programGraph P k xs) := by
    apply compositionValue predecessor (fun _ : Fin 1 => singletonMatrixValue M) k xs ![suc k] (predecessorSuccessor k)
    intro i
    obtain rfl := Fin.eq_zero i
    exact binder
  have preserved : D B Γ (programGraph (scratchMap P) suffix ![suffix,input,d]) :=
    exact_OpenScratchMapCons P B α Γ suffix input d k z k z suffix own actualBinder
      (exact_OpenScratchMapNil P B α Γ input d) own
  have prefixMap := (exact_MatrixScratchParser M B α Γ lifted input d source leftImage image
    (andI originalPrefix atPrefix)).mpr parsedPrefix
  have fullMap := (exact_MatrixScratchParser M B α Γ whole input d joined wholeImage exported
    (andI originalFull atFull)).mpr parsedFull
  exact exact_OpenScratchMapAppend P B α Γ source suffix input d suffix joined image exported
    preserved originalAppend prefixMap fullMap

#print axioms exact_OpenFAbsRetainedBinder
#print axioms exact_OpenFAbsMappedAppend

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMappedAppendProofV1
