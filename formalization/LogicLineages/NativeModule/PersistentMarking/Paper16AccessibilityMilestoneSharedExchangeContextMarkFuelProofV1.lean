module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextMarkFuelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextLeafFuelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLabelRawBranchProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLabelCoreFieldsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1

/-! Frozen target 7fd31f3e389cec89c1d00f741d734d88e382dc9474fccefbc419261a45d1d44e. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextMarkFuelProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderRight rightSuccessor strictWeakTrans)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (weakTrans)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody rawConsRename)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markPayload)
open Paper16AccessibilityMilestoneRawDepthChildProofV1 (exact_PackedRawFieldBound)
open Paper16AccessibilityMilestoneSharedExchangeContextLeafFuelProofV1 (exact_OpenContextMarkLeafFuel)
open Paper16AccessibilityMilestoneSharedExchangeContextMarkFuelTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeLabelRawBranchProofV1 (exact_OpenForwardLabelRawBranches)
open Paper16AccessibilityMilestoneSharedExchangeLabelCoreFieldsProofV1 (exact_OpenForwardMarkFields)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph

theorem exact_OpenContextTypedMarkFuel : OpenContextTypedMarkFuel := by
  intro C s Ann Va Decl rawT T U rawBase base origin leaves leaf old branch
    B α Γ ctx ty q w r n cap bound stamp accepted envelope targetLimit limit funds
  have seen := (exact_OpenForwardLabelRawBranches C s Ann Va rawT T U rawBase base leaves
    B α Γ ctx ty q w r stamp accepted).1 envelope
  let goal := ltF w (suc bound)
  apply exact_OpenForwardMarkFields Va Decl origin leaves branch B α Γ q r stamp goal seen
  intro β j Δ head stored bs keep _ shape _
  let k := stamp.relabel j
  let y := r.relabel j
  let amount := cap.relabel j
  let count := n.relabel j
  have below := renameInto targetLimit j Δ keep
  have inherits := renameInto limit j Δ keep
  simp only [orderRename,sucRelabel] at below inherits
  obtain ⟨smaller⟩ := exact_PackedRawFieldBound B β Δ (numeral 5) [head,stored,k,bs,z] k (by simp)
  obtain ⟨actual⟩ := shape
  have stampLower : D B Δ (ltF k y) := ⟨orderRight k (symm actual) smaller⟩
  have capReport := rightSuccessor k amount
    (strictWeakTrans k y amount stampLower (weakTrans y count amount below inherits))
  have root := renameInto envelope j Δ keep
  simp only [eqnRelabel,rootWitnessTerm,markPayload,packedBody,rawConsRename,zRelabel] at root
  have amountHere := renameInto funds j Δ keep
  rw [programRename,binaryInputsRename] at amountHere
  simp only [goal,orderRename,sucRelabel]
  exact exact_OpenContextMarkLeafFuel B β Δ (w.relabel j) k count amount (bound.relabel j)
    capReport root amountHere

#print axioms exact_OpenContextTypedMarkFuel

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextMarkFuelProofV1
