module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsSourceTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFAbsRawProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsSourceFrameProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootLeafProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootCallPayloadProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaPrefixScopeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

/-! Frozen target SHA-256 769e01e669d09cc340cf7b5dd2ef8c0c9c66e85c1ec42068e4a8426370420b87. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsSourceProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (programRename projectionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (refl trans)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralLambdaPrefixScopeProof (fiveInputsRename)
open NumberedWindowInternalLiteralRootCallPayloadProof (exact_OpenLiteralRootCallPayload)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (readNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalSparseRawTick (rootTest rootCall)
open Paper16AccessibilityMilestoneCommonTupleFAbsRawProofV1 (exact_OpenWrappedFAbsLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (rawRootAt)
open Paper16AccessibilityMilestoneSharedExchangeFAbsSourceFrameProofV1 (exact_OpenFAbsSourceFrame)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1 (exact_SparseConsCongruence)
open Paper16AccessibilityMilestoneWrappedJoinedFAbsSourceTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedRootLeafProofV1 (exact_OpenRootWitnessEquation)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph

theorem exact_OpenFAbsRootWitness : OpenFAbsRootWitness := by
  intro B α Γ ctx ty q w r payload checked
  let xs : Fin 5 → OTerm α := ![ctx,ty,q,w,r]
  let tape : Fin 3 → OTerm α := ![q,w,r]
  let test := guard 5 0
  have reports : D B Γ (bit (conjunction rootTest (rootCall test)) tape) := by
    apply compositionRecover (conjunction rootTest (rootCall test))
      ![.projection 2,.projection 3,.projection 4] (suc z) xs tape checked
    intro i
    exact Fin.cases (projectionValue 2 xs)
      (Fin.cases (projectionValue 3 xs) (Fin.cases (projectionValue 4 xs) (fun j => Fin.elim0 j))) i
  obtain ⟨parts⟩ := conjunctionRecover rootTest (rootCall test) tape reports
  have positive : D B Γ (bit rootTest tape) := ⟨Derivation.conjunctionLeft parts⟩
  let goal := eqn w (rootWitnessTerm payload)
  apply exact_OpenLiteralRootCallPayload test tape goal ⟨Derivation.conjunctionRight parts⟩
  intro β j Δ actual keep read good
  rw [tripleInputsRename] at read
  have root := renameInto positive j Δ keep
  simp only [tape,bit,programRename,tripleInputsRename,sucRelabel,zRelabel] at root
  have envelope := exact_OpenRootWitnessEquation B β Δ (q.relabel j) (w.relabel j) (r.relabel j) actual root read
  let openTape : Fin 3 → OTerm β := ![q.relabel j,actual,r.relabel j]
  have shape : D B Δ (unary (nodeGood (literal 1 5) 0) (suc z) actual) := by
    change D B Δ (programGraph
      (.composition (nodeGood (literal 1 5) 0) ![.projection 1]) (suc z) openTape) at good
    apply compositionRecover (nodeGood (literal 1 5) 0) ![.projection 1]
      (suc z) openTape ![actual] good
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 openTape
  let full : OTerm β := rawCons (numeral 5) (packedBody [])
  have fixed : D B Δ (eqn actual full) :=
    readNode (literal 1 5) actual (numeral 5) [] (literalGraph 5 ![actual]) shape trivial
  have inner := exact_SparseConsCongruence B β Δ actual full z z fixed ⟨refl z⟩
  have frame := exact_SparseConsCongruence B β Δ z z (rawCons actual z) (rawCons full z) ⟨refl z⟩ inner
  have replaced : D B Δ (eqn (w.relabel j) (rootWitnessTerm full)) :=
    ⟨trans (Classical.choice envelope) (Classical.choice frame)⟩
  simpa only [goal,payload,full,eqnRelabel,rootWitnessTerm,rawConsRename,packedBody,numeralRename,zRelabel] using replaced

theorem exact_OpenWrappedFAbsSource : OpenWrappedFAbsSource := by
  intro S K W A C s Va Ann H leaves rawBase base rawT V T window Qr
    front leaf old installed B α Γ ctx ty q w r goal raw root use
  have witness := exact_OpenFAbsRootWitness B α Γ ctx ty q w r root
  have localLeaf := exact_OpenWrappedFAbsLeaf S K W A C s Va Ann H leaves rawBase base rawT V T window Qr
    installed B α Γ ctx ty q w r raw witness
  exact exact_OpenFAbsSourceFrame Va (Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1.labelFrontLeaf leaves)
    B α Γ q (rawCons (numeral 5) (packedBody [])) r goal localLeaf use

#print axioms exact_OpenFAbsRootWitness
#print axioms exact_OpenWrappedFAbsSource

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsSourceProofV1
