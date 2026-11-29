module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectOwnerTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof

/-! Frozen target SHA-256 c8e264f6aedcd838275abfe3049e8497857774065fa51d61381fe1e671b7f66e. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectOwnerProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalProbeTargets (typeCode)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (canonicalLower endpointAddress)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (lowerSeed selectAddress selectRawField selectTyped)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryTape)
open Paper16AccessibilityMilestoneWrappedJoinedSelectOwnerTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1 (rawSelectOwnerTerm)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem consOnTape (p q : Program 5) (a b : OTerm α) (xs : Fin 5 → OTerm α)
    (h : D B Γ (programGraph p a xs)) (t : D B Γ (programGraph q b xs)) :
    D B Γ (programGraph (consOf p q) (rawCons a b) xs) := by
  change D B Γ (programGraph (.composition fieldCons (Fin.cons p (Fin.cons q Fin.elim0))) (rawCons a b) xs)
  apply compositionValue fieldCons (Fin.cons p (Fin.cons q Fin.elim0)) (rawCons a b) xs ![a,b] (consGraph a b)
  exact fun i => Fin.cases h (Fin.cases t (fun n => Fin.elim0 n)) i

theorem exact_SelectOwnerRawSeedGraph : SelectOwnerRawSeedGraph := by
  intro σ B α Γ ctx ty q w r f ann label bases extras source
  let xs : Fin 5 → OTerm α := ![ctx,ty,q,w,r]
  let node := labelOutput f ann (suc label) bases extras
  have fields := (packedNode (body := B) (Γ := Γ) (literal 1 5) (numeral 5)
    [f,ann,suc label,bases,extras] (literalGraph 5 ![node])).2
  have read (n : Nat) (value : OTerm α) (held : D B Γ (unary (field n) value node)) :
      D B Γ (programGraph (selectRawField n) value xs) := by
    apply compositionValue (field n) ![.projection 2] value xs ![q]
      (exchangeImageUnaryTape (field n) node q value (source.map symm) held)
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 2 xs
  have prior : D B Γ (programGraph (.composition predecessor ![selectRawField 2]) label xs) := by
    apply compositionValue predecessor ![selectRawField 2] label xs ![suc label] (predecessorSuccessor label)
    intro i
    obtain rfl := Fin.eq_zero i
    exact read 2 (suc label) fields.2.2.1
  exact consOnTape _ _ _ _ xs (literalGraph 5 xs)
    (consOnTape _ _ _ _ xs (read 0 f fields.1)
      (consOnTape _ _ _ _ xs (literalGraph (encodeTy σ) xs)
        (consOnTape _ _ _ _ xs prior
          (consOnTape _ _ _ _ xs (read 3 bases fields.2.2.2.1)
            (consOnTape _ _ _ _ xs (read 4 extras fields.2.2.2.2.1) (constantZeroValue xs))))))

theorem exact_SelectOwnerTypedLowerGraphs : SelectOwnerTypedLowerGraphs := by
  intro i L G types Qc H σ B α Γ xs source child arg read fromSource typed lower
  let ty := typeCode (formulaType σ)
  constructor
  · apply compositionValue H ![literal 5 ty,arg] (suc z) xs ![numeral ty,child] typed
    exact fun j => Fin.cases (literalGraph ty xs) (Fin.cases read (fun n => Fin.elim0 n)) j
  · apply compositionValue (canonicalLower i G types Qc) ![arg,endpointAddress L 2]
      (suc z) xs ![child,source] lower
    exact fun j => Fin.cases read (Fin.cases fromSource (fun n => Fin.elim0 n)) j

#print axioms exact_SelectOwnerRawSeedGraph
#print axioms exact_SelectOwnerTypedLowerGraphs

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectOwnerProofV1
