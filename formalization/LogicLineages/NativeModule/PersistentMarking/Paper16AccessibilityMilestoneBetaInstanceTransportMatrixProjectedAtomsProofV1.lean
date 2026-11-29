module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageValueProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNeutralAtomProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalSquareRootArithmeticSupportProof (strictWeakTrans)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody rawConsRename packedBodyRename)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (exact_OpenLiteralOtherTag)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowInternalLiteralNeutralAtomProof (zeroBelowSuccessor)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupProofV1 (exact_MatrixStageKeys)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageValueProofV1 (exact_MatrixTermFromStage)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem choose (tag : Nat) (fs : List (OTerm α))
    (pre post : List (Nat × Nat × Program 4)) (tape : Fin 4 → OTerm α)
    (source : D B Γ (programGraph matrixRaw (rawCons (numeral tag) (packedBody fs)) tape))
    (apart : ∀ row ∈ pre, tag ≠ row.1) :
    D B Γ (programGraph (matrixRoute (pre ++ (tag,fs.length,matrixRaw)::post))
      (rawCons (numeral tag) (packedBody fs)) tape) := by
  let raw := rawCons (numeral tag) (packedBody fs)
  induction pre with
  | nil =>
      have matched := (packedNode (body := B) (Γ := Γ) (literal 1 tag) (numeral tag)
        fs (literalGraph tag ![raw])).1
      have take := unaryGraph (nodeGood (literal 1 tag) fs.length) matrixRaw (suc z) raw tape matched source
      exact successorBranchIntro (matrixTermProbe tag fs.length) (matrixRoute post) matrixRaw
        raw z tape take source
  | cons row tail ih =>
      obtain ⟨k,a,P⟩ := row
      have no := exact_OpenLiteralOtherTag (B := B) (Γ := Γ) k tag a fs (apart (k,a,P) List.mem_cons_self)
      have skipped := unaryGraph (nodeGood (literal 1 k) a) matrixRaw z raw tape no source
      exact zeroBranchIntro (matrixTermProbe k a) (matrixRoute (tail ++ (tag,fs.length,matrixRaw)::post))
        P raw tape skipped (ih (fun q found => apart q (List.mem_cons_of_mem _ found)))

private theorem retained (bound : Program 3) (tag : Nat) (fs : List (OTerm α))
    (input depth : OTerm α) (pre post : List (Nat × Nat × Program 4))
    (layout : matrixTermCases bound = pre ++ (tag,fs.length,matrixRaw)::post)
    (apart : ∀ row ∈ pre, tag ≠ row.1) :
    D B Γ (programGraph (singletonMatrixValue bound) (suc (rawCons (numeral tag) (packedBody fs)))
      ![input,depth,rawCons (numeral tag) (packedBody fs)]) := by
  let raw := rawCons (numeral tag) (packedBody fs)
  have start : D B Γ (ltF z raw) :=
    zeroBelowSuccessor (pairTerm (numeral tag) (packedBody fs))
  have rank : D B Γ (ltF z (pairTerm depth raw)) :=
    strictWeakTrans z raw (pairTerm depth raw) start (exact_OpenRawConsBounds B α Γ depth raw).2
  apply exact_MatrixTermFromStage bound B α Γ input depth raw raw rank
  intro β j Δ prior old keep key table
  let parts := fs.map (fun t => t.relabel j)
  let raw' := rawCons (numeral tag) (packedBody parts)
  let tape : Fin 4 → OTerm β := ![prior,old,input.relabel j,z]
  have parsed := (exact_MatrixStageKeys B β Δ prior old (input.relabel j) (depth.relabel j)
    raw' (by simpa only [raw,rawConsRename,numeralRename,packedBodyRename,parts] using key)).2
  have chosen := choose tag parts pre post tape parsed apart
  simp only [parts,List.length_map] at chosen
  simpa only [layout,raw,rawConsRename,numeralRename,packedBodyRename,parts] using chosen

theorem exact_MatrixRetainedAtoms : MatrixRetainedAtoms := by
  intro bound B α Γ input depth ty
  constructor
  · intro name
    let rest := [(1,2,matrixBound bound),(2,2,matrixLambda),(3,1,matrixRaw),
      (4,2,matrixOrdinary),(5,5,matrixNumbered),(6,4,matrixAuxiliary)]
    exact retained bound 0 [ty,name] input depth [] rest rfl (by simp)
  · let pre := [(0,2,matrixRaw),(1,2,matrixBound bound),(2,2,matrixLambda)]
    let rest := [(4,2,matrixOrdinary),(5,5,matrixNumbered),(6,4,matrixAuxiliary)]
    apply retained bound 3 [ty] input depth pre rest rfl
    intro row found
    simp only [pre,List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with h|h|h <;> subst row <;> simp

#print axioms exact_MatrixRetainedAtoms

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsProofV1
