module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserScopeProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSparseParsedCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermReportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginalRawConsUnionReportThinProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalApplicationStepPeelSupportProof (andLeft andRight andIntro)
open ID1Completion.InternalControlGraphSupportProof
  (programRename compositionValue headTransport valueUnique outputTransport)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm congSuc cancelSuc)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename tripleInputsRename)
open NumberedWindowInternalSparseFieldParserThinOpenConsProof (exact_OriginalSparseParserNil)
open NumberedWindowInternalOriginalRawConsUnionReportThinProof (actualRawConsParser)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapCasesProofV1
  (exact_ScratchMapNilRead exact_ScratchMapConsCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportSparseParsedCasesProofV2 (exact_SparseParsedCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsProofV1 (exact_MatrixEmptyArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermReportProofV1 (exact_MatrixTermReportCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsProofV1 (exact_MatrixProjectedCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserScopeProofV2
  (exact_MatrixScratchAtRawIntro exact_MatrixScratchAtRawUse exact_MatrixScratchEarlierRaw
    exact_MatrixScratchRawInduction matrixScratchAtRawRename matrixScratchBelowRawRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem thirdTransport (F : Program 3) (input depth s t out : OTerm α)
    (equal : D B Γ (eqn s t))
    (seen : D B Γ (programGraph F out ![input,depth,s])) :
    D B Γ (programGraph F out ![input,depth,t]) := by
  unfold programGraph at seen ⊢
  apply graphInputTransport B α 3 Γ _ out ![input,depth,s] ![input,depth,t] _ seen
  intro i
  rw [onEquality]
  exact Fin.cases ⟨refl input⟩ (Fin.cases ⟨refl depth⟩
    (Fin.cases equal (fun k => Fin.elim0 k))) i

private theorem physicalEntry (bound : Program 3) (input depth raw out : OTerm α)
    (observed : D B Γ (programGraph (singletonMatrixValue bound) (suc out) ![input,depth,raw])) :
    D B Γ (programGraph (matrixScratchEntry bound) out ![input,depth,raw]) := by
  apply compositionValue predecessor (fun _ : Fin 1 => singletonMatrixValue bound)
    out ![input,depth,raw] ![suc out] (predecessorSuccessor out)
  intro i
  obtain rfl := Fin.eq_zero i
  exact observed

private theorem emptyParser (bound : Program 3) (raw input depth decoded rawMapped scratchMapped : OTerm α)
    (rawZero : D B Γ (eqn raw z)) (scratchZero : D B Γ (eqn decoded z))
    (computed : D B Γ (programGraph (matrixArgumentValue bound) rawMapped ![input,depth,raw]))
    (scratch : D B Γ (programGraph (scratchMap (matrixScratchEntry bound))
      scratchMapped ![decoded,input,depth])) :
    D B Γ (parserGraph (suc scratchMapped) rawMapped) := by
  let F := matrixScratchEntry bound
  let R := matrixArgumentValue bound
  have first := thirdTransport R input depth raw z rawMapped rawZero computed
  have sameRaw := valueUnique R z rawMapped ![input,depth,z]
    (exact_MatrixEmptyArgumentValue bound B α Γ input depth) first
  have second := headTransport (scratchMap F) scratchMapped decoded z ![input,depth] scratchZero scratch
  have sameScratch := exact_ScratchMapNilRead F B α Γ input depth scratchMapped second
  have result := outputTransport parser (suc z) (suc scratchMapped) ![z]
    (sameScratch.map (fun e => congSuc (symm e))) exact_OriginalSparseParserNil
  exact headTransport parser (suc scratchMapped) z rawMapped Fin.elim0 sameRaw result

private theorem tailParser (bound : Program 3)
    (tail input depth decoded rawMapped scratchMapped : OTerm α)
    (scopedLaw : D B Γ (matrixScratchAtRaw bound tail))
    (parsed : D B Γ (parserGraph (suc decoded) tail))
    (rawMap : D B Γ (programGraph (matrixArgumentValue bound) rawMapped ![input,depth,tail]))
    (scratchMapReport : D B Γ (programGraph (scratchMap (matrixScratchEntry bound))
      scratchMapped ![decoded,input,depth])) :
    D B Γ (parserGraph (suc scratchMapped) rawMapped) := by
  obtain ⟨rule⟩ := exact_MatrixScratchAtRawUse bound tail
    ![input,depth,decoded,rawMapped,scratchMapped] scopedLaw
  have active : D B Γ (matrixScratchInputs bound tail input depth decoded rawMapped ⊓
      programGraph (scratchMap (matrixScratchEntry bound)) scratchMapped ![decoded,input,depth]) :=
    andIntro (andIntro parsed rawMap) scratchMapReport
  obtain ⟨reports⟩ := active
  exact ⟨Derivation.implicationElimination rule reports⟩

set_option maxHeartbeats 540000 in
private theorem writeCons (bound : Program 3)
    (input depth head tail scratchTail rawMapped scratchMapped mappedHead mappedTail : OTerm α)
    (tailLaw : D B Γ (matrixScratchAtRaw bound tail))
    (sourceTail : D B Γ (parserGraph (suc scratchTail) tail))
    (rawList : D B Γ (programGraph (matrixArgumentValue bound) rawMapped ![input,depth,rawCons head tail]))
    (atHead : D B Γ (programGraph (singletonMatrixValue bound) (suc mappedHead) ![input,depth,head]))
    (atTail : D B Γ (programGraph (scratchMap (matrixScratchEntry bound))
      mappedTail ![scratchTail,input,depth]))
    (packed : D B Γ (consGraph scratchMapped mappedHead mappedTail)) :
    D B Γ (parserGraph (suc scratchMapped) rawMapped) := by
  apply programCases (matrixArgumentValue bound) ![input,depth,tail]
    (parserGraph (suc scratchMapped) rawMapped)
  intro β j Δ rawTail keep matrixTail
  simp only [tripleInputsRename] at matrixTail
  have ih := renameInto tailLaw j Δ keep
  rw [matrixScratchAtRawRename] at ih
  have old := renameInto sourceTail j Δ keep
  simp only [parserRename,sucRelabel] at old
  have full := renameInto rawList j Δ keep
  simp only [programRename,tripleInputsRename,rawConsRename] at full
  have h := renameInto atHead j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel] at h
  have t := renameInto atTail j Δ keep
  simp only [programRename,tripleInputsRename] at t
  have cell := renameInto packed j Δ keep
  rw [consGraphRename] at cell
  let a := input.relabel j
  let d := depth.relabel j
  let H := mappedHead.relabel j
  let T := mappedTail.relabel j
  let raw := rawMapped.relabel j
  let scratch := scratchMapped.relabel j
  have recursive := tailParser bound (tail.relabel j) a d (scratchTail.relabel j) rawTail T
    ih old matrixTail t
  have made := exact_MatrixProjectedCons bound B β Δ a d (head.relabel j) (tail.relabel j)
    H rawTail h matrixTail
  have same := valueUnique (matrixArgumentValue bound) (rawCons H rawTail) raw
    ![a,d,rawCons (head.relabel j) (tail.relabel j)] made full
  have parsed := actualRawConsParser H rawTail T scratch recursive cell
  simp only [parserRename,sucRelabel]
  exact headTransport parser (suc scratch) (rawCons H rawTail) raw Fin.elim0 same parsed

set_option maxHeartbeats 540000 in
private theorem matchEntry (bound : Program 3)
    (input depth head tail scratchTail rawMapped scratchMapped mappedHead mappedTail : OTerm α)
    (tailLaw : D B Γ (matrixScratchAtRaw bound tail))
    (sourceTail : D B Γ (parserGraph (suc scratchTail) tail))
    (rawList : D B Γ (programGraph (matrixArgumentValue bound) rawMapped ![input,depth,rawCons head tail]))
    (atHead : D B Γ (programGraph (matrixScratchEntry bound) mappedHead ![input,depth,head]))
    (atTail : D B Γ (programGraph (scratchMap (matrixScratchEntry bound)) mappedTail ![scratchTail,input,depth]))
    (packed : D B Γ (consGraph scratchMapped mappedHead mappedTail)) :
    D B Γ (parserGraph (suc scratchMapped) rawMapped) := by
  let goal := parserGraph (suc scratchMapped) rawMapped
  apply exact_MatrixTermReportCases bound B α Γ input depth head goal
  intro β j Δ _ term keep _ _ seen
  have ih := renameInto tailLaw j Δ keep
  rw [matrixScratchAtRawRename] at ih
  have old := renameInto sourceTail j Δ keep
  simp only [parserRename,sucRelabel] at old
  have full := renameInto rawList j Δ keep
  simp only [programRename,tripleInputsRename,rawConsRename] at full
  have h := renameInto atHead j Δ keep
  have t := renameInto atTail j Δ keep
  simp only [programRename,tripleInputsRename] at h t
  have cell := renameInto packed j Δ keep
  rw [consGraphRename] at cell
  let a := input.relabel j
  let d := depth.relabel j
  let H := mappedHead.relabel j
  let coords : Fin 3 → OTerm β := ![a,d,head.relabel j]
  have equal := valueUnique (matrixScratchEntry bound) term H coords
    (physicalEntry bound a d (head.relabel j) term seen) h
  have expected := outputTransport (singletonMatrixValue bound) (suc term) (suc H)
    coords (equal.map congSuc) seen
  simp only [goal,parserRename,sucRelabel]
  exact writeCons bound a d (head.relabel j) (tail.relabel j) (scratchTail.relabel j)
    (rawMapped.relabel j) (scratchMapped.relabel j) H (mappedTail.relabel j)
    ih old full expected t cell

set_option maxHeartbeats 550000 in
private theorem atCons (bound : Program 3)
    (raw input depth head tail decoded scratchTail rawMapped scratchMapped : OTerm α)
    (shape : D B Γ (eqn raw (rawCons head tail)))
    (tailLaw : D B Γ (matrixScratchAtRaw bound tail))
    (sourceTail : D B Γ (parserGraph (suc scratchTail) tail))
    (rawMap : D B Γ (programGraph (matrixArgumentValue bound) rawMapped ![input,depth,raw]))
    (sourceCell : D B Γ (consGraph decoded head scratchTail))
    (scratchImage : D B Γ (programGraph (scratchMap (matrixScratchEntry bound))
      scratchMapped ![decoded,input,depth])) :
    D B Γ (parserGraph (suc scratchMapped) rawMapped) := by
  let goal := parserGraph (suc scratchMapped) rawMapped
  have rawList := thirdTransport (matrixArgumentValue bound) input depth raw (rawCons head tail)
    rawMapped shape rawMap
  apply exact_ScratchMapConsCases (matrixScratchEntry bound) B α Γ decoded input depth
    head scratchTail scratchMapped goal sourceCell scratchImage
  intro β j Δ mappedHead mappedTail keep atHead atTail packed
  have ih := renameInto tailLaw j Δ keep
  rw [matrixScratchAtRawRename] at ih
  have old := renameInto sourceTail j Δ keep
  simp only [parserRename,sucRelabel] at old
  have full := renameInto rawList j Δ keep
  simp only [programRename,tripleInputsRename,rawConsRename] at full
  simp only [goal,parserRename,sucRelabel]
  exact matchEntry bound (input.relabel j) (depth.relabel j) (head.relabel j) (tail.relabel j)
    (scratchTail.relabel j) (rawMapped.relabel j) (scratchMapped.relabel j) mappedHead mappedTail
    ih old full atHead atTail packed

set_option maxHeartbeats 570000 in
private theorem step : MatrixScratchParserStep := by
  intro bound B α Γ raw ih
  apply exact_MatrixScratchAtRawIntro bound raw
  intro β j Δ v keep
  let r := raw.relabel j
  let F := matrixScratchEntry bound
  let A := matrixScratchInputs bound r (v 0) (v 1) (v 2) (v 3) ⊓
    programGraph (scratchMap F) (v 4) ![v 2,v 0,v 1]
  let Θ := A :: Δ
  have active : D B Θ A := ⟨Derivation.hypothesis List.mem_cons_self⟩
  have earlier := renameInto ih j Θ (fun f mem => List.mem_cons_of_mem _ (keep f mem))
  rw [matrixScratchBelowRawRename] at earlier
  have source := andLeft (andLeft active)
  have rawImage := andRight (andLeft active)
  have scratchImage := andRight active
  let goal := parserGraph (suc (v 4)) (v 3)
  suffices proof : D B Θ goal by
    obtain ⟨p⟩ := proof
    exact ⟨Derivation.implicationIntroduction p⟩
  apply exact_SparseParsedCases B β Θ r (v 2) goal source
  · intro Ξ stay empty sourceZero
    exact emptyParser bound r (v 0) (v 1) (v 2) (v 3) (v 4) empty sourceZero
      (rawImage.map (Derivation.weakening stay)) (scratchImage.map (Derivation.weakening stay))
  · intro γ k Ξ head tail scratchTail stay shape smaller parsed sourceCell
    have older := renameInto earlier k Ξ stay
    rw [matrixScratchBelowRawRename] at older
    have law := exact_MatrixScratchEarlierRaw bound (r.relabel k) tail smaller older
    have computed := renameInto rawImage k Ξ stay
    have decoded := renameInto scratchImage k Ξ stay
    simp only [ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof.graph3Rename] at computed
    simp only [programRename,tripleInputsRename] at decoded
    simp only [goal,parserRename,sucRelabel]
    exact atCons bound (r.relabel k) ((v 0).relabel k) ((v 1).relabel k) head tail
      ((v 2).relabel k) scratchTail ((v 3).relabel k) ((v 4).relabel k)
      shape law parsed computed sourceCell decoded

theorem exact_MatrixScratchParser : MatrixScratchParser := by
  intro bound B α Γ raw input depth decoded rawMapped scratchMapped source
  let F := scratchMap (matrixScratchEntry bound)
  have all := exact_MatrixScratchRawInduction step bound B α Γ raw
  constructor
  · exact tailParser bound raw input depth decoded rawMapped scratchMapped
      all (andLeft source) (andRight source)
  · intro parsed
    apply programCases F ![decoded,input,depth] _
    intro β j Δ image keep selected
    simp only [tripleInputsRename] at selected
    have root := renameInto (andLeft source) j Δ keep
    simp only [parserRename,sucRelabel] at root
    have fresh := renameInto parsed j Δ keep
    simp only [parserRename,sucRelabel] at fresh
    have rawImage := renameInto (andRight source) j Δ keep
    simp only [ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof.graph3Rename] at rawImage
    have law := renameInto all j Δ keep
    rw [matrixScratchAtRawRename] at law
    have expected := tailParser bound (raw.relabel j) (input.relabel j) (depth.relabel j) (decoded.relabel j)
      (rawMapped.relabel j) image law root rawImage selected
    have same := valueUnique parser (suc image) (suc (scratchMapped.relabel j)) ![rawMapped.relabel j]
      expected fresh
    rw [ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof.graph3Rename]
    exact outputTransport F image (scratchMapped.relabel j)
      ![decoded.relabel j,input.relabel j,depth.relabel j] (same.map cancelSuc) selected

#print axioms exact_MatrixScratchParser

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserProofV2
