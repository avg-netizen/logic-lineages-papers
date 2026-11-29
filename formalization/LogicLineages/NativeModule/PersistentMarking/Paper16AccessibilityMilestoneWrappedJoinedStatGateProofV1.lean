module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatGateTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScanCompleteProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchControlChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof

/-! Frozen 2010d3b4. The original verifier reruns its own selected
witness, then the actual least readers install the guard on the raw tape. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatGateProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro zeroBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename)
open ID1Completion.InternalEqualityTest (equalityTest predecessor)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicApplicationShape (addressEmitter)
open NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof (addressGraph)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchControlChecks (exact_DispatchControlAST)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalFreshProbeDispatchProgram (literal afterPredecessor predOne)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename inputsRename moveReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (scratchBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2 (atEndpointValue)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
  (Accepted atEndpoint rankSame multisetEarlier chosenWitness scanWitness either)
open Paper16AccessibilityMilestoneConstructorCoordinatesScanTargetsV2
  (checkedCertificate scanGraph goodScanBinder goodScanRow)
open Paper16AccessibilityMilestoneConstructorCoordinatesScanCompleteProofV2 (exact_ScanCompleteBelowBound)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1
  (constructorHead numberedHeader ordinaryHeader)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (atCanonicalEndpoints emptyScratchTest endpointAddress)
open Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroProofV2 (eitherAcceptRight)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextReductTargetsV2
  (baseStep canonicalBaseStep scratchSame scratchEmpty)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedStatGateTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem headAtOrdinary (x : OTerm α)
    (present : D B Γ (unary ordinaryHeader (suc z) x)) :
    D B Γ (unary constructorHead (suc z) x) := by
  apply optionGraphCases numberedHeader ![x] (unary constructorHead (suc z) x)
  · intro β j Δ keep rejected
    rw [inputsRename] at rejected
    simp only [unaryRename,sucRelabel,zRelabel]
    have ordinary := moveReport j Δ keep ordinaryHeader (suc z) x present
    simp only [sucRelabel,zRelabel] at ordinary
    exact zeroBranchIntro numberedHeader ordinaryHeader (literal 1 1) (suc z)
      ![x.relabel j] rejected ordinary
  · intro β j Δ n _ accepted
    rw [inputsRename] at accepted
    simp only [unaryRename,sucRelabel,zRelabel]
    exact successorBranchIntro numberedHeader ordinaryHeader (literal 1 1) (suc z) n
      ![x.relabel j] accepted (literalGraph 1 ![x.relabel j])

private theorem endpointFromLeast (L : Program 3) (side : Fin 5) (xs : Fin 5 → OTerm α) (k : OTerm α)
    (h : D B Γ (programGraph L (suc k) ![xs 0,xs 1,xs side])) :
    D B Γ (programGraph (endpointAddress L side) (addressTerm (xs 0) (xs 1) k) xs) := by
  let selected : Program 5 := .composition L ![.projection 0,.projection 1,.projection side]
  have run : D B Γ (programGraph selected (suc k) xs) := by
    apply compositionValue L ![.projection 0,.projection 1,.projection side]
      (suc k) xs ![xs 0,xs 1,xs side] h
    intro j
    exact Fin.cases (projectionValue 0 xs)
      (Fin.cases (projectionValue 1 xs) (Fin.cases (projectionValue side xs) (fun i => Fin.elim0 i))) j
  have pred : D B Γ (programGraph predOne k ![suc k]) := by
    rw [exact_DispatchControlAST.2.2.1]
    exact predecessorSuccessor k
  have value : D B Γ (programGraph (afterPredecessor selected) k xs) := by
    unfold afterPredecessor
    apply compositionValue predOne _ k xs ![suc k] pred
    intro j
    obtain rfl := Fin.eq_zero j
    exact run
  apply compositionValue addressEmitter ![.projection 0,.projection 1,afterPredecessor selected]
    (addressTerm (xs 0) (xs 1) k) xs ![xs 0,xs 1,k] (addressGraph (xs 0) (xs 1) k)
  intro j
  exact Fin.cases (projectionValue 0 xs)
    (Fin.cases (projectionValue 1 xs) (Fin.cases value (fun i => Fin.elim0 i))) j

private theorem selectedFromScan (direct : Program 3) (coordinate : Program 1) (fuelProgram : Program 2)
    (x y source target fuel cert : OTerm α)
    (srcRead : D B Γ (unary coordinate source x)) (dstRead : D B Γ (unary coordinate target y))
    (fuelRead : D B Γ (programGraph fuelProgram fuel ![y,x]))
    (chosen : D B Γ (scanGraph direct fuel source target (suc cert))) :
    D B Γ (programGraph (chosenWitness direct coordinate fuelProgram) cert ![y,x]) := by
  let scanner := Program.composition (scanWitness direct)
    ![fuelProgram,atEndpoint coordinate 1,atEndpoint coordinate 0]
  have result : D B Γ (programGraph scanner (suc cert) ![y,x]) := by
    apply compositionValue (scanWitness direct) ![fuelProgram,atEndpoint coordinate 1,atEndpoint coordinate 0]
      (suc cert) ![y,x] ![fuel,source,target] chosen
    intro j
    exact Fin.cases fuelRead (Fin.cases (atEndpointValue coordinate 1 ![y,x] source srcRead)
      (Fin.cases (atEndpointValue coordinate 0 ![y,x] target dstRead) (fun k => Fin.elim0 k))) j
  apply compositionValue predecessor ![scanner] cert ![y,x] ![suc cert] (predecessorSuccessor cert)
  intro j
  obtain rfl := Fin.eq_zero j
  exact result

theorem exact_OpenStatMultisetEarlier : OpenStatMultisetEarlier := by
  intro direct coordinate fuelProgram B α Γ x y source target fuel witness srcRead dstRead fuelRead accepted bounded
  let test := multisetEarlier direct coordinate fuelProgram
  obtain ⟨existsChosen⟩ := exact_ScanCompleteBelowBound direct B α Γ fuel source target witness accepted bounded
  let β := α ⊕ Fin 1
  let j : α → β := Sum.inl
  let cert : OTerm β := .var (.inr 0)
  let H := goodScanBinder direct fuel source target
  let Δ := H :: Γ.map (fun p => p.relabel j)
  let src := source.relabel j
  let dst := target.relabel j
  let a := x.relabel j
  let b := y.relabel j
  let lim := fuel.relabel j
  have keep : ∀ p ∈ Γ, p.relabel j ∈ Δ := fun p inScope =>
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,inScope,rfl⟩)
  have own : D B Δ (goodScanRow direct lim src dst cert) := hyp
  have src' : D B Δ (unary coordinate src a) := by
    simpa only [unaryRename,src,a] using renameInto srcRead j Δ keep
  have dst' : D B Δ (unary coordinate dst b) := by
    simpa only [unaryRename,dst,b] using renameInto dstRead j Δ keep
  have fuel' : D B Δ (programGraph fuelProgram lim ![b,a]) := by
    simpa only [programRename,binaryInputsRename,a,b,lim] using renameInto fuelRead j Δ keep
  have selected := selectedFromScan direct coordinate fuelProgram a b src dst lim cert src' dst' fuel' (andL own)
  have result : D B Δ (Accepted test b a) := by
    apply compositionValue direct ![atEndpoint coordinate 1,chosenWitness direct coordinate fuelProgram,
        atEndpoint coordinate 0] (suc z) ![b,a] ![src,cert,dst] (andR own)
    intro k
    exact Fin.cases (atEndpointValue coordinate 1 ![b,a] src src')
      (Fin.cases selected (Fin.cases (atEndpointValue coordinate 0 ![b,a] dst dst')
        (fun l => Fin.elim0 l))) k
  have renamed : D B Δ ((Accepted test y x).relabel j) := by
    simpa only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel,a,b] using result
  obtain ⟨done⟩ := renamed
  exact ⟨Derivation.existentialElimination existsChosen done⟩

theorem exact_OpenStatCanonicalBaseGate : OpenStatCanonicalBaseGate := by
  intro L direct slot i types Q fuelProgram B α Γ ctx ty q w r a b x y source target ordinary noExtras rank decrease
  let test := canonicalBaseStep direct i slot types Q fuelProgram
  let xs : Fin 5 → OTerm α := ![ctx,ty,q,w,r]
  let head := atEndpoint constructorHead 0
  let extra := scratchBag i slot types true
  let empty := scratchEmpty i slot types true
  let same := scratchSame i slot types true
  have atHead : D B Γ (Accepted head y x) :=
    atEndpointValue constructorHead 0 ![y,x] (suc z) (headAtOrdinary y ordinary)
  have emptyRead : D B Γ (unary (emptyScratchTest extra) (suc z) y) := by
    apply compositionValue equalityTest ![extra,constantZero 1] (suc z) ![y] ![z,z] (equalitySelf z)
    exact fun k => Fin.cases noExtras (Fin.cases (constantZeroValue ![y]) (fun j => Fin.elim0 j)) k
  have isEmpty : D B Γ (Accepted empty y x) :=
    atEndpointValue (emptyScratchTest extra) 0 ![y,x] (suc z) emptyRead
  have ok : D B Γ (Accepted test y x) :=
    conjunctionAccept (baseStep direct Q fuelProgram) (conjunction head (either same empty)) ![y,x]
      (conjunctionAccept (rankSame Q) (multisetEarlier direct Q.base fuelProgram) ![y,x] rank decrease)
      (conjunctionAccept head (either same empty) ![y,x] atHead (eitherAcceptRight same empty isEmpty))
  apply compositionValue test ![endpointAddress L 4,endpointAddress L 2] (suc z) xs ![y,x] ok
  intro k
  exact Fin.cases (endpointFromLeast L 4 xs b target)
    (Fin.cases (endpointFromLeast L 2 xs a source) (fun j => Fin.elim0 j)) k

#print axioms exact_OpenStatMultisetEarlier
#print axioms exact_OpenStatCanonicalBaseGate

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatGateProofV1
