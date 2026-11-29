module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramWitnessRowTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenLowerProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramWitnessRowProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept constantZeroValue)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary edgeCodeTerm hopCodeTerm)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalFreshProbeDispatchProgram (literal predOne)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalLiteralBetaLeafProof (instanceAt)
open NumberedWindowInternalLiteralSingletonBoundOpenLowerProof (exact_OpenPredOneSuccessor)
open Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3 (applicationAddress applicationCheck rawBetaWitness)
open Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2 (betaPayload)
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedTargetsV2
open Paper16AccessibilityMilestoneBetaTargetProgramWitnessRowTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem consAt (p q : Program 3) (left right : OTerm α) (xs : Fin 3 → OTerm α)
    (a : D B Γ (programGraph p left xs)) (b : D B Γ (programGraph q right xs)) :
    D B Γ (programGraph (consOf p q) (rawCons left right) xs) := by
  unfold consOf
  apply compositionValue fieldCons (Fin.cons p (Fin.cons q Fin.elim0))
    (rawCons left right) xs ![left,right] (consGraph left right)
  intro i
  exact Fin.cases a (Fin.cases b (fun k => Fin.elim0 k)) i

theorem exact_WitnessCertificateValue : WitnessCertificateValue := by
  intro B α Γ q r after
  let xs : Fin 3 → OTerm α := ![q,r,after]
  let nilCode := constantZero 3
  have nilAt : D B Γ (programGraph nilCode z xs) := constantZeroValue xs
  let payload := consOf (literal 3 6) nilCode
  have payloadAt : D B Γ (programGraph payload betaPayload xs) :=
    consAt (literal 3 6) nilCode (numeral 6) z xs (literalGraph 6 xs) nilAt
  have wrappedAt := consAt payload nilCode (betaPayload : OTerm α) z xs payloadAt nilAt
  let w : OTerm α := rootWitnessTerm betaPayload
  have witnessAt : D B Γ (programGraph rawBetaWitness w xs) :=
    consAt nilCode (consOf payload nilCode) z (rawCons betaPayload z) xs nilAt wrappedAt
  let edgeTail := consOf rawBetaWitness nilCode
  let edgeResult := consOf (.projection 1) edgeTail
  let edgeSource := consOf (.projection 0) edgeResult
  let edge := consOf (literal 3 1) edgeSource
  have innerTail := consAt rawBetaWitness nilCode w z xs witnessAt nilAt
  have innerResult := consAt (.projection 1) edgeTail r (rawCons w z) xs (projectionValue 1 xs) innerTail
  have innerSource := consAt (.projection 0) edgeResult q (rawCons r (rawCons w z))
    xs (projectionValue 0 xs) innerResult
  have edgeAt : D B Γ (programGraph edge (edgeCodeTerm q w r) xs) :=
    consAt (literal 3 1) edgeSource (numeral 1) (rawCons q (rawCons r (rawCons w z)))
      xs (literalGraph 1 xs) innerSource
  have outerTail := consAt edge nilCode (edgeCodeTerm q w r) z xs edgeAt nilAt
  have outerResult := consAt (.projection 2) (consOf edge nilCode) after
    (rawCons (edgeCodeTerm q w r) z) xs (projectionValue 2 xs) outerTail
  exact consAt (literal 3 2) (consOf (.projection 2) (consOf edge nilCode)) (numeral 2)
    (rawCons after (rawCons (edgeCodeTerm q w r) z)) xs (literalGraph 2 xs) outerResult

private theorem slotValue (p : Program 1) (k : Fin 4) (out : OTerm α)
    (xs : Fin 4 → OTerm α) (h : D B Γ (unary p out (xs k))) :
    D B Γ (programGraph (atWitnessSlot p k) out xs) := by
  apply compositionValue p ![.projection k] out xs ![xs k] h
  intro i
  obtain rfl := Fin.eq_zero i
  exact projectionValue k xs

private theorem witnessCoordinates (x u y q pool : OTerm α) (i : Fin 3) :
    D B Γ (programGraph (unbundle i) ((![x,u,y] : Fin 3 → OTerm α) i) ![rawCons x u,y,q,pool]) := by
  let xs : Fin 4 → OTerm α := ![rawCons x u,y,q,pool]
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) x u
  have head := slotValue cellHead 0 x xs ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩
  have tail := slotValue cellTail 0 u xs ⟨Derivation.conjunctionRight (Derivation.conjunctionRight cell)⟩
  exact Fin.cases head (Fin.cases tail (Fin.cases (projectionValue 1 xs) (fun i => Fin.elim0 i))) i

private theorem tapeFromOutputs (U : Program 2) (x u y q pool r after : OTerm α)
    (result : D B Γ (programGraph (witnessInstance U) r ![rawCons x u,y,q,pool]))
    (chosen : D B Γ (programGraph (atWitnessSlot rawLeast 1) after ![rawCons x u,y,q,pool])) :
    D B Γ (programGraph (witnessTape U) (hopCodeTerm after q (rootWitnessTerm betaPayload) r)
      ![rawCons x u,y,q,pool]) := by
  let xs : Fin 4 → OTerm α := ![rawCons x u,y,q,pool]
  apply compositionValue witnessCertificate ![.projection 2,witnessInstance U,atWitnessSlot rawLeast 1]
    (hopCodeTerm after q (rootWitnessTerm betaPayload) r) xs ![q,r,after]
    (exact_WitnessCertificateValue B α Γ q r after)
  intro i
  exact Fin.cases (projectionValue 2 xs) (Fin.cases result (Fin.cases chosen (fun k => Fin.elim0 k))) i

private theorem singletonAt (U : Program 2) (x u y q pool r : OTerm α)
    (held : D B Γ (programGraph (instanceAt U) (suc r) ![q,z,z])) :
    D B Γ (programGraph (witnessInstance U) r ![rawCons x u,y,q,pool]) := by
  let xs : Fin 4 → OTerm α := ![rawCons x u,y,q,pool]
  let pick : Program 4 := .composition (instanceAt U) ![.projection 2,constantZero 4,constantZero 4]
  have inst : D B Γ (programGraph pick (suc r) xs) := by
    apply compositionValue (instanceAt U) ![.projection 2,constantZero 4,constantZero 4]
      (suc r) xs ![q,z,z] held
    intro i
    exact Fin.cases (projectionValue 2 xs)
      (Fin.cases (constantZeroValue xs) (Fin.cases (constantZeroValue xs) (fun k => Fin.elim0 k))) i
  apply compositionValue predOne ![pick] r xs ![suc r] (exact_OpenPredOneSuccessor r)
  intro i
  obtain rfl := Fin.eq_zero i
  exact inst

theorem exact_WitnessCheckIntro : WitnessCheckIntro := by
  intro p h L U B α Γ x u y pool q ctx ty after r t address app dst singleton physical
  let xs : Fin 4 → OTerm α := ![rawCons x u,y,q,pool]
  let hd := hopCodeTerm after q (rootWitnessTerm betaPayload) r
  have app₁ : D B Γ (programGraph (applicationCheck p L) (suc z) ![x,u,y]) := by
    apply compositionValue p ![.projection 0,.projection 1,applicationAddress L]
      (suc z) ![x,u,y] ![x,u,t] app
    intro i
    exact Fin.cases (projectionValue 0 ![x,u,y])
      (Fin.cases (projectionValue 1 ![x,u,y]) (Fin.cases address (fun k => Fin.elim0 k))) i
  have app₄ := compositionValue (applicationCheck p L) unbundle (suc z) xs ![x,u,y]
    app₁ (witnessCoordinates x u y q pool)
  have t₄ := compositionValue (applicationAddress L) unbundle t xs ![x,u,y]
    address (witnessCoordinates x u y q pool)
  obtain ⟨target⟩ := dst
  have chosen := slotValue rawLeast 1 after xs
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight (Derivation.conjunctionRight target))⟩
  have tape := tapeFromOutputs U x u y q pool r after (singletonAt U x u y q pool r singleton) chosen
  let slots : Fin 3 → Program 4 := ![witnessApplication L,witnessTape U,.projection 1]
  have hop : D B Γ (programGraph (.composition h slots) (suc z) xs) := by
    apply compositionValue h slots (suc z) xs ![t,hd,y] physical
    intro i
    exact Fin.cases t₄ (Fin.cases tape (Fin.cases (projectionValue 1 xs) (fun k => Fin.elim0 k))) i
  exact conjunctionAccept (.composition (applicationCheck p L) unbundle) (.composition h slots) xs app₄ hop

#print axioms exact_WitnessCertificateValue
#print axioms exact_WitnessCheckIntro

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramWitnessRowProofV2

