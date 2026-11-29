module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierAtomsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBottomFrontOpenProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverInstallNonAuxWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLexicalBaseCutProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTapeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierAtomsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue successorValue)
open LogicLineages.ComputabilityKnowledge GorbowPRProgram GorbowVerifierNormalization
open NumberedWindowScalarAlgorithm (Settings)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody makeUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparseRawRunRootTapeProof (rejectLeft)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverTypeLeavesTargets (typeLeafTerm)
open NumberedWindowInternalCoverTypeLeafIntrinsicTargets (onRaw leafTypeTest leafIntrinsicBase)
open NumberedWindowInternalCoverNamedResultTargets (storedTypeResult namedResultAt namedResultBase namedPositiveResult)
open NumberedWindowInternalCoverNamedLeafIntrinsicTargets (namedGrammarAt namedGrammarBase grammarGuard)
open NumberedWindowInternalCoverLexicalBoundWindowTargets (lexicalBoundBase lexicalGuard)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open NumberedWindowInternalCoverHeadWindowTargets (headBaseAt grammarHeadBase headPositive)
open NumberedWindowInternalCoverNumberedTypeWindowTargets (numberedTypeBase numberedTypeGuard numberedTypeWindow)
open NumberedWindowInternalSettingsGrammarGuardDefinitions (grammarTypeAt refitGuard)
open NumberedWindowInternalCoverInstallNonAuxWindowProof (exact_OpenCoverInstallNonAuxWindow)
open NumberedWindowInternalAuxWindowOpenTargets (windowGraph)
open NumberedWindowInternalCoverLambdaLexicalBaseCutProof (liftRawReport)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (exact_OpenLiteralOtherTag)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (contextParsed variableWindowValue)
open Paper16AccessibilityMilestoneStructuralStackBottomFrontTargetsV2 (bottomFrontWindow)
open Paper16AccessibilityMilestoneStructuralStackBottomFrontOpenProofV2 (exact_OpenBottomFrontWindow)
open Paper16AccessibilityMilestoneStructuralStackNullaryFrontTargetsV1
  (nullaryHead emptyField closedContextCall)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierNonAtomTargetsV1 (earlierSeed earlierFitted)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierAtomsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem skip (test arity tag : Nat) (fields : List (OTerm α)) (neq : tag ≠ test)
    (ctx out : OTerm α) (P Q : Program 2)
    (held : D B Γ (programGraph P out ![ctx,rawCons (numeral tag) (packedBody fields)])) :
    D B Γ (programGraph (branch (onRaw (header test arity)) P Q) out
      ![ctx,rawCons (numeral tag) (packedBody fields)]) :=
  zeroBranchIntro (onRaw (header test arity)) P Q out ![ctx,_]
    (liftRawReport (header test arity) ctx _ z (exact_OpenLiteralOtherTag test tag arity fields neq)) held

private theorem keepAtom (s : Settings) (seed : Program 2) (T : Program 1)
    (tag : Nat) (fields : List (OTerm α)) (ctx out : OTerm α) (not4 : tag ≠ 4) (not5 : tag ≠ 5)
    (held : D B Γ (programGraph (bottomFrontWindow T seed) out ![ctx,rawCons (numeral tag) (packedBody fields)])) :
    D B Γ (programGraph (grammarHeadBase s (numberedTypeBase s (earlierSeed seed T))) out
      ![ctx,rawCons (numeral tag) (packedBody fields)]) := by
  let raw := rawCons (numeral tag) (packedBody fields)
  let P := bottomFrontWindow T seed
  let C := conjunction (emptyField 3) (emptyField 4)
  have no4 : D B Γ (unary (header 4 2) z raw) := exact_OpenLiteralOtherTag 4 tag 2 fields not4
  have no5 : D B Γ (unary (header 5 5) z raw) := exact_OpenLiteralOtherTag 5 tag 5 fields not5
  have noNullary : D B Γ (unary nullaryHead z raw) :=
    zeroBranchIntro (header 4 2) (conjunction (header 5 5) C) (emptyField 1) z ![raw]
      no4 (rejectLeft (header 5 5) C ![raw] no5)
  let E := earlierSeed seed T
  let tail := branch contextParsed (constantZero 2) (closedContextCall P)
  have base : D B Γ (programGraph E out ![ctx,raw]) :=
    zeroBranchIntro (onRaw nullaryHead) P tail out ![ctx,raw]
      (liftRawReport nullaryHead ctx raw z noNullary) held
  let N := numberedTypeBase s E
  have n : D B Γ (programGraph N out ![ctx,raw]) :=
    skip 5 5 tag fields not5 ctx out E (numberedTypeGuard s E) base
  let H := headBaseAt true s N
  have h : D B Γ (programGraph H out ![ctx,raw]) :=
    skip 5 5 tag fields not5 ctx out N (headPositive s N) n
  exact skip 4 2 tag fields not4 ctx out H (headPositive s H) h

private theorem takeHeader (tag arity : Nat) (P A : Program 2) (ctx raw out : OTerm α)
    (shape : D B Γ (unary (header tag arity) (suc z) raw))
    (held : D B Γ (programGraph A out ![ctx,raw])) :
    D B Γ (programGraph (branch (onRaw (header tag arity)) P A) out ![ctx,raw]) :=
  successorBranchIntro (onRaw (header tag arity)) P A out z ![ctx,raw]
    (liftRawReport _ ctx raw (suc z) shape) held

private theorem guard (C P : Program 2) (ctx raw out : OTerm α)
    (checked : D B Γ (programGraph C (suc z) ![ctx,raw]))
    (actual : D B Γ (programGraph P out ![ctx,raw])) :
    D B Γ (programGraph (branch (normalize C) (constantZero 2) P) out ![ctx,raw]) :=
  successorBranchIntro (normalize C) (constantZero 2) P out z ![ctx,raw]
    (normalizeAccept C ![ctx,raw] checked) actual

private theorem namedValue (P : Program 2) (ctx raw ty : OTerm α)
    (read : D B Γ (unary (field 0) ty raw))
    (held : D B Γ (programGraph P (suc ty) ![ctx,raw])) :
    D B Γ (programGraph (namedPositiveResult P) (suc ty) ![ctx,raw]) := by
  have stored : D B Γ (programGraph storedTypeResult (suc ty) ![ctx,raw]) := by
    apply compositionValue .succ (fun _ : Fin 1 => onRaw (field 0)) (suc ty) ![ctx,raw] ![ty]
      (successorValue ![ty])
    intro i
    obtain rfl := Fin.eq_zero i
    exact liftRawReport (field 0) ctx raw ty read
  exact successorBranchIntro P (constantZero 2) storedTypeResult (suc ty) ty ![ctx,raw] held stored

private theorem lexicalSlot (ctx raw ty index : OTerm α)
    (fieldType : D B Γ (unary (field 0) ty raw)) (fieldIndex : D B Γ (unary (field 1) index raw))
    (slot : D B Γ (programGraph slotCheck (suc z) ![index,ctx,ty])) :
    D B Γ (programGraph lexicalGuard (suc z) ![ctx,raw]) := by
  apply compositionValue slotCheck ![onRaw (field 1),.projection 0,onRaw (field 0)] (suc z)
    ![ctx,raw] ![index,ctx,ty] slot
  intro i
  exact Fin.cases (liftRawReport (field 1) ctx raw index fieldIndex)
    (Fin.cases (projectionValue 0 ![ctx,raw])
      (Fin.cases (liftRawReport (field 0) ctx raw ty fieldType) (fun k => Fin.elim0 k))) i

private theorem install (s : Settings) (seed : Program 2) (T : Program 1) (tag : Nat)
    (fields : List (OTerm α)) (ctx ty : OTerm α) (not6 : tag ≠ 6)
    (held : D B Γ (programGraph (earlierFitted s (earlierSeed seed T)) (suc ty)
      ![ctx,rawCons (numeral tag) (packedBody fields)])) :
    D B Γ (windowGraph (numberedTypeWindow s (earlierSeed seed T) T) ctx ty
      (rawCons (numeral tag) (packedBody fields))) :=
  exact_OpenCoverInstallNonAuxWindow (earlierFitted s (earlierSeed seed T)) (refitGuard s T)
    B α Γ ctx (pairTerm (numeral tag) (packedBody fields)) ty
    (exact_OpenLiteralOtherTag 6 tag 4 fields not6) held

set_option maxHeartbeats 750000 in
theorem exact_OpenEarlierNamedWindow : OpenEarlierNamedWindow := by
  intro s seed T bound B α Γ ctx ty index held grammar slot
  let t := bound.toNat
  let fields := [ty,index]
  let raw := namedTerm t ty index
  let out := suc ty
  have tag : D B Γ (unary (literal 1 t) (numeral t) raw) := literalGraph t ![raw]
  have shape := packedNode (literal 1 t) (numeral t) fields tag
  have no3 : t ≠ 3 := by cases bound <;> decide
  have no4 : t ≠ 4 := by cases bound <;> decide
  have no5 : t ≠ 5 := by cases bound <;> decide
  have no6 : t ≠ 6 := by cases bound <;> decide
  let P := grammarHeadBase s (numberedTypeBase s (earlierSeed seed T))
  have bottom : D B Γ (programGraph (bottomFrontWindow T seed) out ![ctx,raw]) :=
    skip 3 1 t fields no3 ctx out seed (variableWindowValue T) held
  have base : D B Γ (programGraph P out ![ctx,raw]) :=
    keepAtom s seed T t fields ctx out no4 no5 bottom
  have rawGrammar : D B Γ (programGraph (onRaw (leafTypeTest s)) (suc z) ![ctx,raw]) :=
    liftRawReport (leafTypeTest s) ctx raw (suc z)
      (makeUnary (grammarTypeAt s) (field 0) (suc z) raw ty grammar shape.2.1)
  let N := namedResultBase P
  let L := lexicalBoundBase N
  let G := namedGrammarBase s L
  have accepted : D B Γ (programGraph G out ![ctx,raw]) := by
    cases bound with
    | false =>
      let C := namedResultAt true P
      have inner : D B Γ (programGraph C out ![ctx,raw]) :=
        skip 1 2 0 fields (by decide) ctx out P (namedPositiveResult P) base
      have named : D B Γ (programGraph N out ![ctx,raw]) :=
        takeHeader 0 2 C (namedPositiveResult C) ctx raw out shape.1 (namedValue C ctx raw ty shape.2.1 inner)
      have lexical : D B Γ (programGraph L out ![ctx,raw]) :=
        skip 1 2 0 fields (by decide) ctx out N (branch (normalize lexicalGuard) (constantZero 2) N) named
      let K := namedGrammarAt true s L
      have innerGrammar : D B Γ (programGraph K out ![ctx,raw]) :=
        skip 1 2 0 fields (by decide) ctx out L (grammarGuard s L) lexical
      exact takeHeader 0 2 K (grammarGuard s K) ctx raw out shape.1
        (guard (onRaw (leafTypeTest s)) K ctx raw out rawGrammar innerGrammar)
    | true =>
      let C := namedResultAt true P
      have inner : D B Γ (programGraph C out ![ctx,raw]) :=
        takeHeader 1 2 P (namedPositiveResult P) ctx raw out shape.1 (namedValue P ctx raw ty shape.2.1 base)
      have named : D B Γ (programGraph N out ![ctx,raw]) :=
        skip 0 2 1 fields (by decide) ctx out C (namedPositiveResult C) inner
      have slotRun := lexicalSlot ctx raw ty index shape.2.1 shape.2.2.1 (slot rfl)
      have lexical : D B Γ (programGraph L out ![ctx,raw]) :=
        takeHeader 1 2 N _ ctx raw out shape.1 (guard lexicalGuard N ctx raw out slotRun named)
      let K := namedGrammarAt true s L
      have innerGrammar : D B Γ (programGraph K out ![ctx,raw]) :=
        takeHeader 1 2 L (grammarGuard s L) ctx raw out shape.1
          (guard (onRaw (leafTypeTest s)) L ctx raw out rawGrammar lexical)
      exact skip 0 2 1 fields (by decide) ctx out K (grammarGuard s K) innerGrammar
  exact install s seed T t fields ctx ty no6
    (skip 3 1 t fields no3 ctx out G (grammarGuard s G) accepted)

set_option maxHeartbeats 550000 in
theorem exact_OpenEarlierTypeLeafWindow : OpenEarlierTypeLeafWindow := by
  intro s seed T B α Γ ctx ty parsed parse allowed grammar
  let fields := [ty]
  let raw := typeLeafTerm ty
  let out := suc ty
  let P := grammarHeadBase s (numberedTypeBase s (earlierSeed seed T))
  have tag : D B Γ (unary (literal 1 3) (numeral 3) raw) := literalGraph 3 ![raw]
  have shape := packedNode (literal 1 3) (numeral 3) fields tag
  have bottom := exact_OpenBottomFrontWindow T seed B α Γ ctx ty parsed parse allowed
  have base : D B Γ (programGraph P out ![ctx,raw]) :=
    keepAtom s seed T 3 fields ctx out (by decide) (by decide) bottom
  let C := namedResultAt true P
  let N := namedResultBase P
  let L := lexicalBoundBase N
  have inner : D B Γ (programGraph C out ![ctx,raw]) :=
    skip 1 2 3 fields (by decide) ctx out P (namedPositiveResult P) base
  have named : D B Γ (programGraph N out ![ctx,raw]) :=
    skip 0 2 3 fields (by decide) ctx out C (namedPositiveResult C) inner
  have lexical : D B Γ (programGraph L out ![ctx,raw]) :=
    skip 1 2 3 fields (by decide) ctx out N (branch (normalize lexicalGuard) (constantZero 2) N) named
  let K := namedGrammarAt true s L
  let G := namedGrammarBase s L
  have g1 : D B Γ (programGraph K out ![ctx,raw]) :=
    skip 1 2 3 fields (by decide) ctx out L (grammarGuard s L) lexical
  have g0 : D B Γ (programGraph G out ![ctx,raw]) :=
    skip 0 2 3 fields (by decide) ctx out K (grammarGuard s K) g1
  have allowedRaw : D B Γ (programGraph (onRaw (leafTypeTest s)) (suc z) ![ctx,raw]) :=
    liftRawReport (leafTypeTest s) ctx raw (suc z)
      (makeUnary (grammarTypeAt s) (field 0) (suc z) raw ty grammar shape.2.1)
  exact install s seed T 3 fields ctx ty (by decide)
    (takeHeader 3 1 G (grammarGuard s G) ctx raw out shape.1
      (guard (onRaw (leafTypeTest s)) G ctx raw out allowedRaw g0))

#print axioms exact_OpenEarlierNamedWindow
#print axioms exact_OpenEarlierTypeLeafWindow

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierAtomsProofV1
