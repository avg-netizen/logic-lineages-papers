module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLabelImageTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLabelImageProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept normalizeReject)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open LogicLineages.ComputabilityKnowledge GorbowPRProgram GorbowVerifierNormalization
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw termShape)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root route shapes guard)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralAuxFallback (sourceIsAux)
open NumberedWindowInternalLiteralAtomicRawGuardProof (freeTest bottomTest)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicRoot rootBottomComparison)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalLiteralLambdaChildRawRebuildProof (exact_OpenRebuildLambdaChildRaw)
open NumberedWindowInternalSparseRawRunRootProof (rootRunAccept)
open NumberedWindowInternalSparseRawRunRootTapeProof (zeroNotOne)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf headTest)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (tagReject headerReject)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
  (markInput labelOutput markPayload lowerPayload)
open Paper16AccessibilityMilestoneBetaInstanceTransportLabelImageTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem rawTag (h : Nat) (fields : List (OTerm α)) :
    D B Γ (unary cellHead (numeral h) (rawCons (numeral h) (packedBody fields))) := by
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) (numeral h) (packedBody fields)
  exact ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩

private theorem lowLeaf (V : Program 1) (U : Program 2) (leaves : Nat → Program 3)
    (idx h : Nat) (low : idx < 6) (notBind : h ≠ 1) (notLambda : h ≠ 2) (notAux : h ≠ 6)
    (q payload r : OTerm α) (head : D B Γ (unary cellHead (numeral h) q))
    (held : D B Γ (bit (leaves idx) ![q,payload,r])) :
    D B Γ (bit (leafAtAuxiliary (withBetaLeaf V U (headFrontLeaf leaves)) idx) ![q,payload,r]) := by
  let xs : Fin 3 → OTerm α := ![q,payload,r]
  have before : idx ≠ 6 := Nat.ne_of_lt low
  have reject₁ : D B Γ (programGraph (headTest 1) z xs) :=
    onTape _ 0 z xs (tagReject cellHead h 1 notBind q head)
  have reject₂ : D B Γ (programGraph (headTest 2) z xs) :=
    onTape _ 0 z xs (tagReject cellHead h 2 notLambda q head)
  have noAux : D B Γ (programGraph sourceIsAux z xs) :=
    onTape termShape 0 z xs (headerReject h 6 4 notAux q head)
  unfold leafAtAuxiliary withBetaLeaf headFrontLeaf
  rw [if_pos low,if_neg before,if_pos low]
  let zero := constantZero 3
  have openHead := zeroBranchIntro (headTest 2) (leaves idx) zero (suc z) xs reject₂ held
  have chosen := zeroBranchIntro (headTest 1) (branch (headTest 2) (leaves idx) zero)
    zero (suc z) xs reject₁ openHead
  exact zeroBranchIntro sourceIsAux _ zero (suc z) xs noAux chosen

private theorem guardOnTape (tag arity : Nat) (q payload r out : OTerm α)
    (held : D B Γ (unary (header tag arity) out payload)) :
    D B Γ (programGraph (guard tag arity) out ![q,payload,r]) := by
  apply compositionValue (nodeGood (literal 1 tag) arity) ![.projection 1]
    out ![q,payload,r] ![payload] held
  intro i
  obtain rfl := Fin.eq_zero i
  exact projectionValue 1 ![q,payload,r]

private theorem markRoot (L : Nat → Program 3) (q k r : OTerm α)
    (held : D B Γ (bit (L 0) ![q,markPayload k,r])) :
    D B Γ (bit (root L) ![q,markPayload k,r]) := by
  let xs : Fin 3 → OTerm α := ![q,markPayload k,r]
  have payload := (packedNode (body := B) (Γ := Γ) (literal 1 0) z [k]
    (literalGraph 0 ![markPayload k])).1
  have live := guardOnTape 0 1 q (markPayload k) r (suc z) payload
  exact successorBranchIntro (normalize (guard 0 1)) (route L shapes.tail) (L 0)
    (suc z) z xs (normalizeAccept (guard 0 1) xs live) held

private theorem lowerRoot (L : Nat → Program 3) (q r : OTerm α)
    (held : D B Γ (bit (L 1) ![q,lowerPayload,r])) :
    D B Γ (bit (root L) ![q,lowerPayload,r]) := by
  let xs : Fin 3 → OTerm α := ![q,lowerPayload,r]
  have payload := (packedNode (body := B) (Γ := Γ) (literal 1 1) (suc z) []
    (literalGraph 1 ![lowerPayload])).1
  have old := guardOnTape (B := B) (Γ := Γ) 0 1 q lowerPayload r z
    (headerReject 1 0 1 (by decide) lowerPayload (rawTag 1 []))
  have active := guardOnTape 1 0 q lowerPayload r (suc z) payload
  have chosen : D B Γ (bit (route L shapes.tail) xs) :=
    successorBranchIntro (normalize (guard 1 0)) (route L shapes.tail.tail) (L 1)
      (suc z) z xs (normalizeAccept (guard 1 0) xs active) held
  exact zeroBranchIntro (normalize (guard 0 1)) (route L shapes.tail) (L 0)
    (suc z) xs (normalizeReject (guard 0 1) xs (zeroNotOne (guard 0 1) xs old)) chosen

private theorem ordinaryRoot (P : Program 3) (headTag : Nat) (notFree : headTag ≠ 0)
    (notBottom : headTag ≠ 3) (q payload r : OTerm α)
    (head : D B Γ (unary cellHead (numeral headTag) q))
    (selected : D B Γ (bit P ![q,payload,r])) :
    D B Γ (bit (atomicRoot P) ![q,payload,r]) := by
  let xs : Fin 3 → OTerm α := ![q,payload,r]
  let branchBottom := branch (onRaw bottomTest 0) P (constantZero 3)
  have bottom : D B Γ (programGraph (onRaw bottomTest 0) z xs) :=
    onTape bottomTest 0 z xs (headerReject headTag 3 1 notBottom q head)
  have free : D B Γ (programGraph (onRaw freeTest 0) z xs) :=
    onTape freeTest 0 z xs (headerReject headTag 0 2 notFree q head)
  have ordinary : D B Γ (bit branchBottom xs) :=
    zeroBranchIntro (onRaw bottomTest 0) P (constantZero 3) (suc z) xs bottom selected
  exact zeroBranchIntro (onRaw freeTest 0) branchBottom (conjunction P rootBottomComparison)
    (suc z) xs free ordinary

set_option maxHeartbeats 550000 in
theorem exact_OpenSelectedLabelImages : OpenSelectedLabelImages := by
  intro s base U T V TV baseM leaves other B α Γ ctx f ty k bs es typed leaf raw qₘ rₘ qₗ rₗ
  let L := leafAtAuxiliary leaf
  let P := root L
  let O := fullLambdaFallback other
  constructor
  · intro source target accepted
    have tag := rawTag (B := B) (Γ := Γ) 4 [f,bs]
    have active := lowLeaf (unitAuxSyntax V TV) U leaves 0 4 (by decide) (by decide) (by decide)
      (by decide) qₘ (markPayload k) rₘ tag accepted
    have run := ordinaryRoot P 4 (by decide) (by decide) qₘ (markPayload k) rₘ tag
      (markRoot L qₘ k rₘ active)
    exact exact_OpenRebuildLambdaChildRaw s base T V TV baseM leaf other ctx ty qₘ _ rₘ
      source target (rootRunAccept (atomicRoot P) O qₘ (markPayload k) rₘ run)
  · intro source target accepted
    have tag := rawTag (B := B) (Γ := Γ) 5 [f,ty,suc k,bs,es]
    have active := lowLeaf (unitAuxSyntax V TV) U leaves 1 5 (by decide) (by decide) (by decide)
      (by decide) qₗ lowerPayload rₗ tag accepted
    have run := ordinaryRoot P 5 (by decide) (by decide) qₗ lowerPayload rₗ tag
      (lowerRoot L qₗ rₗ active)
    exact exact_OpenRebuildLambdaChildRaw s base T V TV baseM leaf other ctx ty qₗ _ rₗ
      source target (rootRunAccept (atomicRoot P) O qₗ lowerPayload rₗ run)

#print axioms exact_OpenSelectedLabelImages

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLabelImageProofV1
