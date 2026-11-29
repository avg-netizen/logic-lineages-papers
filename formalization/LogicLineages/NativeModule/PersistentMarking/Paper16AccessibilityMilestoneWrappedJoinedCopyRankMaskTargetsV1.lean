module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyOwnerGuardTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadSourceTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalRawReportsTargetsV1

/-! The Copy rank comparison uses the common finite head rank program.
The mask admits out-of-window raw sources to preserve the original leaf
calibration on every raw tape. The typed object consumer opens the other
branch with the actual lexical head-membership report. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyRankMaskTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowCopyAlgorithm (copy)
open NumberedWindowInternalAtomicApplicationShape (addressEmitter)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFreshWindow)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headRank)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markInput)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)

def copyRankAddress (side : Fin 3) : Program 3 :=
  .composition addressEmitter ![constantZero 3,constantZero 3,.projection side]

def copyEndpointRank (S : Spine.Signature) (K : List Ty) (side : Fin 3) : Program 3 :=
  .composition (headRank S K) ![copyRankAddress side]

def copyRankSourceMember (S : Spine.Signature) (K : List Ty) : Program 3 :=
  .composition (literalMember (fixed S K).window.2) ![frameSlot 0 0]

def copyRankStrict (S : Spine.Signature) (K : List Ty) : Program 3 :=
  .composition ltTest ![copyEndpointRank S K 2,copyEndpointRank S K 0]

def physicalCopyRankMask (S : Spine.Signature) (K : List Ty) : Program 3 :=
  branch (copyRankSourceMember S K) (literal 3 1) (copyRankStrict S K)

def OpenCommonCopyHeadMember : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (F Decl DA R TV HV fallback : Program 1),
    let s := fixed S K
    let Pl := typedTermPrograms s F Decl DA R TV HV
    let V := zeroShiftSyntax Pl.syntaxGuard TV
    let baseM := namedMeasureBase (actualTermMeasure fallback)
    let Q := lexicalFreshWindow s F Decl DA R TV HV baseM
    HeaderedSyntaxLeaf V →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty q f ann k bs es : OTerm α),
      D B Γ (windowAt Q ctx ty q) →
      D B Γ (eqn q (labelOutput f ann k bs es)) →
      D B Γ (unary (literalMember s.window.2) (suc z) f)

def OpenPhysicalCopyRank : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q payload r f ann k bs es g args : OTerm α) (goal : Formula α),
    D B Γ (eqn q (labelOutput f ann k bs es)) →
    D B Γ (eqn r (markInput g args)) →
    D B Γ (unary (literalMember (fixed S K).window.2) (suc z) f) →
    D B Γ (programGraph (physicalCopyRankMask S K) (suc z) ![q,payload,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (sourceRank targetRank : OTerm β),
      (∀ h ∈ Γ, h.relabel j ∈ Δ) →
      D B Δ (unary (headRank S K) sourceRank (addressTerm (ctx.relabel j) (ty.relabel j) (q.relabel j))) →
      D B Δ (unary (headRank S K) targetRank (addressTerm (ctx.relabel j) (ty.relabel j) (r.relabel j))) →
      D B Δ (Accepted ltTest targetRank sourceRank) →
      D B Δ (goal.relabel j)) → D B Γ goal

def CopyPhysicalRankMaskNumeric : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (q cert r : Nat),
    copy S.entries (fixed S K).window.2 q r = true →
    evaluate (physicalCopyRankMask S K) (q ::ᵥ cert ::ᵥ r ::ᵥ nil) = 1

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyRankMaskTargetsV1
