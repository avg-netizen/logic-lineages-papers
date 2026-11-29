module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyRankMaskTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseTypedRawTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeEmitterDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestDefinitions

/-! The exact Copy root for source heads in the installed finite window,
with the original leaf retained on the other raw input tapes. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalEqualityTest (equalityTest predecessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open NumberedWindowAnnotationAlgorithm (declaration)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowCopyAlgorithm (compareRanks)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalLiteralRootDispatchNumericProof (LeafFit)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot)
open NumberedWindowInternalSparseTypedRawTargets (ActualRawSyntax)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
  (emitNumbered markInput labelOutput rootExpected positiveLabel)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (numberedSource)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneWrappedJoinedCopyRankMaskTargetsV1 (copyRankSourceMember)
open SourceComputabilityFormulaSupportProof (numeral)

def copyReplayPairs (S : Spine.Signature) (K : List Ty) : List (Nat × Nat) :=
  let heads := (fixed S K).window.2
  (heads.flatMap (fun f => heads.map (fun g => (f,g)))).filter
    (fun p => compareRanks true S.entries p.1 p.2)

def copyOwnerAt (domain : Nat) : Program 3 :=
  emitNumbered (frameSlot 0 0) (literal 3 domain) (.composition predecessor ![frameSlot 2 0])
    (frameSlot 3 0) (frameSlot 4 0)

def copyOwnerList : List Nat → Program 3
  | [] => constantZero 3
  | domain :: rest => consOf (copyOwnerAt domain) (copyOwnerList rest)

def copyOwnerListTerm {α : Type} (f k bs es : OTerm α) : List Nat → OTerm α
  | [] => z
  | domain :: rest =>
      rawCons (labelOutput f (numeral domain) k bs es) (copyOwnerListTerm f k bs es rest)

def copyExpected (head : Nat) : Program 3 :=
  consOf (literal 3 4) (consOf (literal 3 head)
    (consOf (copyOwnerList (declaration head).2) (constantZero 3)))

def copyReplayRow (f g : Nat) : Program 3 :=
  conjunction (.composition equalityTest ![frameSlot 0 0,literal 3 f])
    (conjunction (.composition equalityTest ![frameSlot 1 0,literal 3 (declaration g).1])
      (rootExpected (copyExpected g)))

def copyReplayRows : List (Nat × Nat) → Program 3
  | [] => constantZero 3
  | (f,g) :: rest => branch (normalize (copyReplayRow f g)) (copyReplayRows rest) (literal 3 1)

def transparentCopyCheck (S : Spine.Signature) (K : List Ty) (V : Program 1) : Program 3 :=
  conjunction (onRaw V 0) (conjunction (onRaw V 2)
    (conjunction numberedSource (conjunction positiveLabel (copyReplayRows (copyReplayPairs S K)))))

def transparentCopyLeaf (S : Spine.Signature) (K : List Ty) (V : Program 1)
    (old : Nat → Program 3) (tag : Nat) : Program 3 :=
  if tag = 3 then branch (copyRankSourceMember S K) (old tag) (transparentCopyCheck S K V)
  else old tag

def copyPayload {α : Type} : OTerm α := rawCons (numeral 3) z

def TransparentCopyLeafFit : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (V : Program 1) (old : Nat → Program 3),
    let rules := NumberedWindowRootDispatchAlgorithm.fixed S.entries (fixed S K).window.2
    ActualRawSyntax V →
    LeafFit rules old →
    LeafFit rules (transparentCopyLeaf S K V old)

def OpenCopyOwnerList : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (f t k bs es payload target : OTerm α) (domains : List Nat),
    let source := labelOutput f t (suc k) bs es
    D B Γ (programGraph (copyOwnerList domains) (copyOwnerListTerm f k bs es domains)
      ![source,payload,target])

def OpenTransparentCopyLeaf : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (V : Program 1) (old : Nat → Program 3)
    (f g : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (k bs es : OTerm α),
    let source := labelOutput (numeral f) (numeral (declaration g).1) (suc k) bs es
    let target := markInput (numeral g) (copyOwnerListTerm (numeral f) k bs es (declaration g).2)
    (f,g) ∈ copyReplayPairs S K →
    D B Γ (unary (literalMember (fixed S K).window.2) (suc z) (numeral f)) →
    D B Γ (unary V (suc z) source) →
    D B Γ (unary V (suc z) target) →
    D B Γ (bit (transparentCopyLeaf S K V old 3) ![source,copyPayload,target])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyTargetsV1
