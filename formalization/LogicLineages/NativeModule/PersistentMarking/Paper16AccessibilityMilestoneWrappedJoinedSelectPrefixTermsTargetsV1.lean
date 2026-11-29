module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectLookupTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowOwnerAlgorithm

/-! The raw output of a fixed physical Select prefix. Each step uses the
original copied owner in its own domain and the actual remaining codomain. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowFieldAlgorithm (packNode)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowOwnerAlgorithm (plan applyCopies)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Spine (ArrowPrefix)

def rawSelectOwnerSeed (σ : Ty) : Program 3 :=
  let k := Program.composition predecessor ![frameSlot 2 0]
  consOf (literal 3 5) (consOf (frameSlot 0 0)
    (consOf (literal 3 (encodeTy σ)) (consOf k
      (consOf (frameSlot 3 0) (consOf (frameSlot 4 0) (constantZero 3))))))

def rawSelectApplyStep (σ τ : Ty) (fn : Program 3) : Program 3 :=
  consOf (literal 3 6) (consOf (literal 3 (encodeTy σ))
    (consOf (literal 3 (encodeTy τ)) (consOf fn (consOf (rawSelectOwnerSeed σ) (constantZero 3)))))

def rawSelectApplyPrefix (τ : Ty) (fn : Program 3) : List Ty → Program 3
  | [] => fn
  | σ :: rest => rawSelectApplyPrefix τ (rawSelectApplyStep σ (ArrowPrefix rest τ) fn) rest

def rawSelectOwnerTerm {α : Type} (f k bs es : OTerm α) (σ : Ty) : OTerm α :=
  labelOutput f (numeral (encodeTy σ)) k bs es

def rawSelectApplyTerm {α : Type} (σ τ : Ty) (fn arg : OTerm α) : OTerm α :=
  rawCons (numeral 6) (packedBody [numeral (encodeTy σ),numeral (encodeTy τ),fn,arg])

def rawSelectPrefixTerm {α : Type} (f k bs es : OTerm α) (τ : Ty) (fn : OTerm α) : List Ty → OTerm α
  | [] => fn
  | σ :: rest => rawSelectPrefixTerm f k bs es τ
      (rawSelectApplyTerm σ (ArrowPrefix rest τ) fn (rawSelectOwnerTerm f k bs es σ)) rest

def SelectPlanPrefixInversion : Prop :=
  ∀ (domains : List Nat) (result : Nat) (σ : Ty),
    (plan result domains).1 = encodeTy σ →
    ∃ (ds : List Ty) (τ : Ty), domains = ds.map encodeTy ∧ result = encodeTy τ ∧ σ = ArrowPrefix ds τ

def RawSelectPrefixValues : Prop :=
  ∀ (domains : List Ty) (τ : Ty) (fn : Program 3) (f ann k bs es picked payload r : Nat),
    let tape := packNode 5 [f,ann,k+1,bs,es] ::ᵥ payload ::ᵥ r ::ᵥ nil
    evaluate fn tape = picked →
    evaluate (rawSelectApplyPrefix τ fn domains) tape =
      applyCopies f k bs es picked (plan (encodeTy τ) (domains.map encodeTy)).2

def RawSelectPrefixGraphs : Prop :=
  ∀ (domains : List Ty) (τ : Ty) (fn : Program 3) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (q payload r f ann k bs es picked : OTerm α),
    let tape := ![q,payload,r]
    D B Γ (eqn q (labelOutput f ann (suc k) bs es)) →
    D B Γ (programGraph fn picked tape) →
    D B Γ (programGraph (rawSelectApplyPrefix τ fn domains)
      (rawSelectPrefixTerm f k bs es τ picked domains) tape)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1
