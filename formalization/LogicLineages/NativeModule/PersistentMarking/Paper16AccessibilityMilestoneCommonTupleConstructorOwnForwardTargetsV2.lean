module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSourceFrontTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextDispatchTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaOwnForwardTargetsV1

/-! Positive constructor-context replay at the original machine. Physical
field and focused-child reports remain explicit; equality/E cannot replace them. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorOwnForwardTargetsV2
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparseRawFunctionFrameTargets (frameValueTerm)
open NumberedWindowInternalSparseRawTick (chosenTick)
open NumberedWindowInternalSparseRawTickTargets (stateTerm)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalSparseRawRun (ownRun)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1 (frameFields pairedChildren)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextCompleteTargetsV1 (completeContextFrames)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextDispatchTargetsV1 (ConstructorFrameKind)

def contextWitness {α : Type} (tag : Nat) (position child : OTerm α) : OTerm α :=
  rawCons (numeral tag) (packedBody [position,child])

def constructorFallback : Program 3 := fullLambdaFallback (headOther completeContextFrames)

def OpenConstructorFallbackFrame : Prop :=
  ∀ (tag head arity slot : Nat) (kept : List Nat), ConstructorFrameKind tag head arity slot kept →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (q r position a child b : OTerm α),
    let w := contextWitness tag position child
    D B Γ (unary cellHead (numeral head) q) →
    D B Γ (bit (frameFields head arity kept) ![q,w,r]) →
    D B Γ (programGraph (pairedChildren slot) (rawCons a b) ![q,w,r]) →
    D B Γ (programGraph constructorFallback (frameValueTerm a child b) ![q,w,r])

def OpenConstructorContextTick : Prop :=
  ∀ (tag head arity slot : Nat) (kept : List Nat), ConstructorFrameKind tag head arity slot kept →
    ∀ (P : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (flag q r position a child b : OTerm α),
    let w := contextWitness tag position child
    D B Γ (unary cellHead (numeral head) q) →
    D B Γ (bit (frameFields head arity kept) ![q,w,r]) →
    D B Γ (programGraph (pairedChildren slot) (rawCons a b) ![q,w,r]) →
    D B Γ (programGraph (chosenTick P constructorFallback)
      (stateTerm z (frameValueTerm a child b))
      ![stateTerm flag (frameValueTerm q w r)])

def OpenConstructorOwnForward : Prop :=
  ∀ (tag head arity slot : Nat) (kept : List Nat), ConstructorFrameKind tag head arity slot kept →
    ∀ (P : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (q r position a child b k : OTerm α),
    let w := contextWitness tag position child
    D B Γ (unary cellHead (numeral head) q) →
    D B Γ (bit (frameFields head arity kept) ![q,w,r]) →
    D B Γ (programGraph (pairedChildren slot) (rawCons a b) ![q,w,r]) →
    D B Γ (programGraph (ownRun P constructorFallback) (suc k) ![a,child,b]) →
    D B Γ (programGraph (ownRun P constructorFallback) (suc k) ![q,w,r])
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorOwnForwardTargetsV2
