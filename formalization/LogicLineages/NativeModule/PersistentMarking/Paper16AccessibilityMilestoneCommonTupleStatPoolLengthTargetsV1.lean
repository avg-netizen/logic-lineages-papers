module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDirectedRoundsDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecSupportProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenTargets

/-! Original physical poolLength invariants required by the actual Stat
partition counts; the unit fold is only an auxiliary original arithmetic fold. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3 (denseArgumentFold)

def unitWeight : Program 1 := literal 1 2
def unitFold : Program 1 := denseArgumentFold unitWeight

def OpenPoolLengthNil : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)), D B Γ (unary poolLength z z)
def OpenPoolLengthCons : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (code head tail count : OTerm α),
    D B Γ (consGraph code head tail) → D B Γ (unary poolLength count tail) →
    D B Γ (unary poolLength (suc count) code)
def OpenPoolLengthUnitFold : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (code count folded : OTerm α),
    D B Γ (unary poolLength count code) → D B Γ (unary unitFold folded code) →
    D B Γ (unary ID1Completion.InternalUnpair.left count folded)
def OpenPoolLengthPermutation : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (left right l r : OTerm α),
    D B Γ (programGraph permutation (suc z) ![left,right]) → D B Γ (unary poolLength l left) →
    D B Γ (unary poolLength r right) → D B Γ (eqn l r)
def OpenPoolLengthAppend : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (left right joined l r out : OTerm α),
    D B Γ (appendGraph joined left right) → D B Γ (unary poolLength l left) →
    D B Γ (unary poolLength r right) → D B Γ (unary poolLength out joined) →
    D B Γ (eqn out (ID1Completion.InternalAdditionLawsProof.add l r))
def OpenPoolLengthCodeBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (code count : OTerm α),
    D B Γ (unary poolLength count code) → D B Γ (ltF count (suc code))
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthTargetsV1
