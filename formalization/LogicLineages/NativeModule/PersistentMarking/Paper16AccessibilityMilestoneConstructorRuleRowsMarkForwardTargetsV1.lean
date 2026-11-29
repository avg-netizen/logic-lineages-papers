module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoStepTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeEmitterDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalEqualityTest (predecessor equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open List.Vector
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowAnnotationAlgorithm (declaration)
open NumberedWindowInternalAuxExchangeMemoStepTargets (TermSyntaxCalibrated)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalLiteralRootDispatchNumericProof (LeafFit guard)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (markSource numberedSource)

def literalHeadResult (D : Program 1) : Prop :=
  ∀ f, evaluate D (f ::ᵥ nil) = (declaration f).1

def emitNumbered (head ty label bs es : Program 3) : Program 3 :=
  consOf (literal 3 5)
    (consOf head (consOf ty (consOf label (consOf bs (consOf es (constantZero 3))))))

def markResult (D : Program 1) : Program 3 :=
  emitNumbered (frameSlot 0 0) (.composition D ![frameSlot 0 0])
    (frameSlot 0 1) (frameSlot 1 0) (constantZero 3)

def lowerResult : Program 3 :=
  emitNumbered (frameSlot 0 0) (frameSlot 1 0) (.composition predecessor ![frameSlot 2 0])
    (frameSlot 3 0) (frameSlot 4 0)

def rootExpected (result : Program 3) : Program 3 :=
  .composition equalityTest ![result,.projection 2]

def positiveLabel : Program 3 :=
  .composition ltTest ![constantZero 3,frameSlot 2 0]

def replaceMarkLeaf (V D : Program 1) : Program 3 :=
  conjunction (onRaw V 0) (conjunction (onRaw V 2)
    (conjunction (guard 0 1) (conjunction markSource (rootExpected (markResult D)))))

def replaceLowerLeaf (V : Program 1) : Program 3 :=
  conjunction (onRaw V 0) (conjunction (onRaw V 2)
    (conjunction (guard 1 0) (conjunction numberedSource (conjunction positiveLabel (rootExpected lowerResult)))))

def forwardLabelLeaf (V D : Program 1) (leaves : Nat → Program 3) (tag : Nat) : Program 3 :=
  if tag = 0 then replaceMarkLeaf V D
  else if tag = 1 then replaceLowerLeaf V else leaves tag

def markInput {α : Type} (f bs : OTerm α) : OTerm α :=
  rawCons (numeral 4) (packedBody [f,bs])

def labelOutput {α : Type} (f ty label bs es : OTerm α) : OTerm α :=
  rawCons (numeral 5) (packedBody [f,ty,label,bs,es])

def markPayload {α : Type} (label : OTerm α) : OTerm α :=
  rawCons z (packedBody [label])

def lowerPayload {α : Type} : OTerm α :=
  rawCons (suc z) z

def OriginalMarkLowerForward : Prop :=
  ∀ (V D : Program 1) (leaves : Nat → Program 3) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (f ty k bs es : OTerm α),
    let rₘ := labelOutput f ty k bs z
    let rₗ := labelOutput f ty k bs es
    let qₘ := markInput f bs
    let qₗ := labelOutput f ty (suc k) bs es
    (Nonempty (Derivation B Γ (unary V (suc z) qₘ)) →
      Nonempty (Derivation B Γ (unary V (suc z) rₘ)) →
      Nonempty (Derivation B Γ (unary D ty f)) →
      Nonempty (Derivation B Γ (programGraph (forwardLabelLeaf V D leaves 0)
        (suc z) ![qₘ,markPayload k,rₘ]))) ∧
    (Nonempty (Derivation B Γ (unary V (suc z) qₗ)) →
      Nonempty (Derivation B Γ (unary V (suc z) rₗ)) →
      Nonempty (Derivation B Γ (programGraph (forwardLabelLeaf V D leaves 1)
        (suc z) ![qₗ,lowerPayload,rₗ])))

def OriginalMarkLowerLeafFit : Prop :=
  ∀ (rules : NumberedWindowRootDispatchAlgorithm.Rules) (V D : Program 1) (leaves : Nat → Program 3),
    rules.mark = NumberedWindowMarkRootAlgorithm.mark →
    rules.lower = NumberedWindowMarkRootAlgorithm.lower →
    TermSyntaxCalibrated V → literalHeadResult D →
    LeafFit rules leaves → LeafFit rules (forwardLabelLeaf V D leaves)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
