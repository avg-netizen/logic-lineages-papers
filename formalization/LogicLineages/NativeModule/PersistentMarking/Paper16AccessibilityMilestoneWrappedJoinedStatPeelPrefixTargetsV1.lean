module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelCasesTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsDefinitions

/-! The actual original peel determines a common physical binder list
which reconstructs both original terms from the actual terminal pair. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelPrefixTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodec (headCode tailCode)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open SourceComputabilityFormulaSupportProof (existsOne)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelTargetsV1 (statPeelIterate)

def peelPrefixData {α : Type} (q r a b binders : OTerm α) : Formula α :=
  statLambdaWrapGraph q binders a ⊓ statLambdaWrapGraph r binders b

def peelPrefixBody {α : Type} (q r a b : OTerm α) : Formula (α ⊕ Fin 1) :=
  peelPrefixData (q.relabel Sum.inl) (r.relabel Sum.inl) (a.relabel Sum.inl) (b.relabel Sum.inl) (.var (.inr 0))

def hasPeelPrefix {α : Type} (q r a b : OTerm α) : Formula α :=
  existsOne (peelPrefixBody q r a b)

def peelPrefixClause {α : Type} (fuel q r start stop a b : OTerm α) : Formula α :=
  (consGraph start q r).imp ((programGraph statPeelIterate stop ![fuel,start]).imp
    ((unary headCode a stop).imp ((unary tailCode b stop).imp (hasPeelPrefix q r a b))))

def peelPrefixMatrix {α : Type} (fuel : OTerm α) : Formula (α ⊕ Fin 6) :=
  peelPrefixClause (fuel.relabel Sum.inl) (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2))
    (.var (.inr 3)) (.var (.inr 4)) (.var (.inr 5))

def peelPrefixRow {α : Type} (fuel : OTerm α) : Formula α :=
  allBlock (peelPrefixMatrix fuel)

def OpenStatPeelCommonPrefix : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (fuel q r start stop a b : OTerm α),
    D B Γ (consGraph start q r) →
    D B Γ (programGraph statPeelIterate stop ![fuel,start]) →
    D B Γ (unary headCode a stop) → D B Γ (unary tailCode b stop) →
    D B Γ (hasPeelPrefix q r a b)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelPrefixTargetsV1
