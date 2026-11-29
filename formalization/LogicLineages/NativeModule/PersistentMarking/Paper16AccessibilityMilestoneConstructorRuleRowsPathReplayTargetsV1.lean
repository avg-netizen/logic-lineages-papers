module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsDirectReplayTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePositiveHeadDecompositionTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldInductionTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralHopCarrierDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsPathReplayTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalSparseAddressPositive (addressPositive)
open NumberedWindowInternalSparsePositiveHeadDecompositionTargets (finishAt)
open SourceComputabilityFormulaSupportProof (allOne)
open Paper16AccessibilityMilestoneConstructorRuleRowsDirectReplayTargetsV1 (OpenPositiveImplication)

def OpenRawImplication (old new : Program 5) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (xs : Fin 5 → OTerm α),
    D B Γ (programGraph old (suc z) xs) → D B Γ (programGraph new (suc z) xs)

def finishRow {α : Type} (old new : Program 5) (L : Program 3)
    (ctx ty start certificate target : OTerm α) : Formula α :=
  (finishAt old L ctx ty start certificate target).imp (finishAt new L ctx ty start certificate target)

def eachStartBody {α : Type} (old new : Program 5) (L : Program 3)
    (ctx ty certificate target : OTerm α) : Formula (α ⊕ Fin 1) :=
  finishRow old new L (ctx.relabel Sum.inl) (ty.relabel Sum.inl) (.var (.inr 0))
    (certificate.relabel Sum.inl) (target.relabel Sum.inl)

def eachStart {α : Type} (old new : Program 5) (L : Program 3)
    (ctx ty certificate target : OTerm α) : Formula α :=
  allOne (eachStartBody old new L ctx ty certificate target)

def finishMotive {α : Type} (old new : Program 5) (L : Program 3)
    (ctx ty target : OTerm α) : Formula (α ⊕ Fin 1) :=
  eachStart old new L (ctx.relabel Sum.inl) (ty.relabel Sum.inl) (.var (.inr 0)) (target.relabel Sum.inl)

/-- Transport exactly the same addressed certificate with the original
least and target-scalar guard on each hop. -/
def OpenPathReplay : Prop :=
  ∀ (old new : Program 5) (i cv tv : Program 1) (L : Program 3),
    OpenRawImplication old new →
    OpenPositiveImplication (addressPositive cv tv (rawWithTarget i cv tv old L) L)
      (addressPositive cv tv (rawWithTarget i cv tv new L) L)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsPathReplayTargetsV1
