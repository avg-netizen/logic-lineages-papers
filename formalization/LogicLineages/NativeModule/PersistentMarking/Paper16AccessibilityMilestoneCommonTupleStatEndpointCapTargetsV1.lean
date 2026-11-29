module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatOwnerCapOpenTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSelectedCoverBoundsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSharedPoolTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoLeastLawsProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeParsedEmitterObjectTargets

/-! Actual owner cap at the very same selected endpoints. Positive filtered
least reports suffice; no extra primitive least or source-cover premise. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatEndpointCapTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralEdgeOnCoverProof (KeepsCover)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open SourceComputabilityFormulaSupportProof (numeral)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatCapTargetsV1 (statOwnerCap)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectFuelTargetsV1 (statDirectFuel)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statPairFuel statTypeCap)

def EndpointCap (C : Program 3) (s : Settings) (L : Program 3) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty q r a b : OTerm α) (goal : Formula α),
    D B Γ (programGraph L (suc a) ![ctx,ty,q]) → D B Γ (programGraph L (suc b) ![ctx,ty,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (cap : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (ltF (q.relabel j) cap) → D B Δ (ltF (r.relabel j) cap) →
      D B Δ (programGraph (statOwnerCap C s) cap
        ![addressTerm (ctx.relabel j) (ty.relabel j) (b.relabel j),
          addressTerm (ctx.relabel j) (ty.relabel j) (a.relabel j)]) → D B Δ (goal.relabel j)) →
    D B Γ goal

def OpenFilteredStatEndpointCap : Prop :=
  ∀ (C : Program 3) (Base : Program 4) (s : Settings), KeepsCover C s (recursiveTypedMemo Base) →
    EndpointCap C s (memoFilteredLeast C Base s)
def OpenActualStatEndpointCap : Prop :=
  ∀ (s : Settings) (X base : Program 2) (T V TV baseM : Program 1),
    let C := measuredStrictCover V TV baseM
    let Base := joinedBiAuxBase s X base T V TV baseM
    EndpointCap C s (memoFilteredLeast C Base s)
def OpenStatPairFuelReport : Prop :=
  ∀ (C : Program 3) (s : Settings) (K : List Ty) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx ty a b cap fuel : OTerm α),
    D B Γ (programGraph (statOwnerCap C s) cap ![addressTerm ctx ty b,addressTerm ctx ty a]) →
    D B Γ (programGraph statDirectFuel fuel ![cap,ctx,numeral (statTypeCap K)]) →
    D B Γ (programGraph (statPairFuel C s K) fuel ![addressTerm ctx ty b,addressTerm ctx ty a])
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatEndpointCapTargetsV1
