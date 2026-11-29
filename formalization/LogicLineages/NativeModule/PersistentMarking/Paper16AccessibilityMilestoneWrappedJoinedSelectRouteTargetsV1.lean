module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectLookupTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3
public import LogicLineages.NativeModule.PersistentMarking.DecisionSourceUniverse

/-! Assemble the unchanged compiled Select branch from the same original
five-tape reports and the original chosen source, lower and result addresses. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectRouteTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalProbeTargets (typedAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (endpointAddress)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectChainTargetsV1 (selectRun selectResult)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Spine (ArrowPrefix)

def SelectRouteTypesListed : Prop :=
  ∀ (K domains : List Ty) (τ : Ty), (domains,τ) ∈ selectRoutes K →
    ArrowPrefix domains τ ∈ K ∧
      (DecisionSourceUniverse.Closed K → ∀ σ ∈ domains, σ ∈ K)

def SelectRouteWitnessFromPhysicalFields : Prop :=
  ∀ (domains : List Ty) (τ : Ty) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q w r payload flag index actualDomains : OTerm α),
    D B Γ (eqn w (rootWitnessTerm payload)) →
    D B Γ (eqn payload (rawCons (numeral 2) (packedBody [flag,index,actualDomains]))) →
    D B Γ (eqn ty (numeral (encodeTy τ))) →
    D B Γ (eqn actualDomains (numeral (pack (domains.map encodeTy)))) →
    G B Γ (selectRouteWitness domains τ) (suc z) ![ctx,ty,q,w,r]

def SelectRouteFromPhysicalReports : Prop :=
  ∀ (i : Program 1) (L Gc : Program 3) (types : List Nat) (Qc : ConstructorPrograms) (H : Program 2)
    (domains : List Ty) (τ : Ty) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (xs : Fin 5 → OTerm α) (source child result target : OTerm α),
    let fn := selectAddress Gc (ArrowPrefix domains τ) selectedSeed
    let args := selectArguments Gc domains
    G B Γ (selectRouteWitness domains τ) (suc z) xs →
    G B Γ fn child xs →
    D B Γ (typedAt H (formulaType (ArrowPrefix domains τ)) child) →
    G B Γ (endpointAddress L 2) source xs →
    G B Γ (constructorArgument i Gc types) (suc z) ![source,child] →
    G B Γ (selectCopyChecks i Gc types Qc H (endpointAddress L 2) args) (suc z) xs →
    G B Γ (selectRun i L fn args) (suc z) xs →
    G B Γ (selectResult L fn args) result xs →
    G B Γ (endpointAddress L 4) target xs →
    D B Γ (eqn result target) →
    G B Γ (selectRoute i L Gc types Qc H domains τ) (suc z) xs

def SelectBranchesFromPhysicalRoute : Prop :=
  ∀ (i : Program 1) (L Gc : Program 3) (types : List Nat) (Qc : ConstructorPrograms) (H : Program 2)
    (routes : List (List Ty × Ty)) (domains : List Ty) (τ : Ty)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (xs : Fin 5 → OTerm α),
    (domains,τ) ∈ routes →
    G B Γ (selectRoute i L Gc types Qc H domains τ) (suc z) xs →
    G B Γ (selectBranches i L Gc types Qc H routes) (suc z) xs

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectRouteTargetsV1
