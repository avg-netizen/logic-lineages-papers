module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectChainTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.FinitePrefixProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeEmitterDefinitions
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeParsedTypedDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open List.Vector
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open ID1Completion.InternalEqualityTest (equalityTest predecessor)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalRawListRecursion (lookup)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalProbeTargets (typeCode)
open NumberedWindowInternalSparsePathEnvelope (field applyUnary)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (typedChildAddress constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (either)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (canonicalLower endpointAddress)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectChainTargetsV1
open Spine (ArrowPrefix)
open FiniteDomainFoundation (fullPrefixes)

/-- The tape is context, result type, raw source, actual witness and raw target. -/
def selectRawField (slot : Nat) : Program 5 :=
  .composition (field slot) ![.projection 2]

def selectPayloadField (slot : Nat) : Program 5 :=
  .composition (applyUnary (field slot) (field 0)) ![.projection 3]

def selectedSeed : Program 5 :=
  let index := selectPayloadField 1
  let lookupField (slot : Nat) : Program 5 :=
    .composition lookup ![index,.composition parsedPayload ![selectRawField slot] ]
  branch (selectPayloadField 0) (lookupField 3) (lookupField 4)

def lowerSeed (σ : Ty) : Program 5 :=
  let label := Program.composition predecessor ![selectRawField 2]
  consOf (literal 5 5) (consOf (selectRawField 0)
    (consOf (literal 5 (encodeTy σ)) (consOf label
      (consOf (selectRawField 3) (consOf (selectRawField 4) (constantZero 5))))))

def selectAddress (G : Program 3) (σ : Ty) (seed : Program 5) : Program 5 :=
  .composition (typedChildAddress G (encodeTy σ)) ![.projection 0,seed]

def selectArguments (G : Program 3) (domains : List Ty) : List (Ty × Program 5) :=
  domains.map fun σ => (σ,selectAddress G σ (lowerSeed σ))

def selectTyped (H : Program 2) (σ : Ty) (p : Program 5) : Program 5 :=
  .composition H ![literal 5 (typeCode (formulaType σ)),p]

def selectCopyChecks (i : Program 1) (G : Program 3) (types : List Nat) (Q : ConstructorPrograms)
    (H : Program 2) (source : Program 5) : List (Ty × Program 5) → Program 5
  | [] => constantOne 5
  | (σ,arg) :: rest =>
    conjunction (selectTyped H σ arg)
      (conjunction (.composition (canonicalLower i G types Q) ![arg,source])
        (selectCopyChecks i G types Q H source rest))

def selectRouteWitness (domains : List Ty) (τ : Ty) : Program 5 :=
  conjunction (.composition equalityTest ![.projection 1,literal 5 (encodeTy τ)])
    (.composition equalityTest ![selectPayloadField 2,literal 5 (pack (domains.map encodeTy))])

/-- For a literal arrow prefix, check the original selected argument,
every retyped lower self-copy, every actual application graph, and the
equality with the original canonical reduct. -/
def selectRoute (i : Program 1) (L G : Program 3) (types : List Nat) (Q : ConstructorPrograms)
    (H : Program 2) (domains : List Ty) (τ : Ty) : Program 5 :=
  let source := endpointAddress L 2
  let target := endpointAddress L 4
  let fTy := ArrowPrefix domains τ
  let fn := selectAddress G fTy selectedSeed
  let args := selectArguments G domains
  conjunction (selectRouteWitness domains τ)
    (conjunction (selectTyped H fTy fn)
      (conjunction (.composition (constructorArgument i G types) ![source,fn])
        (conjunction (selectCopyChecks i G types Q H source args)
          (conjunction (selectRun i L fn args)
            (.composition equalityTest ![selectResult L fn args,target])))))

def selectRoutes (K : List Ty) : List (List Ty × Ty) :=
  K.flatMap fun σ => ([],σ) :: fullPrefixes σ

def selectBranches (i : Program 1) (L G : Program 3) (types : List Nat) (Q : ConstructorPrograms)
    (H : Program 2) : List (List Ty × Ty) → Program 5
  | [] => constantZero 5
  | (domains,τ) :: rest =>
    branch (normalize (selectRoute i L G types Q H domains τ))
      (selectBranches i L G types Q H rest) (constantOne 5)

def compiledSelect (i : Program 1) (L G : Program 3) (K : List Ty) (Q : ConstructorPrograms)
    (H : Program 2) : Program 5 :=
  selectBranches i L G (K.map encodeTy) Q H (selectRoutes K)

def SelectRouteCoverage : Prop :=
  ∀ (K domains : List Ty) (τ : Ty),
    ArrowPrefix domains τ ∈ K → (domains,τ) ∈ selectRoutes K

def OpenSelectDispatch : Prop :=
  ∀ (i : Program 1) (L G : Program 3) (types : List Nat) (Q : ConstructorPrograms) (H : Program 2)
    (routes : List (List Ty × Ty)) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (xs : Fin 5 → OTerm α) (goal : Formula α),
    Nonempty (Derivation B Γ (programGraph (selectBranches i L G types Q H routes) (suc z) xs)) →
    (∀ domains τ, (domains,τ) ∈ routes → ∀ Δ : List (Formula α),
      (∀ f ∈ Γ, f ∈ Δ) →
      Nonempty (Derivation B Δ (programGraph (selectRoute i L G types Q H domains τ) (suc z) xs)) →
      Nonempty (Derivation B Δ goal)) →
    Nonempty (Derivation B Γ goal)

def NumericSelectDispatch : Prop :=
  ∀ (i : Program 1) (L G : Program 3) (types : List Nat) (Q : ConstructorPrograms) (H : Program 2)
    (routes : List (List Ty × Ty)) (xs : List.Vector Nat 5) (domains : List Ty) (τ : Ty),
    (domains,τ) ∈ routes →
    evaluate (selectRoute i L G types Q H domains τ) xs = 1 →
    evaluate (selectBranches i L G types Q H routes) xs = 1

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3
