module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectRouteTargetsV1
import LogicLineages.NativeModule.PersistentMarking.FinitePrefixProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphChoiceProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof

/-! Frozen target SHA-256 5691edaf6c37f143ab4403b729cb5d56cde151c88603be521d9d4775ab0baa68. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectRouteProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept normalizeReject)
open ID1Completion.InternalControlGraphChoiceProof (excludedMiddle)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalLessThanSupportProof (oneConstantValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalProbeTargets (typeCode)
open NumberedWindowInternalSparsePathEnvelope (applyUnary field)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody makeUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (endpointAddress)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectChainTargetsV1 (selectRun selectResult)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryTape)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk)
open Paper16AccessibilityMilestoneWrappedJoinedSelectRouteTargetsV1
open Spine (ArrowPrefix)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem subtypeSelf (t : Ty) : t ∈ TypeSupport.subtypes t := by
  cases t <;> simp [TypeSupport.subtypes]

private theorem domainsListed (K : List Ty) (closed : DecisionSourceUniverse.Closed K)
    (domains : List Ty) (τ : Ty) (listed : ArrowPrefix domains τ ∈ K) :
    ∀ σ ∈ domains, σ ∈ K := by
  induction domains with
  | nil => intro σ found; cases found
  | cons first tail ih =>
    let cod := ArrowPrefix tail τ
    intro σ found
    obtain head | inner := List.mem_cons.mp found
    · subst σ
      exact closed (.arrow first cod) listed first (by simp [TypeSupport.subtypes,subtypeSelf])
    · have next : cod ∈ K :=
        closed (.arrow first cod) listed cod (by simp [TypeSupport.subtypes,subtypeSelf])
      exact ih next σ inner

theorem exact_SelectRouteTypesListed : SelectRouteTypesListed := by
  intro K domains τ route
  obtain ⟨source,known,route⟩ := List.mem_flatMap.mp route
  have same : ArrowPrefix domains τ = source := by
    rcases List.mem_cons.mp route with first | later
    · cases first
      rfl
    · exact (FinitePrefixProof.forward source domains τ later).2
  have visited := same ▸ known
  exact ⟨visited,fun closed => domainsListed K closed domains τ visited⟩

private theorem payloadOnTape (n : Nat) (value ctx ty q w r p : OTerm α)
    (env : D B Γ (eqn w (rootWitnessTerm p))) (read : D B Γ (unary (field n) value p)) :
    G B Γ (selectPayloadField n) value ![ctx,ty,q,w,r] := by
  let node := rootWitnessTerm p
  have shell := (packedNode (body := B) (Γ := Γ) (literal 1 0) (numeral 0) [p]
    (literalGraph 0 ![node])).2.1
  have inner := makeUnary (field n) (field 0) value w p read
    (exchangeImageUnaryTape (field 0) node w p (env.map symm) shell)
  apply compositionValue (applyUnary (field n) (field 0)) ![.projection 3] value ![ctx,ty,q,w,r] ![w] inner
  intro i
  obtain rfl := Fin.eq_zero i
  exact projectionValue 3 ![ctx,ty,q,w,r]

private theorem compare (p q : Program 5) (xs : Fin 5 → OTerm α) (a b : OTerm α)
    (left : G B Γ p a xs) (right : G B Γ q b xs) (same : D B Γ (eqn a b)) :
    G B Γ (.composition equalityTest ![p,q]) (suc z) xs := by
  apply compositionValue equalityTest ![p,q] (suc z) xs ![a,b] (equalityOfEqual a b same)
  exact fun j => Fin.cases left (Fin.cases right (fun t => Fin.elim0 t)) j

theorem exact_SelectRouteWitnessFromPhysicalFields : SelectRouteWitnessFromPhysicalFields := by
  intro domains τ B α Γ ctx ty q w r payload flag index actualDomains root shape result fields
  let xs : Fin 5 → OTerm α := ![ctx,ty,q,w,r]
  let node := rawCons (numeral 2) (packedBody [flag,index,actualDomains])
  let key := pack (domains.map encodeTy)
  have decoded := (packedNode (body := B) (Γ := Γ) (literal 1 2) (numeral 2) [flag,index,actualDomains]
    (literalGraph 2 ![node])).2.2.2.1
  have read := payloadOnTape 2 actualDomains ctx ty q w r payload root
    (exchangeImageUnaryTape (field 2) node payload actualDomains (shape.map symm) decoded)
  let first : Program 5 := .composition equalityTest ![.projection 1,literal 5 (encodeTy τ)]
  let second : Program 5 := .composition equalityTest ![selectPayloadField 2,literal 5 key]
  have one : G B Γ first (suc z) xs := compare _ _ xs ty (numeral (encodeTy τ))
    (projectionValue 1 xs) (literalGraph (encodeTy τ) xs) result
  have two : G B Γ second (suc z) xs := compare _ _ xs actualDomains (numeral key)
    read (literalGraph key xs) fields
  exact conjunctionAccept first second xs one two

theorem exact_SelectRouteFromPhysicalReports : SelectRouteFromPhysicalReports := by
  intro i L Gc types Qc H domains τ B α Γ xs source child result target fn args
    witness childRead childTyped sourceRead member copies apps progress targetRead equality
  let ty := typeCode (formulaType (ArrowPrefix domains τ))
  let typing := selectTyped H (ArrowPrefix domains τ) fn
  let argCheck : Program 5 := .composition (constructorArgument i Gc types) ![endpointAddress L 2,fn]
  let copiesCheck := selectCopyChecks i Gc types Qc H (endpointAddress L 2) args
  let appCheck := selectRun i L fn args
  let equalCheck : Program 5 := .composition equalityTest ![selectResult L fn args,endpointAddress L 4]
  have typed : G B Γ typing (suc z) xs := by
    apply compositionValue H ![literal 5 ty,fn] (suc z) xs ![numeral ty,child] childTyped
    exact fun j => Fin.cases (literalGraph ty xs) (Fin.cases childRead (fun t => Fin.elim0 t)) j
  have checked : G B Γ argCheck (suc z) xs := by
    apply compositionValue (constructorArgument i Gc types) ![endpointAddress L 2,fn]
      (suc z) xs ![source,child] member
    exact fun j => Fin.cases sourceRead (Fin.cases childRead (fun t => Fin.elim0 t)) j
  have reaches : G B Γ equalCheck (suc z) xs := compare _ _ xs result target progress targetRead equality
  have atEnd := conjunctionAccept appCheck equalCheck xs apps reaches
  have withCopies := conjunctionAccept copiesCheck (conjunction appCheck equalCheck) xs copies atEnd
  have withArg := conjunctionAccept argCheck
    (conjunction copiesCheck (conjunction appCheck equalCheck)) xs checked withCopies
  have withType := conjunctionAccept typing
    (conjunction argCheck (conjunction copiesCheck (conjunction appCheck equalCheck))) xs typed withArg
  exact conjunctionAccept (selectRouteWitness domains τ)
    (conjunction typing (conjunction argCheck (conjunction copiesCheck (conjunction appCheck equalCheck))))
    xs witness withType

theorem exact_SelectBranchesFromPhysicalRoute : SelectBranchesFromPhysicalRoute := by
  intro i L Gc types Qc H routes domains τ
  induction routes with
  | nil => intro B α Γ xs impossible _; cases impossible
  | cons route tail ih =>
    obtain ⟨first,cod⟩ := route
    intro B α Γ xs listed accepted
    let p := selectRoute i L Gc types Qc H first cod
    let rest := selectBranches i L Gc types Qc H tail
    obtain same | next := List.mem_cons.mp listed
    · cases same
      exact successorBranchIntro (normalize p) rest (constantOne 5) (suc z) z xs
        (normalizeAccept p xs accepted) (oneConstantValue xs)
    · apply stationaryCases (show D B Γ
        (programGraph p (suc z) xs ⊔ (programGraph p (suc z) xs).not) from ⟨excludedMiddle _⟩)
      · exact successorBranchIntro (normalize p) rest (constantOne 5) (suc z) z xs
          (normalizeAccept p xs hyp) (oneConstantValue xs)
      · exact zeroBranchIntro (normalize p) rest (constantOne 5) (suc z) xs
          (normalizeReject p xs hyp) (ih B α _ xs next (wk accepted))

#print axioms exact_SelectRouteTypesListed
#print axioms exact_SelectRouteWitnessFromPhysicalFields
#print axioms exact_SelectRouteFromPhysicalReports
#print axioms exact_SelectBranchesFromPhysicalRoute

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectRouteProofV1
