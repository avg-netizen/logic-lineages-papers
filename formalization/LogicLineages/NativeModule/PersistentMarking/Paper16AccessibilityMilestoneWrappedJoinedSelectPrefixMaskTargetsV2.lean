module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1
public import LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalizationDefinitions
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectChosenTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentFiniteWindowTargetsV1

/-! On a genuine finite chosen type, open the original ordered Select
prefix with its literal type and witness domain reports. Untyped numeric
inputs outside that menu retain the old acceptances. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixMaskTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero conjunction)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowCopyAlgorithm (Entries)
open NumberedWindowFieldAlgorithm (pack unpackNode)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowRootDispatchAlgorithm (fixed parts)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (selectRoutes)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (AnnotationTypeFit)
open Paper16AccessibilityMilestoneWrappedJoinedSelectLookupTargetsV1 (rawSelectSeed SelectLookupReports)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1 (rawSelectApplyPrefix rawSelectPrefixTerm)
open Spine (ArrowPrefix)

def rawSelectType (Ann : Program 1) : Program 3 := .composition Ann ![rawSelectSeed]

def rawSelectTypeMember (Ann : Program 1) (K : List Ty) : Program 3 :=
  .composition (literalMember (K.map encodeTy)) ![rawSelectType Ann]

def rawSelectPrefixTest (Ann : Program 1) (domains : List Ty) (τ : Ty) : Program 3 :=
  conjunction (.composition equalityTest ![rawSelectType Ann,literal 3 (encodeTy (ArrowPrefix domains τ))])
    (conjunction (.composition equalityTest ![frameSlot 1 0,literal 3 (encodeTy τ)])
      (conjunction (.composition equalityTest ![frameSlot 2 1,literal 3 (pack (domains.map encodeTy))])
        (.composition equalityTest ![rawSelectApplyPrefix τ rawSelectSeed domains,.projection 2])))

def rawSelectPrefixBranches (Ann : Program 1) : List (List Ty × Ty) → Program 3
  | [] => constantZero 3
  | (domains,τ) :: rest =>
    branch (normalize (rawSelectPrefixTest Ann domains τ)) (rawSelectPrefixBranches Ann rest) (constantOne 3)

def rawSelectPrefixMask (Ann : Program 1) (K : List Ty) : Program 3 :=
  branch (rawSelectTypeMember Ann K) (constantOne 3) (rawSelectPrefixBranches Ann (selectRoutes K))

def RawSelectSeedFromReports : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q w r payload f ann label bs es flag index domains code selected : OTerm α) (extra : Bool),
    SelectLookupReports B Γ ctx ty q w r payload f ann label bs es flag index domains code selected extra →
    D B Γ (programGraph rawSelectSeed selected ![q,payload,r])

def OpenPhysicalSelectPrefix : Prop :=
  ∀ (Ann : Program 1) (K : List Ty) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q w r payload f ann label bs es flag index rawDomains code selected selectedTy : OTerm α)
    (extra : Bool) (goal : Formula α),
    SelectLookupReports B Γ ctx ty q w r payload f ann label bs es flag index rawDomains code selected extra →
    D B Γ (unary Ann selectedTy selected) →
    D B Γ (unary (literalMember (K.map encodeTy)) (suc z) selectedTy) →
    D B Γ (programGraph (rawSelectPrefixMask Ann K) (suc z) ![q,payload,r]) →
    (∀ (domains : List Ty) (τ : Ty), (domains,τ) ∈ selectRoutes K →
      ∀ Δ : List (Formula α), (∀ h ∈ Γ, h ∈ Δ) →
      D B Δ (eqn selectedTy (numeral (encodeTy (ArrowPrefix domains τ)))) →
      D B Δ (eqn ann (numeral (encodeTy τ))) →
      D B Δ (eqn rawDomains (numeral (pack (domains.map encodeTy)))) →
      D B Δ (eqn r (rawSelectPrefixTerm f label bs es τ selected domains)) →
      D B Δ goal) →
    D B Γ goal

def RawSelectPrefixMaskNumeric : Prop :=
  ∀ (Ann : Program 1) (K : List Ty) (entries : Entries) (heads : List Nat)
    (q payload r : Nat) (fields : List Nat),
    AnnotationTypeFit Ann →
    unpackNode payload = some (2,fields) →
    parts (fixed entries heads) q r 2 fields = true →
    evaluate (rawSelectPrefixMask Ann K) (q ::ᵥ payload ::ᵥ r ::ᵥ nil) = 1

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixMaskTargetsV2
