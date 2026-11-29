module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedChildStableTargetsV2

/-! The original finite child scan reaches the one actual typed fiber.
The explicit typed-address constructor preserves the physical seed. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectChildTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFreshWindow)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (typedChildAddress childAddress)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (selectAddress)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit)

def TypedSelectedAddress : Prop :=
  ∀ (L : Program 3) (ty : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx raw k : OTerm α),
    D B Γ (programGraph L (suc k) ![ctx,numeral ty,raw]) →
    D B Γ (programGraph (typedChildAddress L ty) (addressTerm ctx (numeral ty) k) ![ctx,raw])

def SelectAddressFromPhysicalLeast : Prop :=
  ∀ (L : Program 3) (σ : Ty) (seed : Program 5)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx raw k : OTerm α) (xs : Fin 5 → OTerm α),
    xs 0 = ctx →
    D B Γ (programGraph seed raw xs) →
    D B Γ (programGraph L (suc k) ![ctx,numeral (encodeTy σ),raw]) →
    D B Γ (programGraph (selectAddress L σ seed) (addressTerm ctx (numeral (encodeTy σ)) k) xs)

def OpenCoherentChildScanOfTypedLeast : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (F Decl DA R TV HV fallback : Program 1) (L : Program 3),
    let s := fixed S K
    let Pl := typedTermPrograms s F Decl DA R TV HV
    let V := zeroShiftSyntax Pl.syntaxGuard TV
    let baseM := namedMeasureBase (actualTermMeasure fallback)
    let Q := lexicalFreshWindow s F Decl DA R TV HV baseM
    DeclarationTypeFit Decl → HeaderedSyntaxLeaf V →
    ∀ (types : List Nat) (ty : Nat), ty ∈ types →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx raw k : OTerm α),
    D B Γ (windowAt Q ctx (numeral ty) raw) →
    D B Γ (programGraph L (suc k) ![ctx,numeral ty,raw]) →
    D B Γ (programGraph (childAddress (guardedChildLeast Q L) types)
      (addressTerm ctx (numeral ty) k) ![ctx,raw])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectChildTargetsV2
