module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRoundObserverInterfaceProof

/-! An intrinsic typed child has one result type in the original coherent
lexical window. A physical typed memo edge preserving the actual least
also preserves the result of the original finite child-address search,
including failed alternatives and the zero address. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedChildStableTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFreshWindow)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (childAddress)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)

def OpenWindowTypeUnique (Q : Program 3) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx a t u : OTerm α),
    D B Γ (windowAt Q ctx t a) → D B Γ (windowAt Q ctx u a) → D B Γ (eqn t u)

def CoherentLexicalWindowTypeUnique : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV M : Program 1),
    let P := typedTermPrograms s F Decl DA R TV HV
    let V := zeroShiftSyntax P.syntaxGuard TV
    HeaderedSyntaxLeaf (unitAuxSyntax V TV) →
    OpenWindowTypeUnique (lexicalFreshWindow s F Decl DA R TV HV M)

def GuardedChildLeastStableAtEveryType : Prop :=
  ∀ (Q L : Program 3) (E : Program 4),
    OpenWindowTypeUnique Q → Preserves E L →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty left right candidate value : OTerm α),
      D B Γ (windowAt Q ctx ty left) → D B Γ (windowAt Q ctx ty right) →
      D B Γ (acceptEdge E ctx ty left right) →
      D B Γ (programGraph (guardedChildLeast Q L) value ![ctx,candidate,left]) →
      D B Γ (programGraph (guardedChildLeast Q L) value ![ctx,candidate,right])

def ChildAddressRespectsTypedMemoEdge : Prop :=
  ∀ (Q L : Program 3) (E : Program 4),
    OpenWindowTypeUnique Q → Preserves E L →
    ∀ (types : List Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty left right value : OTerm α),
      D B Γ (windowAt Q ctx ty left) → D B Γ (windowAt Q ctx ty right) →
      D B Γ (acceptEdge E ctx ty left right) →
      D B Γ (programGraph (childAddress (guardedChildLeast Q L) types) value ![ctx,left]) →
      D B Γ (programGraph (childAddress (guardedChildLeast Q L) types) value ![ctx,right])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedChildStableTargetsV2
