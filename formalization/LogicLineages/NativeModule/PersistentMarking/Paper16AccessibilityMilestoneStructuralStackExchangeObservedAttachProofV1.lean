module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxObserversProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeMeasuredAttachProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxMemoProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralEnrichedEdgeReversalProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxProfileObserversProof

/-! The actual structural raw reports and all six original observers reach the
same recursive measured E. Frozen target SHA-256 `9cff9bd16936b4143b3c45515191c7e2278d84667f521f2ef0066dc5c6083f74`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (valueUnique outputTransport)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open NumberedWindowInternalLiteralAuxProfileObserversProof (unaryObserver exact_OpenUnaryObserverElim)
open NumberedWindowInternalLiteralBiAuxRawMemoOpenProof (biAuxRawMemo)
open NumberedWindowInternalLiteralChildGuardEdgeProof (childGuardObservers)
open NumberedWindowInternalLiteralEnrichedEdgeReversalProof (edgeRename)
open NumberedWindowInternalMeasuredExchangeThinOpenTargets (accepted)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeMeasuredAttachProofV1
  (exact_OpenJoinedMeasuredNonAuxAttach)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxMemoProofV1
  (exact_OpenNonAuxRawMemoEquivalence)
open Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxObserversProofV1
  (exact_OpenStructuralNonAuxObserverCases)
open Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxObserversTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoProofV1 (exact_OpenExchangeColumnGuards)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem observedPlain (ctx ty a b : OTerm α)
    (plain : D B Γ (unary termShape z a))
    (held : CommonChildGuardReports B Γ ctx ty a b) :
    D B Γ (unary termShape z b) := by
  obtain ⟨v,left,right⟩ := held (unaryObserver termShape) (by simp [childGuardObservers])
  have first := exact_OpenUnaryObserverElim termShape ctx ty a v left
  have next := exact_OpenUnaryObserverElim termShape ctx ty b v right
  have same := valueUnique termShape v z ![a] first plain
  exact outputTransport termShape v z ![b] same next

theorem exact_OpenObservedJoinedMeasuredNonAuxAttach : OpenObservedJoinedMeasuredNonAuxAttach := by
  intro s P base T V TV baseM B α Γ ctx ty a b measure X Va Q E
    positive reversePositive plain forward reverse syntaxA syntaxB validA validB measureA measureB typedA typedB
  let goal := NumberedWindowInternalSparseDirectedSeen.acceptEdge E ctx ty a b
  apply exact_OpenStructuralNonAuxObserverCases P B α Γ ctx ty a b goal syntaxA syntaxB plain forward
  intro β j Δ keep observers
  let c := ctx.relabel j
  let t := ty.relabel j
  let x := a.relabel j
  let y := b.relabel j
  have lo := exchangeImageFork j Δ keep positive
  have hi := exchangeImageFork j Δ keep reversePositive
  simp only [orderRename,typedPairRename,zRelabel] at lo hi
  have plainX := exchangeImageFork j Δ keep plain
  have sx := exchangeImageFork j Δ keep syntaxA
  have sy := exchangeImageFork j Δ keep syntaxB
  have vx := exchangeImageFork j Δ keep validA
  have vy := exchangeImageFork j Δ keep validB
  have mx := exchangeImageFork j Δ keep measureA
  have my := exchangeImageFork j Δ keep measureB
  simp only [exchangeImageUnaryRename,sucRelabel,zRelabel] at plainX sx sy vx vy mx my
  have fr := exchangeImageFork j Δ keep forward
  have rr := exchangeImageFork j Δ keep reverse
  simp only [exchangeImageGraphRename,sucRelabel,zRelabel] at fr rr
  have tx := exchangeImageFork j Δ keep typedA
  have ty' := exchangeImageFork j Δ keep typedB
  simp only [windowRename] at tx ty'
  have plainY := observedPlain c t x y plainX observers
  have aCol := (exact_OpenExchangeColumnGuards true (imageSyntax P true) P.head P.declaration rawExchangeBag
    B β Δ x y).mpr ⟨sx,sy,fr⟩
  have bCol := (exact_OpenExchangeColumnGuards true (imageSyntax P true) P.head P.declaration rawExchangeBag
    B β Δ y x).mpr ⟨sy,sx,rr⟩
  have rawX : D B Δ (accepted (biAuxRawMemo X Va) x y) :=
    (exact_OpenNonAuxRawMemoEquivalence X Va B β Δ x y lo plainX).mpr aCol
  have rawY : D B Δ (accepted (biAuxRawMemo X Va) y x) :=
    (exact_OpenNonAuxRawMemoEquivalence X Va B β Δ y x hi plainY).mpr bCol
  simp only [goal,edgeRename]
  exact exact_OpenJoinedMeasuredNonAuxAttach s X base T V TV baseM B β Δ c t x y (measure.relabel j)
    lo hi plainX plainY rawX rawY vx vy mx my tx ty' observers

#print axioms exact_OpenObservedJoinedMeasuredNonAuxAttach

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachProofV1
