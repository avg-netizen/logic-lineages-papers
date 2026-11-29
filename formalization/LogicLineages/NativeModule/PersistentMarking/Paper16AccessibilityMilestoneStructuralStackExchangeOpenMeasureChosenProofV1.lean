module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureChosenPlainProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxObserversProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxProfileObserversProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! An actual selected term-measure report follows the same nonauxiliary
structural raw exchange once its two physical columns have been compared. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureChosenProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (outputTransport valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverSelectedGrammarAuxScratchMeasuredTargets (chosenMeasure)
open NumberedWindowInternalLiteralAuxProfileObserversProof (unaryObserver exact_OpenUnaryObserverElim)
open NumberedWindowInternalLiteralChildGuardEdgeProof (childGuardObservers)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxObserversProofV1 (exact_OpenStructuralNonAuxObserverCases)
open Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxObserversTargetsV1 (CommonChildGuardReports)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureChildProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureChosenPlainProofV1 (exact_OpenChosenPlainMeasureReport)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem targetShape (ctx ty a b : OTerm α)
    (source : D B Γ (unary termShape z a))
    (guards : CommonChildGuardReports B Γ ctx ty a b) :
    D B Γ (unary termShape z b) := by
  obtain ⟨v,la,rb⟩ := guards (unaryObserver termShape) (by simp [childGuardObservers])
  have first := exact_OpenUnaryObserverElim termShape ctx ty a v la
  have last := exact_OpenUnaryObserverElim termShape ctx ty b v rb
  exact outputTransport termShape v z ![b] (valueUnique termShape v z ![a] first source) last

private theorem withShapes (invariant : OpenStructuralRawMeasure) (P : ExchangeImagePrograms) (F : Program 1)
    (a b m : OTerm α)
    (sa : D B Γ (unary (imageSyntax P true) (suc z) a))
    (sb : D B Γ (unary (imageSyntax P true) (suc z) b))
    (pa : D B Γ (unary termShape z a))
    (pb : D B Γ (unary termShape z b))
    (raw : G B Γ (imageExchange P true) (suc z) ![a,b])
    (held : D B Γ (unary (chosenMeasure (namedMeasureBase (actualTermMeasure F))) m a)) :
    D B Γ (unary (chosenMeasure (namedMeasureBase (actualTermMeasure F))) m b) := by
  let M := chosenMeasure (namedMeasureBase (actualTermMeasure F))
  let goal := unary M m b
  apply exact_PhysicalMeasurePair F true a b goal
  intro β j Δ l r keep ml mr
  let x := a.relabel j
  let y := b.relabel j
  let out := m.relabel j
  have sx := exchangeImageFork j Δ keep sa
  have sy := exchangeImageFork j Δ keep sb
  have px := exchangeImageFork j Δ keep pa
  have py := exchangeImageFork j Δ keep pb
  have observed := exchangeImageFork j Δ keep held
  simp only [exchangeImageUnaryRename,sucRelabel,zRelabel] at sx sy px py observed
  have lr := exchangeImageFork j Δ keep raw
  simp only [exchangeImageGraphRename,sucRelabel,zRelabel] at lr
  have equal := invariant P F true B β Δ x y l r sx sy lr ml mr
  have shared := exact_AlignPhysicalMeasure F true y l r equal mr
  have left := exact_OpenChosenPlainMeasureReport P F x l sx px ml
  have right := exact_OpenChosenPlainMeasureReport P F y l sy py shared
  simp only [goal,exchangeImageUnaryRename]
  exact outputTransport M l out ![y] (valueUnique M l out ![x] left observed) right

theorem exact_ChosenStructuralMeasureFromRaw (invariant : OpenStructuralRawMeasure) :
    OpenStructuralChosenNonAuxMeasure := by
  intro P F B α Γ a b m M sa sb plain raw held
  let goal := unary M m b
  apply exact_OpenStructuralNonAuxObserverCases P B α Γ z z a b goal sa sb plain raw
  intro β j Δ keep observers
  let x := a.relabel j
  let y := b.relabel j
  let out := m.relabel j
  have sx := exchangeImageFork j Δ keep sa
  have sy := exchangeImageFork j Δ keep sb
  have px := exchangeImageFork j Δ keep plain
  have measured := exchangeImageFork j Δ keep held
  simp only [exchangeImageUnaryRename,sucRelabel,zRelabel] at sx sy px measured
  have lr := exchangeImageFork j Δ keep raw
  simp only [exchangeImageGraphRename,sucRelabel,zRelabel] at lr
  have py := targetShape ((z : OTerm α).relabel j) ((z : OTerm α).relabel j) x y px observers
  simp only [goal,exchangeImageUnaryRename]
  exact withShapes invariant P F x y out sx sy px py lr measured

#print axioms exact_ChosenStructuralMeasureFromRaw

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMeasureChosenProofV1
