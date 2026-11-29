module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermImageStepTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermImageFrameProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeInductionScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageChoiceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeAuxiliaryImageProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameTargets

/-! Follow the original auxiliary physical operands through the raw matrix. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeAuxiliaryStepProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1 (exact_GuardOrdinary exact_GuardNumbered exact_GuardApplication)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageTargetsV1 (rawExchangeImage)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionScopeProofV1 (exact_PreviousExchangeImage)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
open Paper16AccessibilityMilestoneStructuralStackExchangeImageChoiceProofV1 (exact_ExchangeChooseMatrixPair)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermImageStepTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeTermImageFrameProofV1 (packedEndpointRename termImageFrameRename)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneStructuralStackExchangeAuxiliaryImageProofV2 (exact_OpenExchangeAuxiliaryImage)

private theorem parentRename {β : Type} (dom cod fn arg : OTerm α) (j : α → β) :
    (auxiliaryTerm dom cod fn arg).relabel j = auxiliaryTerm (dom.relabel j) (cod.relabel j) (fn.relabel j) (arg.relabel j) :=
  packedEndpointRename 6 [dom,cod,fn,arg] j

theorem exact_ExchangeAuxiliaryImageStep (P : ExchangeImagePrograms)
    (input depth dom cod fn arg dom' cod' fn' arg' l r : OTerm α)
    (src : TermImageStepInput P B Γ input depth (auxiliaryTerm dom cod fn arg) (auxiliaryTerm dom' cod' fn' arg') l r) :
    D B Γ (rawExchangeImage (imageExchange P true) l r) := by
  let goal := rawExchangeImage (imageExchange P true) l r
  apply exact_ExchangeChooseMatrixPair true P.bound input depth fn fn' goal
  intro β j Δ firstL firstR keep leftRun rightRun
  apply exact_ExchangeChooseMatrixPair true P.bound (input.relabel j) (depth.relabel j)
    (arg.relabel j) (arg'.relabel j) (goal.relabel j)
  intro γ q Θ secondL secondR stay runL runR
  let m := q ∘ j
  have all : ∀ p ∈ Γ, p.relabel m ∈ Θ := by
    intro p hp
    exact (formulaRelabelComposition j q p) ▸ stay (p.relabel j) (keep p hp)
  let i := input.relabel m
  let d := depth.relabel m
  let domL := dom.relabel m
  let domR := dom'.relabel m
  let codL := cod.relabel m
  let codR := cod'.relabel m
  let fnL := fn.relabel m
  let fnR := fn'.relabel m
  let argL := arg.relabel m
  let argR := arg'.relabel m
  have here := termImageFrameRename m Θ all src
  simp only [parentRename] at here
  obtain ⟨sleft⟩ := (exact_GuardApplication P.annotation P.type P.headSyntax (constantOne 1)
    B γ Θ domL codL fnL argL).mp here.leftSyntax
  obtain ⟨sright⟩ := (exact_GuardApplication P.annotation P.type P.headSyntax (constantOne 1)
    B γ Θ domR codR fnR argR).mp here.rightSyntax
  have liftL := exchangeImageFork q Θ stay leftRun
  have liftR := exchangeImageFork q Θ stay rightRun
  simp only [matrixColumnReportRename,Term.relabel_relabel] at liftL liftR
  have matL : D B Θ (matrixColumnReport true P.bound i d argL secondL) := by
    simpa only [i,d,argL,m,Term.relabel_relabel] using runL
  have matR : D B Θ (matrixColumnReport true P.bound i d argR secondR) := by
    simpa only [i,d,argR,m,Term.relabel_relabel] using runR
  obtain ⟨lo,ro,success⟩ := exact_OpenExchangeAuxiliaryImage P.head P.declaration rawExchangeBag P.bound
    B γ Θ i d domL domR codL codR fnL fnR argL argR
    (firstL.relabel q) (firstR.relabel q) secondL secondR here.source liftL liftR matL matR
    (fun first Ω across lower edge mLeft mRight => by
      have earlier := exchangeImageKeep Ω across here.earlier
      cases first
      · exact exact_PreviousExchangeImage P true _ argL argR i d secondL secondR lower earlier
          (exchangeImageKeep Ω across ⟨.conjunctionRight (.conjunctionRight (.conjunctionRight sleft))⟩)
          (exchangeImageKeep Ω across ⟨.conjunctionRight (.conjunctionRight (.conjunctionRight sright))⟩) edge mLeft mRight
      · exact exact_PreviousExchangeImage P true _ fnL fnR i d
          (firstL.relabel q) (firstR.relabel q) lower earlier
          (exchangeImageKeep Ω across ⟨.conjunctionLeft (.conjunctionRight (.conjunctionRight sleft))⟩)
          (exchangeImageKeep Ω across ⟨.conjunctionLeft (.conjunctionRight (.conjunctionRight sright))⟩) edge mLeft mRight)
  simp only [formulaRelabelComposition,goal,exchangeImageResultRename,Term.relabel_relabel]
  exact exact_ExchangeImageResult (imageExchange P true) true P.bound i d
    (auxiliaryTerm domL codL fnL argL) (auxiliaryTerm domR codR fnR argR)
    _ _ (l.relabel m) (r.relabel m) lo ro here.leftRun here.rightRun success

#print axioms exact_ExchangeAuxiliaryImageStep

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeAuxiliaryStepProofV1
