module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Proofs of the frozen `OpenLambdaClipWindow` and `VariableFrontKeepsNoGroundLambda`
(`Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2`; Fable D, 27 November 2026).

Clip: the head-cell report enters the second alternative of the outer branch; inside, either
the comparison with one reports zero, and then the leaf itself reports `suc z`, which the
comparison accepts (functionality: `suc z = z`), or it does not report zero, and the constant
zero reports `suc z`.

Variable front: the header test `header 0 2` rejects a key whose head cell is 2
(`headerReject`), so the front returns its inner leaf. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneLambdaClipWindowOpenProofV2

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchElim zeroBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalBetaTotalityProof (addHyp)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue valueUnique)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalCoverTypeLeafIntrinsicTargets (onRaw)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (variableFrontWindow variableWindowValue)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2
  (byCases nonzeroBranchElim tagAccept headerReject)
open Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2

attribute [local irreducible] programGraph

variable {body : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

/-- A unary report on the raw key, read on the leaf tape `[ctx, raw]`. -/
private theorem atRaw (P : Program 1) (out ctx k : OTerm α)
    (h : Nonempty (Derivation body Γ (programGraph P out ![k]))) :
    Nonempty (Derivation body Γ (programGraph (onRaw P) out ![ctx, k])) := by
  apply compositionValue P (fun _ : Fin 1 => (.projection 1 : Program 2)) out ![ctx, k] ![k] h
  intro i
  obtain rfl := Fin.eq_zero i
  exact projectionValue (1 : Fin 2) ![ctx, k]

/-- The clipped value is never one. -/
private theorem clipNeverOne (base : Program 2) (xs : Fin 2 → OTerm α)
    (held : Nonempty (Derivation body Γ (programGraph (clipOne base) (suc z) xs))) :
    Nonempty (Derivation body Γ ⊥) := by
  let test : Formula α := programGraph (reportsOne base) z xs
  have held' : Nonempty (Derivation body Γ
      (programGraph (branch (reportsOne base) base (constantZero 2)) (suc z) xs)) := held
  apply byCases test
  · have off : Nonempty (Derivation body (test :: Γ) test) :=
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    obtain ⟨heldProof⟩ := held'
    have leaf : Nonempty (Derivation body (test :: Γ) (programGraph base (suc z) xs)) :=
      zeroBranchElim (reportsOne base) base (constantZero 2) (suc z) xs off
        ⟨addHyp heldProof test⟩
    have accepted : Nonempty (Derivation body (test :: Γ)
        (programGraph (reportsOne base) (suc z) xs)) := by
      apply compositionValue equalityTest ![base, literal 2 1] (suc z) xs ![suc z, numeral 1]
        (equalitySelf (suc z))
      intro i
      exact Fin.cases leaf (Fin.cases (literalGraph 1 xs) (fun e => Fin.elim0 e)) i
    obtain ⟨clash⟩ := valueUnique (reportsOne base) (suc z) z xs accepted off
    exact ⟨sucNeZeroApply clash⟩
  · have on : Nonempty (Derivation body (test.not :: Γ) test.not) :=
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    obtain ⟨heldProof⟩ := held'
    have zeroReport : Nonempty (Derivation body (test.not :: Γ)
        (programGraph (constantZero 2) (suc z) xs)) :=
      nonzeroBranchElim (reportsOne base) base (constantZero 2) (suc z) xs on
        ⟨addHyp heldProof test.not⟩
    obtain ⟨clash⟩ := valueUnique (constantZero 2) (suc z) z xs zeroReport (constantZeroValue xs)
    exact ⟨sucNeZeroApply clash⟩

theorem exact_OpenLambdaClipWindow : OpenLambdaClipWindow := by
  intro base body α Γ ctx k tagged held
  have control : Nonempty (Derivation body Γ (programGraph (onRaw lambdaTag) (suc z) ![ctx, k])) :=
    atRaw lambdaTag (suc z) ctx k (tagAccept cellHead 2 k tagged)
  have held' : Nonempty (Derivation body Γ
      (programGraph (branch (onRaw lambdaTag) base (clipOne base)) (suc z) ![ctx, k])) := held
  exact clipNeverOne base ![ctx, k]
    (successorBranchElim (onRaw lambdaTag) base (clipOne base) (suc z) z ![ctx, k] control held')

theorem exact_VariableFrontKeepsNoGroundLambda : VariableFrontKeepsNoGroundLambda := by
  intro T base inner body α Γ ctx k tagged held
  have rejected : Nonempty (Derivation body Γ (programGraph (header 0 2) z ![k])) :=
    headerReject 2 0 2 (by decide) k tagged
  have control : Nonempty (Derivation body Γ
      (programGraph (onRaw (header 0 2)) z ![ctx, k])) :=
    atRaw (header 0 2) z ctx k rejected
  have held' : Nonempty (Derivation body Γ
      (programGraph (branch (onRaw (header 0 2)) base (variableWindowValue T)) (suc z)
        ![ctx, k])) := held
  exact inner body α Γ ctx k tagged
    (zeroBranchElim (onRaw (header 0 2)) base (variableWindowValue T) (suc z) ![ctx, k]
      control held')

#print axioms exact_OpenLambdaClipWindow
#print axioms exact_VariableFrontKeepsNoGroundLambda

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneLambdaClipWindowOpenProofV2
