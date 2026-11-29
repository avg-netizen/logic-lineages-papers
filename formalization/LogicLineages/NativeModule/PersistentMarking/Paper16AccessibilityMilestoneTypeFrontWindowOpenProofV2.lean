module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Proofs of the frozen open-term laws `OpenTypeFront`, `TypeFrontKeepsStoredType`,
`LambdaClipKeepsStoredType`, `VariableFrontKeepsStoredType`, `VariableFrontStoredType`
(`Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2`; Fable D2, 28 November 2026). Every
branch is split by excluded middle on its control's zero report (`byCases`,
`nonzeroBranchElim` of Fable D's `…VisibleFrontSupportV2`), so no eigenvariable is introduced. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneTypeFrontWindowOpenProofV2

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchElim zeroBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue successorValue valueUnique)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply cancelSuc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalCoverTypeLeafIntrinsicTargets (onRaw)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2
  (variableFrontWindow variableWindowValue variableResult variableGuard contextParsed)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (byCases addOne nonzeroBranchElim)
open Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2
  (lambdaClipWindow clipOne reportsOne lambdaTag)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2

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

/-- A positive report of a branch whose first alternative is the zero program comes from its
second alternative. -/
theorem branchZeroTail (control tail : Program 2) (out : OTerm α) (xs : Fin 2 → OTerm α)
    (held : Nonempty (Derivation body Γ
      (programGraph (branch control (constantZero 2) tail) (suc out) xs))) :
    Nonempty (Derivation body Γ (programGraph tail (suc out) xs)) := by
  let test : Formula α := programGraph control z xs
  apply byCases test
  · have off : Nonempty (Derivation body (test :: Γ) test) :=
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    have zeroReport := zeroBranchElim control (constantZero 2) tail (suc out) xs off
      (addOne test held)
    obtain ⟨clash⟩ := valueUnique (constantZero 2) (suc out) z xs zeroReport (constantZeroValue xs)
    exact ⟨Derivation.explosion (sucNeZeroApply clash)⟩
  · have on : Nonempty (Derivation body (test.not :: Γ) test.not) :=
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    exact nonzeroBranchElim control (constantZero 2) tail (suc out) xs on (addOne test.not held)

/-- A positive report of the result program is the successor of field 0. -/
theorem resultIsField (ctx k out f : OTerm α)
    (fieldAt : Nonempty (Derivation body Γ (unary (field 0) f k)))
    (held : Nonempty (Derivation body Γ (programGraph variableResult (suc out) ![ctx, k]))) :
    Nonempty (Derivation body Γ (eqn out f)) := by
  have fieldAt' : Nonempty (Derivation body Γ (programGraph (field 0) f ![k])) := fieldAt
  have expected : Nonempty (Derivation body Γ (programGraph variableResult (suc f) ![ctx, k])) := by
    apply atRaw (.composition .succ (fun _ : Fin 1 => field 0)) (suc f) ctx k
    apply compositionValue .succ (fun _ : Fin 1 => field 0) (suc f) ![k] ![f]
      (successorValue ![f])
    intro i
    obtain rfl := Fin.eq_zero i
    exact fieldAt'
  obtain ⟨same⟩ := valueUnique variableResult (suc out) (suc f) ![ctx, k] held expected
  exact ⟨cancelSuc same⟩

/-- A positive report of the replaced tail is the successor of field 0. -/
theorem tailValue (base : Program 2) (ctx k out f : OTerm α)
    (fieldAt : Nonempty (Derivation body Γ (unary (field 0) f k)))
    (held : Nonempty (Derivation body Γ
      (programGraph (branch base (constantZero 2) variableResult) (suc out) ![ctx, k]))) :
    Nonempty (Derivation body Γ (eqn out f)) :=
  resultIsField ctx k out f fieldAt (branchZeroTail base variableResult out ![ctx, k] held)

theorem exact_OpenTypeFront : OpenTypeFront := by
  intro tag arity base body α Γ ctx k out f headerAt fieldAt held
  have control : Nonempty (Derivation body Γ
      (programGraph (onRaw (header tag arity)) (suc z) ![ctx, k])) :=
    atRaw (header tag arity) (suc z) ctx k headerAt
  have held' : Nonempty (Derivation body Γ (programGraph
      (branch (onRaw (header tag arity)) base (branch base (constantZero 2) variableResult))
      (suc out) ![ctx, k])) := held
  exact tailValue base ctx k out f fieldAt
    (successorBranchElim (onRaw (header tag arity)) base
      (branch base (constantZero 2) variableResult) (suc out) z ![ctx, k] control held')

theorem exact_TypeFrontKeepsStoredType : TypeFrontKeepsStoredType := by
  intro tag arity tag' arity' base inner body α Γ ctx k out f headerAt fieldAt held
  let test : Formula α := programGraph (onRaw (header tag' arity')) z ![ctx, k]
  have held' : Nonempty (Derivation body Γ (programGraph
      (branch (onRaw (header tag' arity')) base (branch base (constantZero 2) variableResult))
      (suc out) ![ctx, k])) := held
  apply byCases test
  · have off : Nonempty (Derivation body (test :: Γ) test) :=
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    have leaf := zeroBranchElim (onRaw (header tag' arity')) base
      (branch base (constantZero 2) variableResult) (suc out) ![ctx, k] off (addOne test held')
    exact inner body α (test :: Γ) ctx k out f (addOne test headerAt) (addOne test fieldAt) leaf
  · have on : Nonempty (Derivation body (test.not :: Γ) test.not) :=
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    have tail := nonzeroBranchElim (onRaw (header tag' arity')) base
      (branch base (constantZero 2) variableResult) (suc out) ![ctx, k] on
      (addOne test.not held')
    exact tailValue base ctx k out f (addOne test.not fieldAt) tail

/-- A positive report of the clipped leaf is a report of the leaf. -/
theorem lambdaClipUnderlying (base : Program 2) (out : OTerm α) (xs : Fin 2 → OTerm α)
    (held : Nonempty (Derivation body Γ (programGraph (lambdaClipWindow base) (suc out) xs))) :
    Nonempty (Derivation body Γ (programGraph base (suc out) xs)) := by
  let test : Formula α := programGraph (onRaw lambdaTag) z xs
  have held' : Nonempty (Derivation body Γ
      (programGraph (branch (onRaw lambdaTag) base (clipOne base)) (suc out) xs)) := held
  apply byCases test
  · have off : Nonempty (Derivation body (test :: Γ) test) :=
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    exact zeroBranchElim (onRaw lambdaTag) base (clipOne base) (suc out) xs off (addOne test held')
  · have on : Nonempty (Derivation body (test.not :: Γ) test.not) :=
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    have clipped : Nonempty (Derivation body (test.not :: Γ)
        (programGraph (branch (reportsOne base) base (constantZero 2)) (suc out) xs)) :=
      nonzeroBranchElim (onRaw lambdaTag) base (clipOne base) (suc out) xs on
        (addOne test.not held')
    let second : Formula α := programGraph (reportsOne base) z xs
    apply byCases second
    · have off : Nonempty (Derivation body (second :: test.not :: Γ) second) :=
        ⟨Derivation.hypothesis List.mem_cons_self⟩
      exact zeroBranchElim (reportsOne base) base (constantZero 2) (suc out) xs off
        (addOne second clipped)
    · have on2 : Nonempty (Derivation body (second.not :: test.not :: Γ) second.not) :=
        ⟨Derivation.hypothesis List.mem_cons_self⟩
      have zeroReport := nonzeroBranchElim (reportsOne base) base (constantZero 2) (suc out) xs
        on2 (addOne second.not clipped)
      obtain ⟨clash⟩ := valueUnique (constantZero 2) (suc out) z xs zeroReport
        (constantZeroValue xs)
      exact ⟨Derivation.explosion (sucNeZeroApply clash)⟩

theorem exact_LambdaClipKeepsStoredType : LambdaClipKeepsStoredType := by
  intro tag arity base inner body α Γ ctx k out f headerAt fieldAt held
  exact inner body α Γ ctx k out f headerAt fieldAt (lambdaClipUnderlying base out ![ctx, k] held)

/-- A positive report of the free-variable value is the successor of field 0. -/
theorem variableValueIsField (T : Program 1) (ctx k out f : OTerm α)
    (fieldAt : Nonempty (Derivation body Γ (unary (field 0) f k)))
    (held : Nonempty (Derivation body Γ
      (programGraph (variableWindowValue T) (suc out) ![ctx, k]))) :
    Nonempty (Derivation body Γ (eqn out f)) := by
  have held' : Nonempty (Derivation body Γ (programGraph
      (branch contextParsed (constantZero 2)
        (branch (variableGuard T) (constantZero 2) variableResult)) (suc out) ![ctx, k])) := held
  exact resultIsField ctx k out f fieldAt
    (branchZeroTail (variableGuard T) variableResult out ![ctx, k]
      (branchZeroTail contextParsed (branch (variableGuard T) (constantZero 2) variableResult)
        out ![ctx, k] held'))

theorem exact_VariableFrontKeepsStoredType : VariableFrontKeepsStoredType := by
  intro tag arity T base inner body α Γ ctx k out f headerAt fieldAt held
  let test : Formula α := programGraph (onRaw (header 0 2)) z ![ctx, k]
  have held' : Nonempty (Derivation body Γ (programGraph
      (branch (onRaw (header 0 2)) base (variableWindowValue T)) (suc out) ![ctx, k])) := held
  apply byCases test
  · have off : Nonempty (Derivation body (test :: Γ) test) :=
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    have leaf := zeroBranchElim (onRaw (header 0 2)) base (variableWindowValue T) (suc out)
      ![ctx, k] off (addOne test held')
    exact inner body α (test :: Γ) ctx k out f (addOne test headerAt) (addOne test fieldAt) leaf
  · have on : Nonempty (Derivation body (test.not :: Γ) test.not) :=
      ⟨Derivation.hypothesis List.mem_cons_self⟩
    have tail := nonzeroBranchElim (onRaw (header 0 2)) base (variableWindowValue T) (suc out)
      ![ctx, k] on (addOne test.not held')
    exact variableValueIsField T ctx k out f (addOne test.not fieldAt) tail

theorem exact_VariableFrontStoredType : VariableFrontStoredType := by
  intro T base body α Γ ctx k out f headerAt fieldAt held
  have control : Nonempty (Derivation body Γ
      (programGraph (onRaw (header 0 2)) (suc z) ![ctx, k])) :=
    atRaw (header 0 2) (suc z) ctx k headerAt
  have held' : Nonempty (Derivation body Γ (programGraph
      (branch (onRaw (header 0 2)) base (variableWindowValue T)) (suc out) ![ctx, k])) := held
  exact variableValueIsField T ctx k out f fieldAt
    (successorBranchElim (onRaw (header 0 2)) base (variableWindowValue T) (suc out) z
      ![ctx, k] control held')

#print axioms exact_OpenTypeFront
#print axioms exact_TypeFrontKeepsStoredType
#print axioms exact_LambdaClipKeepsStoredType
#print axioms exact_VariableFrontKeepsStoredType
#print axioms exact_VariableFrontStoredType

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneTypeFrontWindowOpenProofV2
