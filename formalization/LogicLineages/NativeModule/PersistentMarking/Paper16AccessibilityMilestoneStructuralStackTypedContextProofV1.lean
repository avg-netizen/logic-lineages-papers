module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenConsBuildProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof

/-! Actual typed lexical cons. Frozen target SHA-256
`2312995858d79add6ad38968ac491e46023f2b7b8c7a7d65a3ff769cfe9f46fe`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedContextProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCases)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue successorValue valueUnique headTransport programRename)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalRawListRecursion (recGraph)
open ID1Completion.InternalRawListRecursionProof (consValue)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open ID1Completion.InternalListCodec (consCode)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalSparseFieldParser (parser prependResult prependPayload)
open NumberedWindowInternalSparseFieldParserOpenConsBuildProof (consFromPrepend)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary takeUnary unaryRename rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem extendedParser (b ctx tail output : OTerm α)
    (old : G B Γ parser (suc tail) ![ctx])
    (code : G B Γ consCode output ![b,tail]) :
    G B Γ parser (suc output) ![rawCons b ctx] := by
  let xs : Fin 2 → OTerm α := ![b,suc tail]
  let pred : Program 2 := .composition predecessor (fun _ : Fin 1 => .projection 1)
  have under : G B Γ pred tail xs := by
    apply compositionValue predecessor (fun _ : Fin 1 => .projection 1) tail xs ![suc tail]
      (predecessorSuccessor tail)
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 xs
  let push : Program 2 := .composition consCode ![.projection 0,pred]
  have newCode : G B Γ push output xs := by
    apply compositionValue consCode ![.projection 0,pred] output xs ![b,tail] code
    intro i
    exact Fin.cases (projectionValue 0 xs) (Fin.cases under (fun j => Fin.elim0 j)) i
  have done : G B Γ prependPayload (suc output) xs := by
    apply compositionValue .succ (fun _ : Fin 1 => push) (suc output) xs ![output]
      (successorValue ![output])
    intro i
    obtain rfl := Fin.eq_zero i
    exact newCode
  have prepend : G B Γ prependResult (suc output) xs :=
    successorBranchIntro (.projection 1) (constantZero 2) prependPayload (suc output) tail xs
      (projectionValue 1 xs) done
  exact consFromPrepend (suc output) (rawCons b ctx) b ctx (suc tail) (consGraph b ctx) old prepend

private theorem foldPush (TV : Program 1) (binder tail combined : OTerm α)
    (typed : G B Γ TV (suc z) ![binder])
    (old : G B Γ (contextTypeFold TV) (suc z) ![tail])
    (code : G B Γ consCode combined ![binder,tail]) :
    G B Γ (contextTypeFold TV) (suc z) ![combined] := by
  let xs : Fin 2 → OTerm α := ![binder,suc z]
  let check : Program 2 := .composition TV (fun _ : Fin 1 => .projection 0)
  have head : G B Γ check (suc z) xs := by
    apply compositionValue TV (fun _ : Fin 1 => .projection 0) (suc z) xs ![binder] typed
    intro j
    obtain rfl := Fin.eq_zero j
    exact projectionValue 0 xs
  have next : G B Γ (contextTypeStep TV) (suc z) xs :=
    conjunctionAccept check (.projection 1) xs head (projectionValue 1 xs)
  exact consValue (constantOne 0) (contextTypeStep TV) combined binder tail (suc z) (suc z) Fin.elim0
    code old next

theorem exact_TypedContextGuardPush : TypedContextGuardPush := by
  intro TV B α Γ binder ctx binderType oldCtx
  let F := contextTypeFold TV
  let step := applyUnary F parsedPredecessor
  let goal := unary (typedContextGuard TV) (suc z) (rawCons binder ctx)
  apply optionGraphCases parser ![ctx] goal
  · intro β j Δ keep absent
    rw [unaryInputsRename] at absent
    have old := renameInto oldCtx j Δ keep
    simp only [unaryRename,sucRelabel,zRelabel] at old
    let xs : Fin 1 → OTerm β := ![ctx.relabel j]
    have impossible := zeroBranchElim parser (constantZero 1) step (suc z) xs absent old
    obtain ⟨no⟩ := valueUnique (constantZero 1) (suc z) z xs impossible (constantZeroValue xs)
    exact ⟨Derivation.explosion (sucNeZeroApply no)⟩
  · intro β j Δ payload keep parsed
    rw [unaryInputsRename] at parsed
    simp only [goal,unaryRename,sucRelabel,zRelabel,rawConsRename]
    let b := binder.relabel j
    let c := ctx.relabel j
    have old := renameInto oldCtx j Δ keep
    simp only [unaryRename,sucRelabel,zRelabel] at old
    have binder' := renameInto binderType j Δ keep
    simp only [unaryRename,sucRelabel,zRelabel] at binder'
    have val := makeUnary predecessor parser payload c (suc payload) (predecessorSuccessor payload) parsed
    have test := successorBranchElim parser (constantZero 1) step (suc z) payload ![c] parsed old
    have all := takeUnary F parsedPredecessor (suc z) c payload test val
    let inside := rawCons b c
    let target := unary (typedContextGuard TV) (suc z) inside
    apply programCases consCode ![b,payload] target
    intro γ k Ξ code stay prep
    rw [binaryInputsRename] at prep
    have oldParser := renameInto (show G B Δ parser (suc payload) ![c] from parsed) k Ξ stay
    simp only [programRename,unaryInputsRename,sucRelabel] at oldParser
    have ext := extendedParser (b.relabel k) (c.relabel k) (payload.relabel k) code oldParser prep
    have values := renameInto all k Ξ stay
    simp only [unaryRename,sucRelabel,zRelabel] at values
    have hd := renameInto binder' k Ξ stay
    simp only [unaryRename,sucRelabel,zRelabel] at hd
    have accepted := foldPush TV (b.relabel k) (payload.relabel k) code hd values prep
    let source := rawCons (b.relabel k) (c.relabel k)
    have raw := makeUnary predecessor parser code source (suc code) (predecessorSuccessor code) ext
    have check := makeUnary F parsedPredecessor (suc z) source code accepted raw
    simp only [target,unaryRename,sucRelabel,zRelabel,inside,rawConsRename]
    exact successorBranchIntro parser (constantZero 1) step (suc z) code ![source] ext check

#print axioms exact_TypedContextGuardPush

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedContextProofV1
