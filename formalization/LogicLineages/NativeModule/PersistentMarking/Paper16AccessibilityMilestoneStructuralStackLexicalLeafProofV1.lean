module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof

/-! Open execution at the frozen bound front SHA-256
`6f6aeebd3ab47b7b1857af8863630e3b9625395cd91ac9b37cf90d6090c95699`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalLeafProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue conjunctionAccept conjunctionRecover)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept normalizeReject)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue successorValue outputTransport valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc congSuc symm sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open NumberedWindowInternalCoverLexicalBoundWindowTargets (lexicalGuard)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalCoverTypeLeafIntrinsicTargets (onRaw)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm exact_OpenBoundRead)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePathEnvelope (applyUnary field)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary takeUnary)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G seedInput)
open Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (contextParsed variableGuard variableResult)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (addOne byCases)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem readInput (p : Program 1) (i : Fin 2) (out : OTerm α) (tape : Fin 2 → OTerm α) :
    G B Γ (seedInput p i) out tape ↔ G B Γ p out ![tape i] := by
  have selected : ∀ j : Fin 1, G B Γ (.projection i) ((![tape i] : Fin 1 → OTerm α) j) tape := by
    intro j
    obtain rfl := Fin.eq_zero j
    exact projectionValue i tape
  exact ⟨fun held => compositionRecover p (fun _ : Fin 1 => .projection i) out tape ![tape i] held selected,
    fun wire => compositionValue p (fun _ : Fin 1 => .projection i) out tape ![tape i] wire selected⟩

private theorem positiveGuard (p yes : Program 2) (out : OTerm α) (tape : Fin 2 → OTerm α)
    (held : G B Γ (branch (normalize p) (constantZero 2) yes) (suc out) tape) :
    G B Γ p (suc z) tape := by
  let f := programGraph p (suc z) tape
  apply byCases f
  · exact ⟨Derivation.hypothesis List.mem_cons_self⟩
  · have bad : Nonempty (Derivation B (f.not :: Γ) f.not) := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have rejected := normalizeReject p tape bad
    have impossible := zeroBranchElim (normalize p) (constantZero 2) yes (suc out) tape rejected (addOne f.not held)
    have eq := valueUnique (constantZero 2) (suc out) z tape impossible (constantZeroValue tape)
    exact eq.map (fun next => Derivation.explosion (sucNeZeroApply next))

theorem exact_OpenBoundFrontWindow : OpenBoundFrontWindow := by
  intro T base B α Γ ctx ty idx parsed out contextReport
  let raw := boundTerm ty idx
  let xs : Fin 2 → OTerm α := ![ctx,raw]
  let Gs := boundWindowChecks T
  let success := branch (normalize Gs) (constantZero 2) variableResult
  let atNode := onRaw (header 1 2)
  let fields := exact_OpenBoundRead (B := B) (Γ := Γ) ty idx
  have header : G B Γ atNode (suc z) xs := (readInput (header 1 2) 1 (suc z) xs).mpr fields.1
  have parsing : G B Γ contextParsed (suc parsed) xs :=
    (readInput parser 0 (suc parsed) xs).mpr contextReport
  have stored : G B Γ variableResult (suc ty) xs := by
    apply (readInput (applyUnary .succ (field 0)) 1 (suc ty) xs).mpr
    exact makeUnary .succ (field 0) (suc ty) raw ty (successorValue ![ty]) fields.2.1
  let coords : Fin 3 → Program 2 := ![onRaw (field 1),.projection 0,onRaw (field 0)]
  let values : Fin 3 → OTerm α := ![idx,ctx,ty]
  have lexical : ∀ i, G B Γ (coords i) (values i) xs := by
    intro i
    exact Fin.cases ((readInput (field 1) 1 idx xs).mpr fields.2.2)
      (Fin.cases (projectionValue 0 xs) (Fin.cases ((readInput (field 0) 1 ty xs).mpr fields.2.1)
        (fun j => Fin.elim0 j))) i
  let isType := applyUnary T (field 0)
  constructor
  · intro held
    have middle := successorBranchElim atNode base (boundWindowValue T) (suc out) z xs header held
    have selected := successorBranchElim contextParsed (constantZero 2) success (suc out) parsed xs parsing middle
    have checks := positiveGuard Gs variableResult out xs selected
    obtain ⟨both⟩ := conjunctionRecover (variableGuard T) lexicalGuard xs checks
    have chosenType := (readInput isType 1 (suc z) xs).mp ⟨Derivation.conjunctionLeft both⟩
    have chosenIndex := compositionRecover slotCheck coords (suc z) xs values
      ⟨Derivation.conjunctionRight both⟩ lexical
    have got := successorBranchElim (normalize Gs) (constantZero 2) variableResult
      (suc out) z xs (normalizeAccept Gs xs checks) selected
    exact ⟨takeUnary T (field 0) (suc z) raw ty chosenType fields.2.1,
      chosenIndex,(valueUnique variableResult (suc out) (suc ty) xs got stored).map cancelSuc⟩
  · rintro ⟨typed,index,eq⟩
    have choseType : G B Γ (variableGuard T) (suc z) xs :=
      (readInput isType 1 (suc z) xs).mpr (makeUnary T (field 0) (suc z) raw ty typed fields.2.1)
    have choseIndex : G B Γ lexicalGuard (suc z) xs :=
      compositionValue slotCheck coords (suc z) xs values index lexical
    have checks := conjunctionAccept (variableGuard T) lexicalGuard xs choseType choseIndex
    have actual := outputTransport variableResult (suc ty) (suc out) xs (eq.map (fun e => congSuc (symm e))) stored
    have emit := successorBranchIntro (normalize Gs) (constantZero 2) variableResult (suc out) z xs
      (normalizeAccept Gs xs checks) actual
    have selected := successorBranchIntro contextParsed (constantZero 2) success (suc out) parsed xs parsing emit
    exact successorBranchIntro atNode base (boundWindowValue T) (suc out) z xs header selected

#print axioms exact_OpenBoundFrontWindow

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalLeafProofV1
