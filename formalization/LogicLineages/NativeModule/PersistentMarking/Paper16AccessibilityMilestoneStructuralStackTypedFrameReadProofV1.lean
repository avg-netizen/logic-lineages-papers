module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameReadTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameProofV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

/-! Open frame parse and the exact accepted source trace.
Frozen target SHA-256 `7cb6a10d1f6bbd372074a2ac0c183dfab7f74cc6ada447f790a95ed6b712db4b`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameReadProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover programCases)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue successorValue outputTransport programRename)
open ID1Completion.InternalEqualityTest (equalityTest predecessor)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalChosenAuxMeasureCombine (callOne)
open NumberedWindowInternalCoverAuxApplicationsTargets (binary)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1
  (frameTerm frameSource frameDestination frameContents)
open Paper16AccessibilityMilestoneStructuralStackFrameProofV2 (exact_StackFrameReads)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2
open Paper16AccessibilityMilestoneStructuralStackTypedFrameReadTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem frameRename {β : Type} (src dst bare : OTerm α) (j : α → β) :
    (frameTerm src dst bare).relabel j = frameTerm (src.relabel j) (dst.relabel j) (bare.relabel j) := by
  simp only [frameTerm,rawConsRename,zRelabel]

private theorem called {n : Nat} (P : Program 1) (Q : Program n) (out val : OTerm α)
    (xs : Fin n → OTerm α) (outer : G B Γ P out ![val]) (inner : G B Γ Q val xs) :
    G B Γ (callOne P Q) out xs := by
  apply compositionValue P (fun _ : Fin 1 => Q) out xs ![val] outer
  intro i
  obtain rfl := Fin.eq_zero i
  exact inner

private theorem readings {n : Nat} (p q : Program n) (x y : OTerm α) (xs : Fin n → OTerm α)
    (first : G B Γ p x xs) (second : G B Γ q y xs) :
    ∀ i, G B Γ ((![p,q] : Fin 2 → Program n) i) ((![x,y] : Fin 2 → OTerm α) i) xs := by
  intro i
  exact Fin.cases first (Fin.cases second (fun j => Fin.elim0 j)) i

private theorem withSource (scalar : Program 1) (src dst bare obtained : OTerm α)
    (folded : G B Γ (frameSourceFromEntries scalar) obtained ![bare,dst]) :
    G B Γ (checkedFrame scalar) (suc z) ![frameTerm src dst bare] ↔
      Nonempty (Derivation B Γ (eqn obtained (suc src))) := by
  let xs : Fin 1 → OTerm α := ![frameTerm src dst bare]
  obtain ⟨fieldS,fieldD,fieldE⟩ := exact_StackFrameReads B α Γ src dst bare
  let left := binary (frameSourceFromEntries scalar) frameContents frameDestination
  let right := applyUnary .succ frameSource
  have actual : G B Γ left obtained xs :=
    compositionValue (frameSourceFromEntries scalar) ![frameContents,frameDestination] obtained xs
      ![bare,dst] folded (readings frameContents frameDestination bare dst xs fieldE fieldD)
  have source : G B Γ right (suc src) xs :=
    called .succ frameSource (suc src) src xs (successorValue ![src]) fieldS
  have reports := readings left right obtained (suc src) xs actual source
  exact ⟨fun h => equalityOfAcceptance obtained (suc src)
      (compositionRecover equalityTest ![left,right] (suc z) xs ![obtained,suc src] h reports),
    fun h => compositionValue equalityTest ![left,right] (suc z) xs ![obtained,suc src]
      (equalityOfEqual obtained (suc src) h) reports⟩

private theorem parserRoute (bare dst out : OTerm α)
    (found : G B Γ parser out ![bare]) : G B Γ frameParser out ![bare,dst] := by
  let xs : Fin 2 → OTerm α := ![bare,dst]
  exact called parser (.projection 0) out bare xs found (projectionValue 0 xs)

private theorem openedFold (scalar : Program 1) (bare dst scratch result : OTerm α)
    (parsed : G B Γ parser (suc scratch) ![bare]) :
    G B Γ (frameSourceFromEntries scalar) result ![bare,dst] ↔
      G B Γ (typedFrameFold scalar) result ![scratch,dst] := by
  let xs : Fin 2 → OTerm α := ![bare,dst]
  let payload := callOne predecessor frameParser
  let folded : Program 2 := .composition (typedFrameFold scalar) ![payload,.projection 1]
  have known := parserRoute bare dst (suc scratch) parsed
  have unpacked : G B Γ payload scratch xs :=
    called predecessor frameParser scratch (suc scratch) xs (predecessorSuccessor scratch) known
  have routes := readings payload (.projection 1) scratch dst xs unpacked (projectionValue 1 xs)
  exact ⟨fun h => compositionRecover (typedFrameFold scalar) ![payload,.projection 1]
      result xs ![scratch,dst] (successorBranchElim frameParser (constantZero 2) folded result scratch xs known h) routes,
    fun h => successorBranchIntro frameParser (constantZero 2) folded result scratch xs known
      (compositionValue (typedFrameFold scalar) ![payload,.projection 1] result xs ![scratch,dst] h routes)⟩

theorem exact_CheckedFrameAtParse : CheckedFrameAtParse := by
  intro scalar B α Γ src dst bare scratch parsed
  constructor
  · intro held
    apply programCases (frameSourceFromEntries scalar) ![bare,dst]
      (programGraph (typedFrameFold scalar) (suc src) ![scratch,dst])
    intro β j Δ result keep found
    rw [binaryInputsRename] at found
    have frame := renameInto held j Δ keep
    simp only [programRename,unaryInputsRename,frameRename,sucRelabel,zRelabel] at frame
    have read := renameInto parsed j Δ keep
    simp only [programRename,unaryInputsRename,sucRelabel] at read
    let src' := src.relabel j
    let dst' := dst.relabel j
    let bare' := bare.relabel j
    let scratch' := scratch.relabel j
    have exactSource := (withSource scalar src' dst' bare' result found).mp frame
    have scanned := (openedFold scalar bare' dst' scratch' result read).mp found
    simp only [programRename,binaryInputsRename,sucRelabel]
    exact outputTransport (typedFrameFold scalar) result (suc src') ![scratch',dst'] exactSource scanned
  · intro fold
    have computed := (openedFold scalar bare dst scratch (suc src) parsed).mpr fold
    exact (withSource scalar src dst bare (suc src) computed).mpr ⟨refl _⟩

theorem exact_CheckedFrameParserCases : CheckedFrameParserCases := by
  intro scalar B α Γ src dst bare goal held use
  apply optionGraphCases parser ![bare] goal
  · intro β j Δ keep failed
    rw [unaryInputsRename] at failed
    let dst' := dst.relabel j
    let bare' := bare.relabel j
    let xs : Fin 2 → OTerm β := ![bare',dst']
    let good : Program 2 := .composition (typedFrameFold scalar)
      ![callOne predecessor frameParser,.projection 1]
    have wrong : G B Δ (frameSourceFromEntries scalar) z xs :=
      zeroBranchIntro frameParser (constantZero 2) good z xs
        (parserRoute bare' dst' z failed) (constantZeroValue xs)
    have frame := renameInto held j Δ keep
    simp only [programRename,unaryInputsRename,frameRename,sucRelabel,zRelabel] at frame
    obtain ⟨conflict⟩ := (withSource scalar (src.relabel j) dst' bare' z wrong).mp frame
    exact ⟨Derivation.explosion (sucNeZeroApply (symm conflict))⟩
  · intro β j Δ scratch keep found
    rw [unaryInputsRename] at found
    have frame := renameInto held j Δ keep
    simp only [programRename,unaryInputsRename,frameRename,sucRelabel,zRelabel] at frame
    exact use β j Δ scratch keep found
      ((exact_CheckedFrameAtParse scalar B β Δ (src.relabel j) (dst.relabel j) (bare.relabel j) scratch found).mp frame)

#print axioms exact_CheckedFrameAtParse
#print axioms exact_CheckedFrameParserCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameReadProofV1

