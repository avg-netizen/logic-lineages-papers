module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaIdentityTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLexicalShapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnMembersProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnObserverProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Frozen targets SHA-256 `bc986e4e85b7f1bbaeab5fd0ae284551b32b91a3530848a4b2bd4301ce22dfef`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaIdentityProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue conjunctionAccept)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (compositionValue valueUnique outputTransport successorValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm sucNeZeroApply cancelSuc)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverLambdaLexicalShapeProof (actualLambdaLexicalShape)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralAuxProfileObserversProof
  (exact_OpenUnaryObserverIntro exact_OpenUnaryObserverElim)
open NumberedWindowInternalLiteralBetaLeafProof (rawLambdaShape)
open NumberedWindowInternalLiteralLeastOnMembersProof (leastOnRename)
open NumberedWindowInternalLiteralLeastOnObserverProof (exact_OpenLiteralSelectedObserverOn)
open NumberedWindowInternalSparsePathEnvelope (applyUnary field nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename inputsRename packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneSharedExchangeLambdaAtomTargetsV2
open Paper16AccessibilityMilestoneSharedExchangeLambdaIdentityTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_LambdaAtomLiteralShape : LambdaAtomLiteralShape := by
  intro atom B α Γ bind fields size
  let raw := rawCons (numeral atom.tag) (packedBody fields)
  let parent := lambdaTerm bind raw
  let test := nodeGood (literal 1 atom.tag) atom.arity
  let report := actualLambdaLexicalShape (body := B) (Γ := Γ) bind raw
  have child : D B Γ (unary test (suc z) raw) := by
    have anchor : D B Γ (unary (literal 1 atom.tag) (numeral atom.tag) raw) :=
      literalGraph atom.tag ![raw]
    simpa only [test,size] using (packedNode (literal 1 atom.tag) (numeral atom.tag) fields anchor).1
  have accepted : D B Γ (unary (applyUnary test (field 1)) (suc z) parent) := by
    apply compositionValue test (fun _ : Fin 1 => field 1) (suc z) ![parent] ![raw] child
    intro i
    obtain rfl := Fin.eq_zero i
    exact report.childRead
  exact conjunctionAccept rawLambdaShape (applyUnary test (field 1)) ![parent] report.lambdaYes accepted

private theorem identityFromStamp (atom : AtomicBody) (x v : OTerm α)
    (held : Nonempty (Derivation B Γ (unary (lambdaAtomStamp atom) (suc x) v))) :
    Nonempty (Derivation B Γ (eqn v x)) := by
  apply optionGraphCases (lambdaAtomShape atom) ![v] (eqn v x)
  · intro β j Δ keep rejected
    rw [eqnRelabel]
    rw [inputsRename] at rejected
    have record := renameInto held j Δ keep
    simp only [unaryRename,sucRelabel] at record
    have impossible := zeroBranchElim (lambdaAtomShape atom) (constantZero 1) .succ
      (suc (x.relabel j)) ![v.relabel j] rejected record
    exact (valueUnique (constantZero 1) (suc (x.relabel j)) z ![v.relabel j]
      impossible (constantZeroValue ![v.relabel j])).map (fun bad => Derivation.explosion (sucNeZeroApply bad))
  · intro β j Δ count keep checked
    rw [eqnRelabel]
    rw [inputsRename] at checked
    have record := renameInto held j Δ keep
    simp only [unaryRename,sucRelabel] at record
    have next := successorBranchElim (lambdaAtomShape atom) (constantZero 1) .succ (suc (x.relabel j)) count
      ![v.relabel j] checked record
    exact (valueUnique .succ (suc (x.relabel j)) (suc (v.relabel j)) ![v.relabel j]
      next (successorValue ![v.relabel j])).map (fun same => symm (cancelSuc same))

theorem exact_OpenSelectedLambdaAtomIdentity : OpenSelectedLambdaAtomIdentity := by
  intro C E s atom B α Γ ctx ty raw result stable shape selected
  have source : Nonempty (Derivation B Γ (unary (lambdaAtomStamp atom) (suc raw) raw)) :=
    successorBranchIntro (lambdaAtomShape atom) (constantZero 1) .succ (suc raw) z ![raw] shape (successorValue ![raw])
  have stamp := exact_OpenLiteralSelectedObserverOn C E s (lambdaAtomObserver atom) stable ctx ty raw result (suc raw)
    selected (exact_OpenUnaryObserverIntro (lambdaAtomStamp atom) ctx ty raw (suc raw) source)
  exact identityFromStamp atom raw result (exact_OpenUnaryObserverElim (lambdaAtomStamp atom) ctx ty result (suc raw) stamp)

theorem exact_OpenLambdaAtomClassIdentity : OpenLambdaAtomClassIdentity := by
  intro C E s atom B α Γ ctx ty seed selected stable shape least
  let stamp := lambdaAtomStamp atom
  let O := lambdaAtomObserver atom
  have selectedStamp : D B Γ (unary stamp (suc selected) selected) :=
    successorBranchIntro (lambdaAtomShape atom) (constantZero 1) .succ (suc selected) z
      ![selected] shape (successorValue ![selected])
  apply programCases stamp ![seed] (eqn seed selected)
  intro β j Δ value keep seedStamp
  rw [eqnRelabel]
  rw [inputsRename] at seedStamp
  let c := ctx.relabel j
  let t := ty.relabel j
  let a := seed.relabel j
  let b := selected.relabel j
  have selectedHere := renameInto selectedStamp j Δ keep
  simp only [unaryRename,sucRelabel] at selectedHere
  have leastHere := renameInto least j Δ keep
  rw [leastOnRename] at leastHere
  have copy := exact_OpenLiteralSelectedObserverOn C E s O stable c t a b value leastHere
    (exact_OpenUnaryObserverIntro stamp c t a value seedStamp)
  have atSelected := exact_OpenUnaryObserverElim stamp c t b value copy
  have hits := valueUnique stamp value (suc b) ![b] atSelected selectedHere
  exact identityFromStamp atom b a (outputTransport stamp value (suc b) ![a] hits seedStamp)

#print axioms exact_LambdaAtomLiteralShape
#print axioms exact_OpenSelectedLambdaAtomIdentity
#print axioms exact_OpenLambdaAtomClassIdentity

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaIdentityProofV1
