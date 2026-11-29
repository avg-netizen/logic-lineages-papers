module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectApplyTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneOptionApplicationOpenV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackImageApplicationProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFilteredLeastProofV1

/-! Frozen target SHA-256 6989cf28f227df6547be5c30b30526dd8ba46251d3c633f1f96b587daee1f4e6. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectApplyProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (programCases programCompositionCases)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue outputTransport programRename successorValue valueUnique zeroSuccessorCases)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchWitnessSyntaxProof (binaryRename)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (exact_OpenLeastOnWindow)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalSparseApplicationFrontend (applicationGuard)
open Paper16AccessibilityMilestoneBetaInstanceTransportFilteredLeastProofV1 (exact_FilteredLeastProjection)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectChainTargetsV1 (selectApply checkSelectApply)
open Paper16AccessibilityMilestoneOptionApplicationOpenV2 (exact_OptionApplicationOfAccepted)
open Paper16AccessibilityMilestoneOptionApplicationV2 (candidateAddress optionApplicationOf)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackImageApplicationProofV2 (exact_ImageApplicationCanonicalIntro)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk)
open Paper16AccessibilityMilestoneWrappedJoinedSelectApplyTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem fromSuccessor (p : Program 2) (f a out : OTerm α)
    (graph : G B Γ (.composition .succ (fun _ : Fin 1 => p)) (suc out) ![f,a]) :
    G B Γ p out ![f,a] := by
  apply programCompositionCases .succ (fun _ : Fin 1 => p) (suc out) ![f,a] _ graph
  intro β j values Δ _ read picked
  have expected := successorValue values (body := B) (Gamma := Δ)
  rw [sucRelabel] at read
  have same := valueUnique (.succ : Program 1) (suc (out.relabel j)) (suc (values 0))
    values read expected
  rw [programRename]
  exact outputTransport p (values 0) (out.relabel j) (fun i => (![f,a] i).relabel j)
    (same.map (fun h => cancelSuc (ID1Completion.InternalTagArithmeticSupportProof.symm h))) (picked 0)

theorem exact_SelectCandidateFromApplication : SelectCandidateFromApplication := by
  intro i L B α Γ f a out accepted
  let p := candidateAddress L
  let guard : Program 2 := .composition (applicationGuard i L) ![.projection 0,.projection 1,p]
  let positive : Program 2 := .composition .succ (fun _ : Fin 1 => p)
  let xs : Fin 2 → OTerm α := ![f,a]
  let goal := programGraph p out xs
  have option : G B Γ (optionApplicationOf i L) (suc out) xs :=
    exact_OptionApplicationOfAccepted i L f a out accepted
  apply programCases guard xs goal
  intro β j Δ bit keep tested
  let f' := f.relabel j
  let a' := a.relabel j
  let out' := out.relabel j
  let tape : Fin 2 → OTerm β := ![f',a']
  have checked : G B Δ guard bit tape := by
    simpa only [xs,tape,f',a',binaryRename] using tested
  have result : G B Δ (optionApplicationOf i L) (suc out') tape := by
    simpa only [xs,tape,out',f',a',programRename,binaryRename,sucRelabel] using renameInto option j Δ keep
  have derivable : G B Δ p out' tape := by
    apply zeroSuccessorCases Δ bit (programGraph p out' tape)
    · let Ξ := eqn bit z :: Δ
      have bitZero : G B Ξ guard z tape := outputTransport guard bit z tape hyp (wk checked)
      have zero := zeroBranchElim guard (constantZero 2) positive (suc out') tape bitZero (wk result)
      obtain ⟨absurd⟩ := valueUnique (constantZero 2) (suc out') z tape zero (constantZeroValue tape)
      exact ⟨Derivation.explosion (sucNeZeroApply absurd)⟩
    · intro γ k Ξ pred keepΔ bitSuc
      let f'' := f'.relabel k
      let a'' := a'.relabel k
      let r'' := out'.relabel k
      let shifted : Fin 2 → OTerm γ := ![f'',a'']
      have control : G B Ξ guard (bit.relabel k) shifted := by
        simpa only [tape,shifted,f'',a'',programRename,binaryRename] using renameInto checked k Ξ keepΔ
      have nonzero := outputTransport guard (bit.relabel k) (suc pred) shifted bitSuc control
      have output : G B Ξ (optionApplicationOf i L) (suc r'') shifted := by
        simpa only [tape,shifted,r'',f'',a'',programRename,binaryRename,sucRelabel] using
          renameInto result k Ξ keepΔ
      have emitted := successorBranchElim guard (constantZero 2) positive (suc r'') pred shifted nonzero output
      simpa only [programRename,binaryRename,tape,shifted,r'',f'',a''] using fromSuccessor p f'' a'' r'' emitted
  simpa only [goal,xs,tape,programRename,binaryRename,f',a',out'] using derivable

theorem exact_SelectApplyAtAccepted : SelectApplyAtAccepted := by
  intro i L fn arg B α Γ xs f a out first second accepted
  have candidate := exact_SelectCandidateFromApplication i L B α Γ f a out accepted
  have emitted : G B Γ (selectApply L fn arg) out xs := by
    unfold selectApply
    apply compositionValue (candidateAddress L) ![fn,arg] out xs ![f,a] candidate
    exact fun slot => Fin.cases first (Fin.cases second (fun t => Fin.elim0 t)) slot
  refine ⟨emitted,?_⟩
  unfold checkSelectApply
  apply compositionValue (applicationGuard i L) ![fn,arg,selectApply L fn arg] (suc z) xs ![f,a,out] accepted
  exact fun slot => Fin.cases first (Fin.cases second (Fin.cases emitted (fun t => Fin.elim0 t))) slot

theorem exact_SelectApplyAtPhysicalLeast : SelectApplyAtPhysicalLeast := by
  intro s X base T V TV M cv tv codes C Q Base E L i reverse ends stable reports
    fn arg B α Γ xs ctx dom cod rawFn rawArg f a selected arrow raw qf qa out
    types context arrowGuard domGuard arrowListed domListed parent parentLeast fLeast aLeast fnRead argRead
  let project := exact_FilteredLeastProjection C Base s B α Γ
  have rawLeast := project ctx cod raw selected parentLeast
  have selectedQ := exact_OpenLeastOnWindow C (recursiveTypedMemo Base) s Q ends ctx cod raw selected rawLeast parent
  obtain ⟨_,_,_,_,app⟩ := exact_ImageApplicationCanonicalIntro s X base T V TV M cv tv codes
    reverse ends stable reports B α Γ ctx dom cod rawFn rawArg f a selected
    types context arrowGuard domGuard arrowListed domListed selectedQ parentLeast
    (project ctx arrow rawFn f fLeast) (project ctx dom rawArg a aLeast)
  exact exact_SelectApplyAtAccepted i L fn arg B α Γ xs qf qa out fnRead argRead app

#print axioms exact_SelectCandidateFromApplication
#print axioms exact_SelectApplyAtAccepted
#print axioms exact_SelectApplyAtPhysicalLeast

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectApplyProofV1
