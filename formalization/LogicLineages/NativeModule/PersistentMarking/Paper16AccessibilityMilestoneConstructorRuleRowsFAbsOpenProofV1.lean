module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (programCases programCompositionCases compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (programRename projectionValue)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem reportTarget (xs : Fin 3 → OTerm α) (f d c l bs es : OTerm α)
    (head : D B Γ (programGraph (frameSlot 0 0) f xs))
    (domain : D B Γ (programGraph fAbsDomain d xs))
    (codomain : D B Γ (programGraph fAbsCodomain c xs))
    (label : D B Γ (programGraph fAbsLabel l xs))
    (base : D B Γ (programGraph fAbsBase bs xs))
    (extras : D B Γ (programGraph fAbsExtras es xs)) :
    D B Γ (programGraph fAbsTarget (fAbsLambdaTerm f d c l bs es) xs) := by
  simp only [fAbsTarget,fAbsBody,fAbsLambdaTerm,packedBody]
  refine consOfGraph _ _ _ _ xs (literalGraph 2 xs) ?_
  refine consOfGraph _ _ _ _ xs domain ?_
  refine consOfGraph _ _ _ _ xs ?_ (constantZeroValue xs)
  refine consOfGraph _ _ _ _ xs (literalGraph 5 xs) ?_
  refine consOfGraph _ _ _ _ xs head ?_
  refine consOfGraph _ _ _ _ xs codomain ?_
  refine consOfGraph _ _ _ _ xs label ?_
  refine consOfGraph _ _ _ _ xs base ?_
  exact consOfGraph _ _ _ _ xs extras (constantZeroValue xs)

theorem exact_FAbsOpenLeaf : FAbsOpenLeaf := by
  intro leaves B α Γ q w r goal original use
  let xs : Fin 3 → OTerm α := ![q,w,r]
  have accepted : D B Γ (bit (leaves 5) xs ⊓ bit fAbsLiteral xs) := by
    apply conjunctionRecover (leaves 5) fAbsLiteral xs
    simpa only [fAbsFrontLeaf,if_pos rfl,if_true] using original
  let fields : Fin 6 → Program 3 := ![frameSlot 0 0,fAbsDomain,fAbsCodomain,fAbsLabel,fAbsBase,fAbsExtras]
  let collect : Program 6 := .projection 0
  apply programCases (.composition collect fields) xs goal
  intro β j Δ out keep returned
  rw [tripleInputsRename] at returned
  apply programCompositionCases collect fields out ![q.relabel j,w.relabel j,r.relabel j]
    (goal.relabel j) returned
  intro γ k ys Θ stay _ value
  let m := k ∘ j
  let q' := q.relabel m
  let w' := w.relabel m
  let r' := r.relabel m
  let fs : Fin 3 → OTerm γ := ![q',w',r']
  let f := ys 0
  let d := ys 1
  let c := ys 2
  let l := ys 3
  let bs := ys 4
  let es := ys 5
  have preserve (φ : Formula α) (mem : φ ∈ Γ) : φ.relabel m ∈ Θ := by
    simpa only [m,formulaRelabelComposition] using stay _ (keep φ mem)
  have pieces (i : Fin 6) : D B Θ (programGraph (fields i) (ys i) fs) := by
    simpa only [fs,q',w',r',m,tripleInputsRename,Term.relabel_relabel] using value i
  have head : D B Θ (programGraph (frameSlot 0 0) f fs) := pieces 0
  have domain : D B Θ (programGraph fAbsDomain d fs) := pieces 1
  have codomain : D B Θ (programGraph fAbsCodomain c fs) := pieces 2
  have label : D B Θ (programGraph fAbsLabel l fs) := pieces 3
  have base : D B Θ (programGraph fAbsBase bs fs) := pieces 4
  have extras : D B Θ (programGraph fAbsExtras es fs) := pieces 5
  let target := fAbsLambdaTerm f d c l bs es
  have targetReport : D B Θ (programGraph fAbsTarget target fs) :=
    reportTarget fs f d c l bs es head domain codomain label base extras
  have old := renameInto (andL accepted) m Θ preserve
  simp only [bit,programRename,tripleInputsRename,sucRelabel,zRelabel,xs] at old
  have literal := renameInto (andR accepted) m Θ preserve
  simp only [bit,programRename,tripleInputsRename,sucRelabel,zRelabel,xs] at literal
  unfold fAbsLiteral at literal
  have checks := conjunctionRecover _ _ fs literal
  have arrow := conjunctionRecover _ _ fs (andR checks)
  have finite := conjunctionRecover _ _ fs (andR arrow)
  have after := conjunctionRecover _ _ fs (andR finite)
  have equality : D B Θ (programGraph equalityTest (suc z) ![target,r']) := by
    apply compositionRecover equalityTest ![fAbsTarget,.projection 2] (suc z) fs
      ![target,r'] (andR after)
    intro i
    exact Fin.cases targetReport (Fin.cases (projectionValue 2 fs) (fun e => Fin.elim0 e)) i
  obtain ⟨same⟩ := equalityOfAcceptance target r' equality
  have reported : FAbsLiteralReports B Θ q' w' r' f d c l bs es :=
    ⟨andL checks,andL arrow,andL finite,andL after,head,domain,codomain,label,base,extras,⟨symm same⟩⟩
  rw [formulaRelabelComposition]
  exact use γ m Θ f d c l bs es preserve old reported

#print axioms exact_FAbsOpenLeaf

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenProofV1
