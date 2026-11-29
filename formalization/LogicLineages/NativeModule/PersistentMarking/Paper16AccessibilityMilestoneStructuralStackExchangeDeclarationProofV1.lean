module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDeclarationTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! The same declaration graphs feed the original comparator at both physical tapes.
Frozen target SHA-256 `6e382f5b9e0dc2ee5272f8b600baa951f7a16539e3730a70dafa8679b4100e60`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDeclarationProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (programRename projectionValue compositionValue)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph binaryGraph)
open NumberedWindowInternalAuxExchangeMemoStepTargets (unaryAfter binaryAfter)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename quadInputsRename)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (oneRename)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (sourceField targetField)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeFieldLinksTargetsV1 (comparedDeclaration)
open Paper16AccessibilityMilestoneStructuralStackExchangeDeclarationTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem onInput (Dec : Program 1) (i : Fin 2) (xs : Fin 2 → OTerm α) (o : OTerm α)
    (held : G B Γ Dec o ![xs i]) :
    G B Γ (.composition Dec (fun _ : Fin 1 => .projection i)) o xs := by
  apply compositionValue Dec (fun _ : Fin 1 => .projection i) o xs ![xs i] held
  intro j
  obtain rfl := Fin.eq_zero j
  exact projectionValue i xs

private theorem comparedOnTapes (Dec : Program 1) (xs : Fin 4 → OTerm α) (a b d e : OTerm α)
    (left : G B Γ (sourceField 0) a xs) (right : G B Γ (targetField 0) b xs)
    (lv : G B Γ Dec d ![a]) (rv : G B Γ Dec e ![b]) :
    (G B Γ (binaryAfter equalityTest (unaryAfter Dec (sourceField 0)) (unaryAfter Dec (targetField 0)))
      (suc z) xs ↔ G B Γ (comparedDeclaration Dec) (suc z) ![a,b]) := by
  let l := unaryAfter Dec (sourceField 0)
  let r := unaryAfter Dec (targetField 0)
  let p : Program 2 := .composition Dec (fun _ : Fin 1 => .projection 0)
  let q : Program 2 := .composition Dec (fun _ : Fin 1 => .projection 1)
  have ld := unaryGraph Dec (sourceField 0) d a xs lv left
  have rd := unaryGraph Dec (targetField 0) e b xs rv right
  have atA := onInput Dec 0 ![a,b] d lv
  have atB := onInput Dec 1 ![a,b] e rv
  let tape : Fin 2 → OTerm α := ![d,e]
  have one (i : Fin 2) : G B Γ ((![l,r] : Fin 2 → Program 4) i) (tape i) xs :=
    Fin.cases ld (Fin.cases rd (fun k => Fin.elim0 k)) i
  have two (i : Fin 2) : G B Γ ((![p,q] : Fin 2 → Program 2) i) (tape i) ![a,b] :=
    Fin.cases atA (Fin.cases atB (fun k => Fin.elim0 k)) i
  exact ⟨fun held => compositionValue equalityTest ![p,q] (suc z) ![a,b] tape
      (compositionRecover equalityTest ![l,r] (suc z) xs tape held one) two,
    fun held => compositionValue equalityTest ![l,r] (suc z) xs tape
      (compositionRecover equalityTest ![p,q] (suc z) ![a,b] tape held two) one⟩

private theorem declarationPair (Dec : Program 1) (a b : OTerm α) (goal : Formula α)
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (d e : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      G B Δ Dec d ![a.relabel j] → G B Δ Dec e ![b.relabel j] →
      D B Δ (goal.relabel j)) :
    D B Γ goal := by
  apply programCases Dec ![a] goal
  intro β j Δ d keep left
  simp only [oneRename] at left
  apply programCases Dec ![b.relabel j] (goal.relabel j)
  intro γ k Ω e stay right
  let m := k ∘ j
  have retain (p : Formula α) (hp : p ∈ Γ) : p.relabel m ∈ Ω := by
    rw [show m = k ∘ j from rfl,← formulaRelabelComposition]
    exact stay _ (keep p hp)
  have old := renameInto left k Ω stay
  simp only [programRename,oneRename,Term.relabel_relabel] at old
  simp only [oneRename,Term.relabel_relabel] at right
  rw [formulaRelabelComposition]
  exact use γ m Ω (d.relabel k) e retain old right

theorem exact_ExchangeDeclarationReport : ExchangeDeclarationReport := by
  intro Dec B α Γ xs a b left right
  let stage := binaryAfter equalityTest (unaryAfter Dec (sourceField 0)) (unaryAfter Dec (targetField 0))
  let pair := comparedDeclaration Dec
  let query := programGraph stage (suc z) xs
  let report := programGraph pair (suc z) ![a,b]
  have openBoth (goal : Formula α) (cont : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      (D B Δ (query.relabel j) ↔ D B Δ (report.relabel j)) →
      D B Δ (goal.relabel j)) : D B Γ goal := by
    apply declarationPair Dec a b goal
    intro β j Δ d e keep lv rv
    have la := renameInto left j Δ keep
    have ra := renameInto right j Δ keep
    simp only [programRename] at la ra
    apply cont β j Δ keep
    simpa only [query,report,programRename,binaryInputsRename,sucRelabel,zRelabel] using
      comparedOnTapes Dec (fun i => (xs i).relabel j) (a.relabel j) (b.relabel j) d e la ra lv rv
  constructor
  · intro held
    exact openBoth report (fun β j Δ keep relation => relation.mp (renameInto held j Δ keep))
  · intro held
    exact openBoth query (fun β j Δ keep relation => relation.mpr (renameInto held j Δ keep))

#print axioms exact_ExchangeDeclarationReport

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDeclarationProofV1
