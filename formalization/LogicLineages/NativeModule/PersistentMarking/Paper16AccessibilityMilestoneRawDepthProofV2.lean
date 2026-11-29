module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthTargetsV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanProof

/-! Internal zero/totality laws for the explicit raw-coordinate depth program.
The target was frozen at SHA-256
`35810a11d1519a9504d118be9383f8d923836ffdfaed309cee0953647330fbb7`.
Every witness below is eliminated inside the original arithmetic derivation. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open ID1Completion.InternalCalculus
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue programRename emptyRename)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanProof (lessOfAcceptance)
open ID1Completion.InternalLessThanSupportProof (acceptOfLess)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl trans symm sucNeZero addSucc)
open ID1Completion.InternalOriginalOrderProof (renameInto orderCases)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalAdditionLawsProof (add)
open ID1Completion.InternalSourceInversionSupportProof (consTermRename)
open ID1Completion.SourcePresentation (sourceBody)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (depthAt)
open Paper16AccessibilityMilestoneRawDepthTargetsV2

private theorem coordinates {body : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (n q r : OTerm α) (hr : Nonempty (Derivation body Γ (programGraph rawLeast r ![q]))) :
    ∀ i : Fin 2, Nonempty (Derivation body Γ
      (programGraph ((![rawCoordinate, .projection 0] : Fin 2 → Program 2) i)
        ((![r, n] : Fin 2 → OTerm α) i) ![n, q])) := by
  intro i
  refine Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k)) i
  · exact compositionValue rawLeast (fun _ : Fin 1 => .projection 1) r ![n, q] ![q]
      hr (fun _ => projectionValue 1 ![n, q])
  · exact projectionValue 0 ![n, q]

theorem exact_RawDepthZero : RawDepthZero := by
  intro body α Γ q hit
  apply programCases rawLeast ![q] ⊥
  intro β j Δ r hj hr
  have copied := renameInto hit j Δ hj
  simp only [rawDepthAt, programRename, consTermRename, sucRelabel, zRelabel,
    emptyRename] at copied
  have accepted := compositionRecover ltTest ![rawCoordinate, .projection 0] (suc z)
    ![z, q.relabel j] ![r, z] copied (coordinates z (q.relabel j) r hr)
  have smaller := lessOfAcceptance r z accepted
  apply orderCases Δ r z ⊥ smaller
  intro γ k Ω w _ ⟨he⟩
  change Derivation body Ω (eqn (add (r.relabel k) (suc w)) z) at he
  exact ⟨Derivation.implicationElimination (sucNeZero (add (r.relabel k) w))
    (trans (symm (addSucc (r.relabel k) w)) he)⟩

theorem exact_RawDepthTotal : RawDepthTotal := by
  intro body α Γ q goal next
  apply programCases rawLeast ![q] goal
  intro β j Δ r hj hr
  have smaller := acceptOfLess r (suc r) ⟨equalToNext (refl r)⟩
  have depth : Nonempty (Derivation body Δ (rawDepthAt (suc r) (q.relabel j))) :=
    compositionValue ltTest ![rawCoordinate, .projection 0] (suc z)
      ![suc r, q.relabel j] ![r, suc r] smaller
      (coordinates (suc r) (q.relabel j) r hr)
  exact next β j Δ r hj depth

theorem exact_RawStackDepthRows : RawStackDepthRows := by
  intro S K W A P code c
  constructor
  · intro α Γ q hit
    apply exact_RawDepthZero (sourceBody A.presentation c) α Γ q
    simpa only [depthAt, code, rawDepthAt] using hit
  · intro α Γ q goal _ next
    apply exact_RawDepthTotal (sourceBody A.presentation c) α Γ q goal
    intro β j Δ n hj hn
    apply next β j Δ n hj
    simpa only [depthAt, code, rawDepthAt] using hn

#print axioms exact_RawDepthZero
#print axioms exact_RawDepthTotal
#print axioms exact_RawStackDepthRows

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthProofV2
