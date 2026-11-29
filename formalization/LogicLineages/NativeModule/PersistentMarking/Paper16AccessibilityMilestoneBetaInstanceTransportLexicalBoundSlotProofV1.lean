module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundSlotTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAtomicRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalFixedRequirementProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedLambdaBodyProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundSlotProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalApplicationStepPeelSupportProof (andIntro andLeft)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalPairing (pairing)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof
  (binaryInputsRename tripleInputsRename parserRename)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNamedLeavesOpenDataProof (namedRename)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1 (requirementEntry)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsProofV1
  (exact_LexicalRequirementsNil exact_LexicalRequirementsCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1 (lexicalWindowReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAtomicRowsProofV1 (exact_OpenLexicalBoundRequirement)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalFixedRequirementProofV1 (exact_OpenLexicalFixedRequirement)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedLambdaBodyProofV1 (exact_LexicalStaticTermRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundSlotTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem atSingleton (ty index : OTerm α) (goal : Formula α)
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (entry need : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (requirementEntry entry (index.relabel j) (ty.relabel j)) →
      D B Δ (consGraph need entry z) →
      D B Δ (goal.relabel j)) :
    D B Γ goal := by
  apply programCases pairing ![index,ty] goal
  intro β j Δ entry keep chosen
  rw [binaryInputsRename] at chosen
  apply programCases consCode ![entry,z] (goal.relabel j)
  intro γ k Θ list stay contents
  simp only [binaryInputsRename,zRelabel] at contents
  let n := k ∘ j
  let i := index.relabel n
  let t := ty.relabel n
  let e := entry.relabel k
  have remains : ∀ f ∈ Γ, f.relabel n ∈ Θ := by
    intro f mem
    simpa only [n,formulaRelabelComposition] using stay _ (keep f mem)
  have actual := renameInto chosen k Θ stay
  simp only [programRename,binaryInputsRename,Term.relabel_relabel] at actual
  have pair : D B Θ (requirementEntry e i t) := by
    have tape : (Fin.cons i (Fin.cons t Fin.elim0) : Fin 2 → OTerm γ) = ![i,t] := by
      funext u
      exact Fin.cases rfl (Fin.cases rfl (fun q => Fin.elim0 q)) u
    change D B Θ (programGraph pairing e (Fin.cons i (Fin.cons t Fin.elim0)))
    rw [tape]
    exact actual
  have cell : D B Θ (consGraph list e z) := by
    have tape : (Fin.cons e (Fin.cons z Fin.elim0) : Fin 2 → OTerm γ) = ![e,z] := by
      funext u
      exact Fin.cases rfl (Fin.cases rfl (fun q => Fin.elim0 q)) u
    change D B Θ (programGraph consCode list (Fin.cons e (Fin.cons z Fin.elim0)))
    rw [tape]
    exact contents
  rw [formulaRelabelComposition]
  exact use γ n Θ e list remains pair cell

set_option maxHeartbeats 740000 in
theorem exact_OpenLexicalBoundSlot : OpenLexicalBoundSlot := by
  intro F V Ann Adm AnnArgs DeclArgs B α Γ ctx ty index parsed Req stat parse
  let raw := namedTerm 1 ty index
  let typed := lexicalWindowReport V Ann Adm Req ctx raw ty
  let slot := programGraph slotCheck (suc z) ![index,ctx,ty]
  have onRow (goal : Formula α)
      (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)),
        (∀ f ∈ Γ, f.relabel j ∈ Δ) →
        (D B Δ (typed.relabel j) ↔ D B Δ (slot.relabel j)) →
        D B Δ (goal.relabel j)) : D B Γ goal := by
    apply atSingleton ty index goal
    intro β j Δ entry need keep pair cell
    let c := ctx.relabel j
    let t := ty.relabel j
    let i := index.relabel j
    let r := namedTerm 1 t i
    have a := exact_LexicalStaticTermRename V Ann Adm raw ty j keep stat
    simp only [raw,namedRename] at a
    have p := renameInto parse j Δ keep
    simp only [parserRename,sucRelabel] at p
    have req := exact_OpenLexicalBoundRequirement F Ann AnnArgs DeclArgs B β Δ t i entry need pair cell
    have selected := exact_OpenLexicalFixedRequirement V Ann Adm Req B β Δ c r t (parsed.relabel j) need a p req
    have route := exact_LexicalRequirementsCons B β Δ entry need z i t c cell pair
    have row := selected.trans (route.trans
      ⟨andLeft,fun result => andIntro result (exact_LexicalRequirementsNil B β Δ c)⟩)
    apply use β j Δ keep
    have movedTyped : typed.relabel j = lexicalWindowReport V Ann Adm Req c r t := by
      unfold typed lexicalWindowReport
      rw [graph2Rename,sucRelabel]
      simp only [raw,namedRename,c,r,t,i]
    have movedSlot : slot.relabel j = programGraph slotCheck (suc z) ![i,c,t] := by
      simp only [slot,programRename,tripleInputsRename,sucRelabel,zRelabel,i,c,t]
    rw [movedTyped,movedSlot]
    exact row
  exact ⟨fun h => onRow slot (fun β j Δ keep law => law.mp (renameInto h j Δ keep)),
    fun h => onRow typed (fun β j Δ keep law => law.mpr (renameInto h j Δ keep))⟩

#print axioms exact_OpenLexicalBoundSlot

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundSlotProofV1
