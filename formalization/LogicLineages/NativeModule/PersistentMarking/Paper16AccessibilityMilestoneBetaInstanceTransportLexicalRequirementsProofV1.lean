module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover conjunctionAccept)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue outputTransport valueUnique programRename emptyRename)
open ID1Completion.InternalApplicationStepPeelSupportProof (andIntro andLeft andRight)
open ID1Completion.InternalApplicationCertificateConstructors (leftOf rightOf)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof
  (pairLeft pairRight unaryValue)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThanSupportProof (oneConstantValue)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalRawListRecursionProof (nilValue consValue consForward stepCases)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (consTermRename conjunctionRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private def chooseSlots : Fin 3 → Program 3 := ![leftOf (.projection 0),.projection 2,rightOf (.projection 0)]

private theorem slotInputs (entry previous ctx index ty : OTerm α)
    (joined : D B Γ (requirementEntry entry index ty)) :
    ∀ i : Fin 3, D B Γ (programGraph (chooseSlots i) (![index,ctx,ty] i) ![entry,previous,ctx]) := by
  let tape : Fin 3 → OTerm α := ![entry,previous,ctx]
  let P : Program 3 := .projection 0
  have readLeft := unaryValue ID1Completion.InternalUnpair.left P index entry tape
    (pairLeft entry index ty joined) (projectionValue 0 tape)
  have readRight := unaryValue ID1Completion.InternalUnpair.right P ty entry tape
    (pairRight entry index ty joined) (projectionValue 0 tape)
  intro i
  exact Fin.cases readLeft (Fin.cases (projectionValue 2 tape)
    (Fin.cases readRight (fun j => Fin.elim0 j))) i

private theorem slotAtEntry (entry previous ctx index ty : OTerm α)
    (joined : D B Γ (requirementEntry entry index ty)) :
    D B Γ (programGraph requirementSlot (suc z) ![entry,previous,ctx]) ↔
      D B Γ (programGraph slotCheck (suc z) ![index,ctx,ty]) := by
  let xs : Fin 3 → OTerm α := ![entry,previous,ctx]
  let ys : Fin 3 → OTerm α := ![index,ctx,ty]
  have reads := slotInputs entry previous ctx index ty joined
  exact ⟨fun p => compositionRecover slotCheck chooseSlots (suc z) xs ys p reads,
    fun p => compositionValue slotCheck chooseSlots (suc z) xs ys p reads⟩

theorem exact_LexicalRequirementsNil : LexicalRequirementsNil := by
  intro B α Γ ctx
  exact nilValue (constantOne 1) requirementStep (suc z) (Fin.cons ctx Fin.elim0)
    (oneConstantValue (Fin.cons ctx Fin.elim0))

private theorem consIntro (entry code tail index ty ctx : OTerm α)
    (cell : D B Γ (consGraph code entry tail))
    (coordinates : D B Γ (requirementEntry entry index ty))
    (head : D B Γ (programGraph slotCheck (suc z) ![index,ctx,ty]))
    (rest : D B Γ (requirementsHold tail ctx)) : D B Γ (requirementsHold code ctx) := by
  let tape : Fin 3 → OTerm α := ![entry,suc z,ctx]
  have atHead := (slotAtEntry entry (suc z) ctx index ty coordinates).2 head
  have step : D B Γ (programGraph requirementStep (suc z) tape) :=
    conjunctionAccept requirementSlot (.projection 1) tape atHead (projectionValue 1 tape)
  exact consValue (constantOne 1) requirementStep code entry tail (suc z) (suc z)
    (Fin.cons ctx Fin.elim0) cell rest step

private theorem twoTape (a b : OTerm α) :
    (![a,b] : Fin 2 → OTerm α) = Fin.cons a (Fin.cons b Fin.elim0) := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

private theorem threeTape (a b c : OTerm α) :
    (![a,b,c] : Fin 3 → OTerm α) = Fin.cons a (Fin.cons b (Fin.cons c Fin.elim0)) := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i

private theorem consRead (entry code tail index ty ctx : OTerm α)
    (cell : D B Γ (consGraph code entry tail))
    (coordinates : D B Γ (requirementEntry entry index ty))
    (held : D B Γ (requirementsHold code ctx)) :
    D B Γ (programGraph slotCheck (suc z) ![index,ctx,ty] ⊓ requirementsHold tail ctx) := by
  let goal := programGraph slotCheck (suc z) ![index,ctx,ty] ⊓ requirementsHold tail ctx
  let params : Fin 1 → OTerm α := Fin.cons ctx Fin.elim0
  have source := consForward (constantOne 1) requirementStep code entry tail (suc z) params cell held
  apply stepCases (constantOne 1) requirementStep (suc z) entry tail params goal source
  intro β j Δ prev keep recRead row
  let e := entry.relabel j
  let i := index.relabel j
  let t := ty.relabel j
  let c := ctx.relabel j
  let tail' := tail.relabel j
  let xs : Fin 3 → OTerm β := ![e,prev,c]
  have data := renameInto coordinates j Δ keep
  simp only [requirementEntry,graph2Rename] at data
  have evaluated : D B Δ (programGraph requirementStep (suc z) xs) := by
    simpa only [xs,e,c,threeTape,params,consTermRename,emptyRename,sucRelabel,zRelabel] using row
  have recursive : D B Δ (programGraph requirementCheck prev ![tail',c]) := by
    simpa only [requirementCheck,tail',c,twoTape,ID1Completion.InternalRawListRecursion.recGraph,
      params,consTermRename,emptyRename] using recRead
  have parts := conjunctionRecover requirementSlot (.projection 1) xs evaluated
  have same := valueUnique (.projection 1 : Program 3) prev (suc z) xs
    (projectionValue 1 xs) (andRight parts)
  have rest := outputTransport requirementCheck prev (suc z) ![tail',c] same recursive
  have head := (slotAtEntry e prev c i t data).1 (andLeft parts)
  change D B Δ ((programGraph slotCheck (suc z) ![index,ctx,ty] ⊓ requirementsHold tail ctx).relabel j)
  rw [conjunctionRename]
  change D B Δ ((programGraph slotCheck (suc z) ![index,ctx,ty]).relabel j ⊓
    (ID1Completion.InternalApplicationCertificateConstructors.graph2 requirementCheck (suc z) tail ctx).relabel j)
  rw [graph2Rename,programRename,tripleInputsRename,sucRelabel,zRelabel]
  exact andIntro head rest

theorem exact_LexicalRequirementsCons : LexicalRequirementsCons := by
  intro B α Γ entry code tail index ty ctx cell coordinates
  exact ⟨consRead entry code tail index ty ctx cell coordinates,
    fun positive => consIntro entry code tail index ty ctx cell coordinates (andLeft positive) (andRight positive)⟩

#print axioms exact_LexicalRequirementsNil
#print axioms exact_LexicalRequirementsCons

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsProofV1
