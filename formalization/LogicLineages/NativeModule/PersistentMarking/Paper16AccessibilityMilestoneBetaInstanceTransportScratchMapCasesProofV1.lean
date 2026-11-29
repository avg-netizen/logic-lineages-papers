module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapCasesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapCasesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (valueUnique programRename compositionValue projectionValue)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalRawListRecursionProof (consForward stepCases)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename quadInputsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapProofV1 (exact_OpenScratchMapNil)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapCasesTargetsV1

attribute [local irreducible] programGraph

theorem exact_ScratchMapNilRead : ScratchMapNilRead := by
  intro F B α Γ arg depth out mapped
  exact valueUnique (scratchMap F) out z ![z,arg,depth] mapped (exact_OpenScratchMapNil F B α Γ arg depth)

private theorem consFromStep {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (F : Program 3) (head tail arg depth mapped out : OTerm α)
    (headReport : D B Γ (programGraph F mapped ![arg,depth,head]))
    (stepReport : D B Γ (programGraph (scratchMapStep F) out ![head,tail,arg,depth])) :
    D B Γ (consGraph out mapped tail) := by
  let xs : Fin 4 → OTerm α := ![head,tail,arg,depth]
  have compute : D B Γ (programGraph (scratchMapHead F) mapped xs) := by
    apply compositionValue F ![.projection 2,.projection 3,.projection 0] mapped xs ![arg,depth,head] headReport
    intro i
    exact Fin.cases (projectionValue 2 xs) (Fin.cases (projectionValue 3 xs)
      (Fin.cases (projectionValue 0 xs) (fun j => Fin.elim0 j))) i
  apply compositionRecover consCode ![scratchMapHead F,.projection 1] out xs ![mapped,tail] stepReport
  intro i
  exact Fin.cases compute (Fin.cases (projectionValue 1 xs) (fun j => Fin.elim0 j)) i

theorem exact_ScratchMapConsCases : ScratchMapConsCases := by
  intro F B α Γ input arg depth head tail out goal cell observed use
  have child := consForward (constantZero 2) (scratchMapStep F) input head tail out ![arg,depth] cell observed
  apply stepCases (constantZero 2) (scratchMapStep F) out head tail ![arg,depth] goal child
  intro β j Δ tailValue keep recRead stepRead
  rw [binaryInputsRename] at recRead stepRead
  let a := arg.relabel j
  let d := depth.relabel j
  let h := head.relabel j
  let t := tail.relabel j
  have recAt : D B Δ (programGraph (scratchMap F) tailValue ![t,a,d]) := recRead
  have stepAt : D B Δ (programGraph (scratchMapStep F) (out.relabel j) ![h,tailValue,a,d]) := stepRead
  apply programCases F ![a,d,h] (goal.relabel j)
  intro γ k Θ mapped stay chosen
  simp only [tripleInputsRename] at chosen
  have child' := renameInto recAt k Θ stay
  simp only [programRename,tripleInputsRename] at child'
  have row := renameInto stepAt k Θ stay
  simp only [programRename,quadInputsRename,Term.relabel_relabel] at row
  let n := k ∘ j
  have along : ∀ f ∈ Γ, f.relabel n ∈ Θ := by
    intro f allowed
    simpa only [n,formulaRelabelComposition] using stay _ (keep f allowed)
  have h' : D B Θ (programGraph F mapped ![arg.relabel n,depth.relabel n,head.relabel n]) := by
    simpa only [a,d,h,n,Term.relabel_relabel] using chosen
  have t' : D B Θ (programGraph (scratchMap F) (tailValue.relabel k)
      ![tail.relabel n,arg.relabel n,depth.relabel n]) := by
    simpa only [t,a,d,n,Term.relabel_relabel] using child'
  have active : D B Θ (programGraph (scratchMapStep F) (out.relabel n)
      ![head.relabel n,tailValue.relabel k,arg.relabel n,depth.relabel n]) := by
    simpa only [a,d,h,n,Term.relabel_relabel] using row
  have made := consFromStep F (head.relabel n) (tailValue.relabel k) (arg.relabel n)
    (depth.relabel n) mapped (out.relabel n) h' active
  rw [formulaRelabelComposition]
  exact use γ n Θ mapped (tailValue.relabel k) along h' t' made

#print axioms exact_ScratchMapNilRead
#print axioms exact_ScratchMapConsCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapCasesProofV1
