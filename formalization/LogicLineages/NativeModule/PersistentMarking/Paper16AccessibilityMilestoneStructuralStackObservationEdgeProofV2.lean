module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackObservationEdgeTargetsV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof

/-! The universally bound elementary edge for the exact physical observation.
Frozen target SHA-256
`ad2ffada052fb6884d98d5239af5097df27426cbb4d4054f1824e1494bc5b673`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackObservationEdgeProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedProgramsBindingProof (introduction)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalSparseRoundObservationTargets (closed edgeRow observed)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackLeastObservationTargetsV2 (frameImageObservation)
open Paper16AccessibilityMilestoneStructuralStackObservationEdgeTargetsV2

attribute [local irreducible] programGraph

theorem exact_OpenObservationEdgeClosure : OpenObservationEdgeClosure := by
  intro E M B α Γ ctx ty dst result env value move
  apply introduction B α 2 Γ (edgeRow E M ctx ty dst result env value)
  let j : α → α ⊕ Fin 2 := Sum.inl
  let q : OTerm (α ⊕ Fin 2) := .var (.inr 0)
  let r : OTerm (α ⊕ Fin 2) := .var (.inr 1)
  let premise := acceptEdge E (ctx.relabel j) (ty.relabel j) q r ⊓
    observed M (ctx.relabel j) (dst.relabel j) (result.relabel j) (env.relabel j) q
      (value.relabel j)
  let Δ := premise :: Γ.map (fun φ => φ.relabel j)
  have keep (φ : Formula α) (h : φ ∈ Γ) : φ.relabel j ∈ Δ :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨φ,h,rfl⟩)
  have assumed : Derivation B Δ premise := .hypothesis List.mem_cons_self
  obtain ⟨advanced⟩ := move (α ⊕ Fin 2) j Δ q r keep
    ⟨.conjunctionLeft assumed⟩ ⟨.conjunctionRight assumed⟩
  exact ⟨.implicationIntroduction advanced⟩

theorem exact_FrameImageObservationRead : FrameImageObservationRead := by
  intro L seed B α Γ ctx dst result env q transformed value mapped
  let xs : Fin 5 → OTerm α := ![q,ctx,dst,result,env]
  let args : Fin 2 → Program 5 := ![.projection 4,.projection 0]
  have argsRun : ∀ i, G B Γ (args i) (![env,q] i) xs := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact projectionValue 4 xs
    · refine Fin.cases ?_ (fun k => Fin.elim0 k) j
      exact projectionValue 0 xs
  have transformedRun : G B Γ (.composition seed args) transformed xs :=
    compositionValue seed args transformed xs ![env,q] mapped argsRun
  let inputs : Fin 3 → Program 5 := ![.projection 2,.projection 3,.composition seed args]
  have inputsRun : ∀ i, G B Γ (inputs i) (![dst,result,transformed] i) xs := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact projectionValue 2 xs
    · refine Fin.cases ?_ (fun k => ?_) j
      · exact projectionValue 3 xs
      · refine Fin.cases ?_ (fun l => Fin.elim0 l) k
        exact transformedRun
  exact ⟨fun run => compositionRecover L inputs value xs ![dst,result,transformed] run inputsRun,
    fun run => compositionValue L inputs value xs ![dst,result,transformed] run inputsRun⟩

#print axioms exact_OpenObservationEdgeClosure
#print axioms exact_FrameImageObservationRead

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackObservationEdgeProofV2
