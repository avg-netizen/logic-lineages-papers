module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSlotOriginTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSlotOriginSyntaxV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMapMemberProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionProof

/-! Arithmetic list induction for the actual constructor slot mapper. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSlotOriginProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction)
open ID1Completion.InternalControlGraphSupportProof (valueUnique headTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalListInduction (atCode atIndex constructors constructorBody premises)
open ID1Completion.InternalListInductionProof (actualOriginalListInductionAtCode)
open ID1Completion.InternalRawListRecursionProof (nilRecover consForward stepCases)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z emb zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename)
open NumberedWindowInternalSparseScratchMembership
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof (headMember tailMember)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesMapMemberProofV1 (exact_PrependMappedMemberCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesSlotOriginTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesSlotOriginSyntaxV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk andI andL andR mp impI)

attribute [local irreducible] programGraph

variable {L : Program 3} {types : List Nat} {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem introduceOrigin (code ctx key seed : OTerm α)
    (h : Nonempty (Derivation B Γ (originFields L types code ctx key seed))) :
    Nonempty (Derivation B Γ (origin L types code ctx key)) := by
  obtain ⟨h⟩ := h
  refine ⟨Derivation.existentialIntroduction (emb seed) ?_⟩
  rw [instantiateSeed]
  exact h

private theorem useOutput (code ctx key out : OTerm α)
    (h : Nonempty (Derivation B Γ (allOutputs L types code ctx key))) :
    Nonempty (Derivation B Γ (atOutput L types code ctx key out)) := by
  obtain ⟨d⟩ := h
  have used := Derivation.universalElimination (emb out) d
  rw [instantiateOutput] at used
  exact ⟨used⟩

private theorem liftOrigin (code head tail ctx key : OTerm α)
    (cell : Nonempty (Derivation B Γ (consGraph code head tail)))
    (old : Nonempty (Derivation B Γ (origin L types tail ctx key))) :
    Nonempty (Derivation B Γ (origin L types code ctx key)) := by
  obtain ⟨old⟩ := old
  let H := originBody L types tail ctx key
  let j : α → α ⊕ Fin 1 := Sum.inl
  let Δ := H :: Γ.map weaken
  let seed : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  have keep (f : Formula α) (hf : f ∈ Γ) : f.relabel j ∈ Δ :=
    List.mem_cons_of_mem H (List.mem_map.mpr ⟨f,hf,rfl⟩)
  have h : Nonempty (Derivation B Δ
      (originFields L types (tail.relabel j) (ctx.relabel j) (key.relabel j) seed)) := hyp
  have c := renameInto cell j Δ keep
  rw [consGraphRename] at c
  have good := tailMember (code.relabel j) (head.relabel j) (tail.relabel j) seed c (andL h)
  have installed : Nonempty (Derivation B Δ (weaken (origin L types code ctx key))) := by
    rw [weaken,originRename]
    exact introduceOrigin (code.relabel j) (ctx.relabel j) (key.relabel j) seed (andI good (andR h))
  obtain ⟨derived⟩ := installed
  exact ⟨Derivation.existentialElimination old derived⟩

private theorem nilAt (L : Program 3) (types : List Nat) (ctx key out : OTerm α) :
    Nonempty (Derivation B Γ (atOutput L types z ctx key out)) := by
  let H := programGraph (addressSlots L types) out ![z,ctx] ⊓ memberGraph out key
  have h : Nonempty (Derivation B (H :: Γ) H) := hyp
  have ret := nilRecover (constantZero 1) (prependSlot L types) out ![ctx] (andL h)
  have eq := valueUnique (constantZero 1) out z ![ctx] ret (constantZeroValue ![ctx])
  have missing : Nonempty (Derivation B (H :: Γ) (memberGraph z key)) :=
    headTransport scratchMember (suc z) out z ![key] eq (andR h)
  have impossible := nilRecover memberBase memberStep (suc z) ![key] missing
  obtain ⟨bad⟩ := valueUnique memberBase (suc z) z ![key] impossible (constantZeroValue ![key])
  exact ⟨Derivation.implicationIntroduction (Derivation.explosion (sucNeZeroApply bad))⟩

private theorem consAt (code head tail ctx key out : OTerm α)
    (cell : Nonempty (Derivation B Γ (consGraph code head tail)))
    (ih : Nonempty (Derivation B Γ (allOutputs L types tail ctx key))) :
    Nonempty (Derivation B Γ (atOutput L types code ctx key out)) := by
  let H := programGraph (addressSlots L types) out ![code,ctx] ⊓ memberGraph out key
  let base := constantZero 1
  let step := prependSlot L types
  have h : Nonempty (Derivation B (H :: Γ) H) := hyp
  apply impI
  have mapped := consForward base step code head tail out ![ctx] (wk cell) (andL h)
  apply stepCases base step out head tail ![ctx] (origin L types code ctx key) mapped
  intro β j Δ prev keep prior emitted
  rw [originRename]
  rw [inputsRename] at prior emitted
  let c := code.relabel j
  let e := ctx.relabel j
  let k := key.relabel j
  let v := head.relabel j
  let t := tail.relabel j
  let u := out.relabel j
  have known := renameInto (wk cell : Nonempty (Derivation B (H :: Γ) (consGraph code head tail))) j Δ keep
  rw [consGraphRename] at known
  have induction := renameInto (wk ih : Nonempty (Derivation B (H :: Γ) (allOutputs L types tail ctx key))) j Δ keep
  rw [allOutputsRename] at induction
  have present := renameInto (andR h) j Δ keep
  rw [graphRename] at present
  have branches := exact_PrependMappedMemberCases L types B β Δ e v prev u k emitted present
  apply stationaryCases branches
  · let first := programGraph (childAddress L types) k ![e,v]
    have read : Nonempty (Derivation B (first :: Δ) first) := hyp
    have member : Nonempty (Derivation B (first :: Δ) (memberGraph c v)) :=
      headMember c v t v (wk known) ⟨refl v⟩
    exact introduceOrigin c e k v (andI member read)
  · have tailHit : Nonempty (Derivation B (memberGraph prev k :: Δ) (memberGraph prev k)) := hyp
    have visit := mp (useOutput t e k prev (wk induction)) (andI (wk prior) tailHit)
    exact liftOrigin c v t e k (wk known) visit

private theorem nilAll (L : Program 3) (types : List Nat) (ctx key : OTerm α) :
    Nonempty (Derivation B Γ (allOutputs L types z ctx key)) := by
  have h : Nonempty (Derivation B (Γ.map weaken) (allOutputsBody L types z ctx key)) := by
    rw [allOutputsBody,zRelabel]
    exact nilAt L types (ctx.relabel Sum.inl) (key.relabel Sum.inl) (.var (.inr 0))
  obtain ⟨d⟩ := h
  exact ⟨Derivation.universalIntroduction d⟩

private theorem consAll (code head tail ctx key : OTerm α)
    (cell : Nonempty (Derivation B Γ (consGraph code head tail)))
    (ih : Nonempty (Derivation B Γ (allOutputs L types tail ctx key))) :
    Nonempty (Derivation B Γ (allOutputs L types code ctx key)) := by
  let j : α → α ⊕ Fin 1 := Sum.inl
  let Δ := Γ.map weaken
  have keep (f : Formula α) (hf : f ∈ Γ) : f.relabel j ∈ Δ := List.mem_map.mpr ⟨f,hf,rfl⟩
  have c := renameInto cell j Δ keep
  rw [consGraphRename] at c
  have i := renameInto ih j Δ keep
  rw [allOutputsRename] at i
  obtain ⟨d⟩ := consAt (code.relabel j) (head.relabel j) (tail.relabel j) (ctx.relabel j) (key.relabel j)
    (.var (.inr 0)) c i
  exact ⟨Derivation.universalIntroduction d⟩

private theorem constructorLaw (L : Program 3) (types : List Nat) (ctx key : OTerm α) :
    Nonempty (Derivation B Γ (constructors (originMotive L types ctx key))) := by
  apply actualFiniteUniversalIntroduction B α 3 Γ (constructorBody (originMotive L types ctx key))
  let j : α → α ⊕ Fin 3 := Sum.inl
  let code : OTerm (α ⊕ Fin 3) := .var (.inr 0)
  let head : OTerm (α ⊕ Fin 3) := .var (.inr 1)
  let tail : OTerm (α ⊕ Fin 3) := .var (.inr 2)
  let C := consGraph code head tail
  let R := allOutputs L types tail (ctx.relabel j) (key.relabel j)
  let Δ := R :: C :: Γ.map (fun f => f.relabel j)
  change Nonempty (Derivation B (Γ.map (fun f => f.relabel j))
    (C.imp ((atIndex (originMotive L types ctx key) 2).imp (atIndex (originMotive L types ctx key) 0))))
  simp only [motiveIndex]
  have cell : Nonempty (Derivation B Δ C) :=
    ⟨Derivation.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have previous : Nonempty (Derivation B Δ R) := hyp
  obtain ⟨done⟩ := consAll code head tail (ctx.relabel j) (key.relabel j) cell previous
  exact ⟨Derivation.implicationIntroduction (Derivation.implicationIntroduction done)⟩

theorem exact_ConstructorSlotOrigin : ConstructorSlotOrigin := by
  intro L types B α Γ code ctx key out
  have initial : Nonempty (Derivation B Γ (atCode (originMotive L types ctx key) z)) := by
    rw [motiveCode]
    exact nilAll L types ctx key
  have premises' : Nonempty (Derivation B Γ (premises (originMotive L types ctx key))) :=
    andI initial (constructorLaw L types ctx key)
  have all := actualOriginalListInductionAtCode B α Γ (originMotive L types ctx key) code premises'
  rw [motiveCode] at all
  exact useOutput code ctx key out all

#print axioms exact_ConstructorSlotOrigin

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSlotOriginProofV1
