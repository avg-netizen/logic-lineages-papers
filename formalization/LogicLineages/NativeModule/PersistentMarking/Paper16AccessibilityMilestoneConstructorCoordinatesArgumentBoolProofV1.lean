module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentBoolTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof

/-! Arithmetic list induction for Boolean output of the actual scratch graph. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentBoolProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro zeroBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction)
open ID1Completion.InternalControlGraphSupportProof (projectionValue programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalLessThanSupportProof (oneConstantValue)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalListInduction (atCode atIndex constructorBody constructors premises)
open ID1Completion.InternalListInductionProof (actualOriginalListInductionAtCode)
open ID1Completion.InternalQuotientComparisonProof (orLeft orRight)
open ID1Completion.InternalRawListRecursionProof (nilValue consValue)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb z suc zSubst sucSubst zRelabel bindEmbedding liftBind varBind)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparseScratchMembership
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof (tailMember)
open Paper16AccessibilityMilestoneConstructorCoordinatesArgumentBoolTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI hyp wk)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private def rejected {α : Type} (code key : OTerm α) : Formula α :=
  programGraph scratchMember z ![code,key]

private theorem renameChoice {β : Type} (code key : OTerm α) (j : α → β) :
    (memberChoice code key).relabel j = memberChoice (code.relabel j) (key.relabel j) := by
  change ((rejected code key).relabel j ⊔ (memberGraph code key).relabel j) = _
  simp only [rejected,programRename,zRelabel,binaryInputsRename,graphRename,memberChoice]

private theorem substChoice {β : Type} (code key : OTerm α) (ts : α → OTerm β) :
    (memberChoice code key).subst (fun a => emb (ts a)) = memberChoice (code.subst ts) (key.subst ts) := by
  have tape : (fun i => ((![code,key] : Fin 2 → OTerm α) i).subst ts) =
      ![code.subst ts,key.subst ts] := by
    funext i
    exact Fin.cases rfl (fun j => by obtain rfl := Fin.eq_zero j; rfl) i
  change ((rejected code key).subst _ ⊔ (memberGraph code key).subst _) = _
  simp only [rejected,memberGraph,programSubst,tape,zSubst,sucSubst,memberChoice]

private abbrev motive (key : OTerm α) : Formula (α ⊕ Fin 1) :=
  memberChoice (.var (.inr 0)) (key.relabel Sum.inl)

private theorem atCodeMotive (key n : OTerm α) : atCode (motive key) n = memberChoice n key := by
  rw [atCode,instantiate,bindEmbedding]
  change (memberChoice (.var (.inr 0)) (key.relabel Sum.inl)).subst _ = _
  rw [substChoice]
  simp only [liftBind,varBind]

private theorem atIndexMotive (key : OTerm α) (i : Fin 3) :
    atIndex (motive key) i = memberChoice (.var (.inr i)) (key.relabel Sum.inl) := by
  unfold atIndex
  change (memberChoice (.var (.inr 0)) (key.relabel Sum.inl)).relabel _ = _
  rw [renameChoice]
  simp only [Term.relabel_relabel,Term.relabel] <;> rfl

private theorem rejectedTail (n h t key : OTerm α)
    (cell : Nonempty (Derivation B Γ (consGraph n h t)))
    (tail : Nonempty (Derivation B Γ (rejected t key))) :
    Nonempty (Derivation B Γ (memberChoice n key)) := by
  apply optionGraphCases headMatches (![h,z,key] : Fin 3 → OTerm α) _
  · intro β j Δ keep miss
    rw [renameChoice]
    simp only [tripleInputsRename,zRelabel] at miss
    have cons := renameInto cell j Δ keep
    rw [consGraphRename] at cons
    have prev := renameInto tail j Δ keep
    simp only [rejected,programRename,binaryInputsRename,zRelabel] at prev
    let xs : Fin 3 → OTerm β := ![h.relabel j,z,key.relabel j]
    have output := zeroBranchIntro headMatches (.projection 1) (constantOne 3) z xs miss
      (projectionValue 1 xs)
    obtain ⟨zero⟩ := consValue memberBase memberStep (n.relabel j) (h.relabel j)
      (t.relabel j) z z ![key.relabel j] cons prev output
    exact ⟨orLeft zero⟩
  · intro β j Δ k keep hit
    rw [renameChoice]
    simp only [tripleInputsRename,zRelabel] at hit
    have cons := renameInto cell j Δ keep
    rw [consGraphRename] at cons
    have prev := renameInto tail j Δ keep
    simp only [rejected,programRename,binaryInputsRename,zRelabel] at prev
    let xs : Fin 3 → OTerm β := ![h.relabel j,z,key.relabel j]
    have output := successorBranchIntro headMatches (.projection 1) (constantOne 3)
      (suc z) k xs hit (oneConstantValue xs)
    obtain ⟨one⟩ := consValue memberBase memberStep (n.relabel j) (h.relabel j)
      (t.relabel j) z (suc z) ![key.relabel j] cons prev output
    exact ⟨orRight one⟩

private theorem constructorStep (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (key : OTerm α) :
    Nonempty (Derivation B Γ (constructors (motive key))) := by
  apply actualFiniteUniversalIntroduction B α 3 Γ (constructorBody (motive key))
  let j : α → α ⊕ Fin 3 := Sum.inl
  let n : OTerm (α ⊕ Fin 3) := .var (.inr 0)
  let h : OTerm (α ⊕ Fin 3) := .var (.inr 1)
  let t : OTerm (α ⊕ Fin 3) := .var (.inr 2)
  let k := key.relabel j
  let C := consGraph n h t
  let R := memberChoice t k
  let Δ := R :: C :: Γ.map (fun f => f.relabel j)
  change Nonempty (Derivation B (Γ.map (fun f => f.relabel j))
    (C.imp ((atIndex (motive key) 2).imp (atIndex (motive key) 0))))
  simp only [atIndexMotive]
  have cell : Nonempty (Derivation B Δ C) :=
    ⟨Derivation.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have step : Nonempty (Derivation B Δ (memberChoice n k)) := by
    apply stationaryCases (show Nonempty (Derivation B Δ R) from hyp)
    · exact rejectedTail n h t k (wk cell) hyp
    · have prev : Nonempty (Derivation B (memberGraph t k :: Δ) (memberGraph t k)) := hyp
      obtain ⟨accepted⟩ := tailMember n h t k (wk cell) prev
      exact ⟨orRight accepted⟩
  obtain ⟨step⟩ := step
  exact ⟨Derivation.implicationIntroduction (Derivation.implicationIntroduction step)⟩

theorem exact_ScratchMemberBoolean : ScratchMemberBoolean := by
  intro B α Γ code key
  have base : Nonempty (Derivation B Γ (atCode (motive key) z)) := by
    rw [atCodeMotive]
    obtain ⟨zero⟩ := nilValue (body := B) (Gamma := Γ) memberBase memberStep z ![key]
      (constantZeroValue ![key])
    exact ⟨orLeft zero⟩
  have setup : Nonempty (Derivation B Γ (premises (motive key))) :=
    andI base (constructorStep B α Γ key)
  have result := actualOriginalListInductionAtCode B α Γ (motive key) code setup
  rw [atCodeMotive] at result
  exact result

#print axioms exact_ScratchMemberBoolean

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentBoolProofV1
