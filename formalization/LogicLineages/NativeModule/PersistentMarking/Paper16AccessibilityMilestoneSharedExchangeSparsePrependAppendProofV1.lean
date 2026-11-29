module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSparsePrependAppendTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleSparseListContextRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCertifiedUnionProgressSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendListProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalMultiplicationLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

/-! Frozen target SHA-256 `85c5f052c0e54ee263973d9f7521b0261570c50ed6d2da2410ff749f8810897f`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSparsePrependAppendProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalApplicationValidityStackAppend (append)
open ID1Completion.InternalApplicationValidityStackAppendListProof (appendZeroRecover consForward)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalAdditionLawsProof (addSubst impSubst)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof (introduction elimination)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalListInduction (atCode atIndex constructorBody constructors)
open ID1Completion.InternalListInductionProof (actualOriginalListInductionAtCode)
open ID1Completion.InternalMultiplicationLawsProof (mulSubst)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm cancelSuc)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb bindEmbedding varBind eqn eqnRelabel z suc sucSubst zSubst zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCertifiedUnionProgressSupportProof (keepsComp)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open Paper16AccessibilityMilestoneCommonTupleSparseListContextRowsProofV1 (exact_OpenSparsePrependRows)
open Paper16AccessibilityMilestoneCommonTupleSparseListContextTargetsV2 (sparsePrepend)
open Paper16AccessibilityMilestoneSharedExchangeSparsePrependAppendTargetsV1
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImagePairTape)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR andI hyp wk)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

private def prependBefore (front : OTerm α) (v : Fin 5 → OTerm α) : Formula α :=
  consGraph (v 0) (v 1) z ⊓
    (programGraph append (v 3) ![front,v 0] ⊓
      programGraph sparsePrepend (v 4) ![front,rawCons (v 1) (v 2)])

private def prependLaw (front : OTerm α) (v : Fin 5 → OTerm α) : Formula α :=
  (prependBefore front v).imp (programGraph sparsePrepend (v 4) ![v 3,v 2])

private def prependBody (front : OTerm α) : Formula (α ⊕ Fin 5) :=
  prependLaw (front.relabel Sum.inl) (fun i => .var (.inr i))

private def prependAt (front : OTerm α) : Formula α :=
  allBlock (prependBody front)

private def prependMotive : Formula (α ⊕ Fin 1) :=
  prependAt (.var (.inr 0))

private theorem pairSubst (x y : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 2 => ((![x,y] : Fin 2 → OTerm α) i).subst ts) = ![x.subst ts,y.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

private theorem rawSubst (x y : OTerm α) (ts : α → OTerm β) :
    (rawCons x y).subst ts = rawCons (x.subst ts) (y.subst ts) := by
  simp only [rawCons,pairTerm,sucSubst,addSubst,mulSubst]

private theorem lawSubst (front : OTerm α)
    (v : Fin 5 → OTerm α) (ts : α → OTerm β) :
    (prependLaw front v).subst (fun a => emb (ts a)) =
      prependLaw (front.subst ts) (fun i => (v i).subst ts) := by
  simp only [prependLaw,prependBefore,impSubst,conjunctionSubst,consGraph,programSubst,pairSubst,consTermSubst,emptySubst,rawSubst,zSubst]

private theorem atSubst (front : OTerm α) (ts : α → OTerm β) :
    (prependAt front).subst (fun a => emb (ts a)) = prependAt (front.subst ts) := by
  unfold prependAt prependBody
  rw [allBlockSubst,liftedEmbedding,lawSubst]
  simp only [liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

private theorem atRename (front : OTerm α) (j : α → β) :
    (prependAt front).relabel j = prependAt (front.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (prependAt front).subst (fun a => emb (.var (j a))) = _
  rw [atSubst]
  simp only [← termRelabelAsSubst]

private theorem motiveCode (front : OTerm α) :
    atCode (prependMotive) front = prependAt front := by
  unfold atCode prependMotive
  rw [instantiate,bindEmbedding,atSubst]
  simp only [varBind]

private theorem motiveIndex (i : Fin 3) :
    atIndex (prependMotive (α := α)) i = prependAt (.var (.inr i)) := by
  unfold atIndex prependMotive
  rw [atRename]
  rfl

private theorem lawWitness (front : OTerm α) (v : Fin 5 → OTerm α) :
    (prependBody front).subst (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
      prependLaw front v := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var v a)) := by
    funext a
    cases a <;> rfl
  rw [he]
  simp only [prependBody,lawSubst,witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]

private theorem useAt (front : OTerm α) (v : Fin 5 → OTerm α)
    (law : D B Γ (prependAt front)) (facts : D B Γ (prependBefore front v)) :
    G B Γ sparsePrepend (v 4) ![v 3,v 2] := by
  obtain ⟨all⟩ := elimination B α 5 Γ (prependBody front) (fun i => emb (v i)) law
  rw [lawWitness] at all
  obtain ⟨assembled⟩ := facts
  exact ⟨Derivation.implicationElimination all assembled⟩

private theorem introduceAt (front : OTerm α)
    (row : ∀ (γ : Type) (j : α → γ) (Δ : List (Formula γ)) (v : Fin 5 → OTerm γ),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (prependBefore (front.relabel j) v) → G B Δ sparsePrepend (v 4) ![v 3,v 2]) :
    D B Γ (prependAt front) := by
  apply introduction B α 5 Γ (prependBody front)
  let j : α → α ⊕ Fin 5 := Sum.inl
  let v : Fin 5 → OTerm (α ⊕ Fin 5) := fun i => .var (.inr i)
  let premise := prependBefore (front.relabel j) v
  let Δ := premise :: Γ.map (fun f => f.relabel j)
  have keep : ∀ f ∈ Γ, f.relabel j ∈ Δ :=
    fun f h => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,h,rfl⟩)
  obtain ⟨result⟩ := row (α ⊕ Fin 5) j Δ v keep (show D B Δ premise from hyp)
  exact ⟨Derivation.implicationIntroduction result⟩

private theorem nilRow (v : Fin 5 → OTerm α) (facts : D B Γ (prependBefore z v)) :
    G B Γ sparsePrepend (v 4) ![v 3,v 2] := by
  let singleton := v 0
  let head := v 1
  let rest := v 2
  let extended := v 3
  let out := v 4
  let raw := rawCons head rest
  have denseEq := appendZeroRecover extended singleton (andL (andR facts))
  have e := valueUnique sparsePrepend out raw ![z,raw]
    (andR (andR facts)) (exact_OpenSparsePrependRows.1 B α Γ raw)
  have base := exact_OpenSparsePrependRows.1 B α Γ rest
  have atCell := exact_OpenSparsePrependRows.2 B α Γ singleton head z rest rest (andL facts) base
  have output := outputTransport sparsePrepend raw out ![singleton,rest] (e.map symm) atCell
  exact exchangeImagePairTape sparsePrepend singleton rest extended rest out
    (denseEq.map symm) ⟨refl rest⟩ output

private theorem consRow (front h t : OTerm α) (v : Fin 5 → OTerm α)
    (cell : D B Γ (consGraph front h t)) (earlier : D B Γ (prependAt t))
    (facts : D B Γ (prependBefore front v)) : G B Γ sparsePrepend (v 4) ![v 3,v 2] := by
  let singleton := v 0
  let head := v 1
  let rest := v 2
  let extended := v 3
  let out := v 4
  let raw := rawCons head rest
  let goal := programGraph sparsePrepend out ![extended,rest]
  apply programCases append ![t,singleton] goal
  intro β j Δ appended keep appendedRun
  apply programCases sparsePrepend ![t.relabel j, raw.relabel j] (goal.relabel j)
  intro γ k Θ tailOut stay partialRun
  let m := k ∘ j
  let holds := keepsComp Γ Δ Θ j k keep stay
  let f := front.relabel m
  let h' := h.relabel m
  let t' := t.relabel m
  let u := singleton.relabel m
  let a := head.relabel m
  let s := rest.relabel m
  let e := extended.relabel m
  let o := out.relabel m
  let q := appended.relabel k
  let c := rawCons a s
  have tailAppend := renameInto appendedRun k Θ stay
  simp only [programRename,binaryInputsRename,Term.relabel_relabel] at tailAppend
  simp only [binaryInputsRename,rawConsRename,raw,Term.relabel_relabel] at partialRun
  have fixedHead := renameInto (andL facts) m Θ holds
  simp only [consGraphRename,zRelabel] at fixedHead
  have appendRoot := renameInto (andL (andR facts)) m Θ holds
  have sparseRoot := renameInto (andR (andR facts)) m Θ holds
  simp only [programRename,binaryInputsRename,rawConsRename] at appendRoot sparseRoot
  have sourceCell := renameInto cell m Θ holds
  rw [consGraphRename] at sourceCell
  have tailLaw := renameInto earlier m Θ holds
  rw [atRename] at tailLaw
  have targetCell := consForward f h' t' u q e sourceCell tailAppend appendRoot
  have tailResult := useAt t' ![u,a,s,q,tailOut] tailLaw
    (andI fixedHead (andI tailAppend partialRun))
  have source := exact_OpenSparsePrependRows.2 B γ Θ f h' t' c tailOut sourceCell partialRun
  have target := exact_OpenSparsePrependRows.2 B γ Θ e h' q s tailOut targetCell tailResult
  have same := valueUnique sparsePrepend (rawCons h' tailOut) o ![f,c] source sparseRoot
  simp only [goal,programRename,binaryInputsRename,Term.relabel_relabel]
  exact outputTransport sparsePrepend (rawCons h' tailOut) o ![e,s] same target

private theorem consPremise : D B Γ (constructors (prependMotive (α := α))) := by
  let θ : Formula (α ⊕ Fin 1) := prependMotive
  change D B Γ (allBlock (constructorBody θ))
  apply introduction B α 3 Γ (constructorBody θ)
  let j : α → α ⊕ Fin 3 := Sum.inl
  let front : OTerm (α ⊕ Fin 3) := .var (.inr 0)
  let head : OTerm (α ⊕ Fin 3) := .var (.inr 1)
  let tail : OTerm (α ⊕ Fin 3) := .var (.inr 2)
  let cell := consGraph front head tail
  let prior := prependAt tail
  let Δ := prior :: cell :: Γ.map (fun f => f.relabel j)
  change D B (Γ.map (fun f => f.relabel j)) (cell.imp ((atIndex θ 2).imp (atIndex θ 0)))
  rw [motiveIndex,motiveIndex]
  have build : D B Δ (prependAt front) := by
    apply introduceAt front
    intro β k Θ v keep held
    have packed : D B Δ cell := wk (show D B (cell :: Γ.map (fun f => f.relabel j)) cell from hyp)
    have before : D B Δ prior := hyp
    have actual := renameInto packed k Θ keep
    have earlier := renameInto before k Θ keep
    rw [consGraphRename] at actual
    change D B Θ ((prependAt tail).relabel k) at earlier
    rw [atRename] at earlier
    exact consRow (front.relabel k) (head.relabel k) (tail.relabel k) v actual earlier held
  obtain ⟨result⟩ := build
  exact ⟨Derivation.implicationIntroduction (Derivation.implicationIntroduction result)⟩

private theorem forward (front singleton head rest extended out : OTerm α)
    (cell : D B Γ (consGraph singleton head z)) (appended : G B Γ append extended ![front,singleton])
    (source : G B Γ sparsePrepend out ![front,rawCons head rest]) :
    G B Γ sparsePrepend out ![extended,rest] := by
  have base : D B Γ (atCode prependMotive z) := by
    rw [motiveCode]
    apply introduceAt z
    intro β j Δ v _ facts
    rw [zRelabel] at facts
    exact nilRow v facts
  have step : D B Γ (constructors (prependMotive (α := α))) := consPremise
  have induction := actualOriginalListInductionAtCode B α Γ prependMotive front (andI base step)
  rw [motiveCode] at induction
  exact useAt front ![singleton,head,rest,extended,out] induction (andI cell (andI appended source))

theorem exact_OpenSparsePrependAppendOne : OpenSparsePrependAppendOne := by
  intro B α Γ front singleton head rest extended out cell appended
  constructor
  · exact forward front singleton head rest extended out cell appended
  · intro target
    let raw := rawCons head rest
    let goal := programGraph sparsePrepend out ![front,raw]
    apply programCases sparsePrepend ![front,raw] goal
    intro β j Δ previous keep source
    let f := front.relabel j
    let h := head.relabel j
    let s := rest.relabel j
    let u := singleton.relabel j
    let e := extended.relabel j
    let o := out.relabel j
    have origin := renameInto cell j Δ keep
    simp only [consGraphRename,zRelabel] at origin
    have app := renameInto appended j Δ keep
    have destination := renameInto target j Δ keep
    simp only [programRename,binaryInputsRename] at app destination
    simp only [binaryInputsRename,raw,rawConsRename] at source
    have moved := forward f u h s e previous origin app source
    have same := valueUnique sparsePrepend previous o ![e,s] moved destination
    simp only [goal,programRename,binaryInputsRename,raw,rawConsRename]
    exact outputTransport sparsePrepend previous o ![f,rawCons h s] same source

#print axioms exact_OpenSparsePrependAppendOne

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSparsePrependAppendProofV1
