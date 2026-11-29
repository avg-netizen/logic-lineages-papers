module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSortOriginTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSortOriginSyntaxV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMemberConsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphChoiceProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInsertionReportsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof

/-! Invert membership through the actual sorting and insertion graphs. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSortOriginProofV3

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalControlGraphChoiceProof (excludedMiddle)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue headTransport valueUnique outputTransport programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalQuotientComparisonProof (orRight)
open ID1Completion.InternalRawListRecursionProof (nilValue nilRecover consValue)
open ID1Completion.InternalRawListRecursionSupportProof (constantZero)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (binaryValue)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open ID1Completion.InternalTagArithmeticSupportProof (symm sucNeZeroApply)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSort (insert sort sortStep)
open Paper16AccessibilityMilestoneConstructorCoordinatesInsertionReportsV1 (beforeRecover afterRecover)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembership
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof (headMember tailMember)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesMemberConsProofV1 (exact_ScratchMemberConsCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (stationaryCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesSortOriginTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesSortOriginSyntaxV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR hyp wk impI mp)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem insertAfter (c h t x a out : OTerm α)
    (cell : Nonempty (Derivation B Γ (consGraph c h t)))
    (ih : Nonempty (Derivation B Γ (allOutputOrigins insert true t x a)))
    (graph : Nonempty (Derivation B Γ (programGraph insert out ![c,x])))
    (member : Nonempty (Derivation B Γ (memberGraph out a)))
    (earlier : Nonempty (Derivation B Γ (ltF h x))) :
    Nonempty (Derivation B Γ (memberOrigin true c x a)) := by
  apply programCases insert ![t,x] (memberOrigin true c x a)
  intro β j Δ v keep observed
  rw [binaryInputsRename] at observed
  rw [memberOriginRename]
  let C := c.relabel j
  let H := h.relabel j
  let T := t.relabel j
  let X := x.relabel j
  let A := a.relabel j
  let O := out.relabel j
  have cell' := renameInto cell j Δ keep
  rw [consGraphRename] at cell'
  have ih' := renameInto ih j Δ keep
  rw [allOriginRename] at ih'
  have graph' := renameInto graph j Δ keep
  simp only [programRename,binaryInputsRename] at graph'
  have occ := renameInto member j Δ keep
  rw [graphRename] at occ
  have before := renameInto earlier j Δ keep
  rw [orderRename] at before
  have newCell := afterRecover C H T X v O cell' observed graph' before
  apply stationaryCases (exact_ScratchMemberConsCases B β Δ O H v A newCell occ)
  · have eq : Nonempty (Derivation B (eqn H A :: Δ) (eqn H A)) := hyp
    obtain ⟨he⟩ := eq
    obtain ⟨hit⟩ := headMember C H T A (wk cell') ⟨symm he⟩
    exact ⟨orRight hit⟩
  · have hit : Nonempty (Derivation B (memberGraph v A :: Δ) (memberGraph v A)) := hyp
    have recursed := mp (useMemberOrigin T X A v (wk ih')) (andI (wk observed) hit)
    change Nonempty (Derivation B (memberGraph v A :: Δ) (eqn X A ⊔ memberGraph T A)) at recursed
    apply stationaryCases recursed
    · exact ⟨ID1Completion.InternalQuotientComparisonProof.orLeft
        (Derivation.hypothesis List.mem_cons_self)⟩
    · have rest : Nonempty (Derivation B (memberGraph T A :: memberGraph v A :: Δ) (memberGraph T A)) := hyp
      obtain ⟨inTail⟩ := tailMember C H T A (wk (wk cell')) rest
      exact ⟨orRight inTail⟩

private theorem insertNil : ListOriginNil insert true := by
  intro B α Γ x a out
  let premise := programGraph insert out ![z,x] ⊓ memberGraph out a
  have base : Nonempty (Derivation B (premise :: Γ) premise) := hyp
  have cell := Paper16AccessibilityMilestoneConstructorCoordinatesInsertionReportsV1.nilRecover x out (andL base)
  exact impI (exact_ScratchMemberConsCases B α (premise :: Γ) out x z a cell (andR base))

private theorem insertCons : ListOriginCons insert true := by
  intro B α Γ c h t x a out cell ih
  let premise := programGraph insert out ![c,x] ⊓ memberGraph out a
  let Δ := premise :: Γ
  have stored : Nonempty (Derivation B Δ premise) := hyp
  apply impI
  apply stationaryCases (show Nonempty (Derivation B Δ (ltF h x ⊔ (ltF h x).not)) from ⟨excludedMiddle _⟩)
  · have lt : Nonempty (Derivation B (ltF h x :: Δ) (ltF h x)) := hyp
    exact insertAfter c h t x a out (wk (wk cell)) (wk (wk ih)) (wk (andL stored)) (wk (andR stored)) lt
  · have failed : Nonempty (Derivation B ((ltF h x).not :: Δ) (ltF h x).not) := hyp
    have cons := beforeRecover c h t x out (wk (wk cell)) (wk (andL stored)) failed
    exact exact_ScratchMemberConsCases B α ((ltF h x).not :: Δ) out x c a cons (wk (andR stored))

theorem exact_InsertionMemberOrigin : ListMemberOrigin insert true :=
  exact_MemberOriginListInduction insertNil insertCons

private theorem sortNil : Nonempty (Derivation B Γ (unary sort z z)) :=
  nilValue (ID1Completion.InternalRawListRecursion.zero : Program 0) sortStep z Fin.elim0
    (constantZero Fin.elim0)

private theorem sortConsValue (code head tail sorted out : OTerm α)
    (cell : Nonempty (Derivation B Γ (consGraph code head tail)))
    (tailRun : Nonempty (Derivation B Γ (unary sort sorted tail)))
    (placed : Nonempty (Derivation B Γ (programGraph insert out ![sorted,head]))) :
    Nonempty (Derivation B Γ (unary sort out code)) := by
  let xs : Fin 2 → OTerm α := ![head,sorted]
  have step := binaryValue insert (.projection 1) (.projection 0) out sorted head xs
    placed (projectionValue 1 xs) (projectionValue 0 xs)
  exact consValue (ID1Completion.InternalRawListRecursion.zero : Program 0) sortStep
    code head tail sorted out Fin.elim0 cell tailRun step

private theorem sortRead (c e out : OTerm α)
    (h : Nonempty (Derivation B Γ (programGraph sortOnTape out ![c,e]))) :
    Nonempty (Derivation B Γ (unary sort out c)) := by
  apply compositionRecover sort ![.projection 0] out ![c,e] ![c] h
  intro i
  obtain rfl := Fin.eq_zero i
  exact projectionValue 0 ![c,e]

private theorem sortTape (c e out : OTerm α)
    (h : Nonempty (Derivation B Γ (unary sort out c))) :
    Nonempty (Derivation B Γ (programGraph sortOnTape out ![c,e])) := by
  apply compositionValue sort ![.projection 0] out ![c,e] ![c] h
  intro i
  obtain rfl := Fin.eq_zero i
  exact projectionValue 0 ![c,e]

private theorem sortEmpty : ListOriginNil sortOnTape false := by
  intro B α Γ e a out
  let H := programGraph sortOnTape out ![z,e] ⊓ memberGraph out a
  have reports : Nonempty (Derivation B (H :: Γ) H) := hyp
  have read := sortRead z e out (andL reports)
  have e' := valueUnique sort out z ![z] read sortNil
  have empty : Nonempty (Derivation B (H :: Γ) (memberGraph z a)) :=
    headTransport scratchMember (suc z) out z ![a] e' (andR reports)
  have rejected := nilRecover memberBase memberStep (suc z) ![a] empty
  obtain ⟨bad⟩ := valueUnique memberBase (suc z) z ![a] rejected (constantZeroValue ![a])
  exact ⟨Derivation.implicationIntroduction (Derivation.explosion (sucNeZeroApply bad))⟩

private theorem sortConsRecover (c h t sorted out : OTerm α)
    (cell : Nonempty (Derivation B Γ (consGraph c h t)))
    (tail : Nonempty (Derivation B Γ (unary sort sorted t)))
    (full : Nonempty (Derivation B Γ (unary sort out c))) :
    Nonempty (Derivation B Γ (programGraph insert out ![sorted,h])) := by
  apply programCases insert ![sorted,h] (programGraph insert out ![sorted,h])
  intro β j Δ v keep observed
  rw [binaryInputsRename] at observed
  rw [programRename,binaryInputsRename]
  have cell' := renameInto cell j Δ keep
  rw [consGraphRename] at cell'
  have tail' := renameInto tail j Δ keep
  have full' := renameInto full j Δ keep
  rw [unaryRename] at tail' full'
  have checked := sortConsValue
    (c.relabel j) (h.relabel j) (t.relabel j) (sorted.relabel j) v cell' tail' observed
  have same := valueUnique sort v (out.relabel j) ![c.relabel j] checked full'
  exact outputTransport insert v (out.relabel j) ![sorted.relabel j,h.relabel j] same observed

private theorem sortCons : ListOriginCons sortOnTape false := by
  intro B α Γ c h t e a out cell ih
  let H := programGraph sortOnTape out ![c,e] ⊓ memberGraph out a
  have own : Nonempty (Derivation B (H :: Γ) H) := hyp
  have read := sortRead c e out (andL own)
  apply impI
  apply programCases sort ![t] (memberOrigin false c e a)
  intro β j Δ q keep found
  rw [inputsRename] at found
  rw [memberOriginRename]
  let C := c.relabel j
  let H' := h.relabel j
  let T := t.relabel j
  let E := e.relabel j
  let A := a.relabel j
  let O := out.relabel j
  have cell' := renameInto (wk cell : Nonempty (Derivation B (H :: Γ) (consGraph c h t))) j Δ keep
  rw [consGraphRename] at cell'
  have recursive := renameInto (wk ih : Nonempty (Derivation B (H :: Γ)
    (allOutputOrigins sortOnTape false t e a))) j Δ keep
  rw [allOriginRename] at recursive
  have result := renameInto read j Δ keep
  rw [unaryRename] at result
  have member := renameInto (andR own) j Δ keep
  rw [graphRename] at member
  have insertion := sortConsRecover C H' T q O cell' found result
  have origin := mp (exact_InsertionMemberOrigin B β Δ q H' A O) (andI insertion member)
  change Nonempty (Derivation B Δ (eqn H' A ⊔ memberGraph q A)) at origin
  apply stationaryCases origin
  · have hit : Nonempty (Derivation B (eqn H' A :: Δ) (eqn H' A)) := hyp
    obtain ⟨eq⟩ := hit
    exact headMember C H' T A (wk cell') ⟨symm eq⟩
  · have member' : Nonempty (Derivation B (memberGraph q A :: Δ) (memberGraph q A)) := hyp
    have tape := sortTape T E q (wk (g := memberGraph q A) found)
    have included := mp (useMemberOrigin T E A q (wk recursive)) (andI tape member')
    exact tailMember C H' T A (wk cell') included

theorem exact_SortedScratchMemberOrigin : SortedScratchMemberOrigin := by
  intro B α Γ code key out sorted member
  have origin := exact_MemberOriginListInduction sortEmpty sortCons B α Γ code z key out
  exact mp origin (andI (sortTape code z out sorted) member)

#print axioms exact_InsertionMemberOrigin
#print axioms exact_SortedScratchMemberOrigin

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSortOriginProofV3
