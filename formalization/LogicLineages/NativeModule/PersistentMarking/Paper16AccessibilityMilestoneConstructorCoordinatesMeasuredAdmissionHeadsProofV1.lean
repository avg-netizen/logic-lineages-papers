module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionGuardsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionBindingProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionExistentialProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureLeavesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureNumberedGrammarProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureGrammarProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverMeasuredDispatchRenameProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionHeadsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNamedLeavesOpenDataProof (namedRename)
open NumberedWindowInternalCoverTypeLeavesTargets (typeLeafTerm)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof (ordinaryRename)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open NumberedWindowInternalCoverMeasuredDispatchRenameProof (keepThrough)
open NumberedWindowInternalFactoredAuxOwnCoverTargets (headsTerm typesTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSettingsGrammarGuardNumericTargets (GrammarTypeInclusion)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename packedBodyRename)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureLeavesProofV1
  (exact_OpenNamedGrammar exact_OpenBottomGrammar)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureNumberedGrammarProofV1 (exact_OpenNumberedGrammar)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureGrammarProofV1
  (exact_OpenOrdinaryGrammar measuredArgsRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionBindingProofV1 (measuredExistsRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionExistentialProofV1
  (introduceMeasuredTerm consumeMeasuredArgs)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionGuardsProofV1
  (grammarHead grammarType earlierArgs)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionTargetsV1
open Paper16AccessibilityMilestoneRawDepthChildProofV1 (exact_PackedRawFieldBound)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1
  (exact_GuardAtoms exact_GuardOrdinary exact_GuardNumbered)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenTargetsV1 (valid)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3
  (structuralAdmission structuralArgsAdmission literalMember)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

abbrev admittedType (s : Settings) (TV : Program 1) := conjunction TV (literalMember s.window.1)
abbrev admittedHead (s : Settings) (HV : Program 1) := conjunction HV (literalMember s.window.2)
abbrev admittedArrow (s : Settings) := literalMember s.window.1

theorem measuredNamed (F : Program 1) (s : Settings) (Ann TV HV : Program 1)
    (bound : Bool) (ty index : OTerm α) (included : GrammarTypeInclusion s)
    (accepted : D B Γ (valid (structuralAdmission s Ann TV HV) (namedTerm bound.toNat ty index))) :
    D B Γ (measuredExists F s true (namedTerm bound.toNat ty index)) := by
  have rows := exact_GuardAtoms Ann (admittedType s TV) (admittedHead s HV) (admittedArrow s)
    B α Γ ty index
  have typed : D B Γ (valid (admittedType s TV) ty) := by
    cases bound
    · exact rows.1.mp accepted
    · exact rows.2.1.mp accepted
  apply exact_OpenNamedGrammar F s bound B α Γ ty index _ (grammarType s TV ty included typed)
  intro β j Δ m state terms args _ report
  rw [measuredExistsRename,namedRename]
  exact introduceMeasuredTerm F s _ m _ _ state terms args report

theorem measuredBottom (F : Program 1) (s : Settings) (Ann TV HV : Program 1)
    (ty : OTerm α) (included : GrammarTypeInclusion s)
    (accepted : D B Γ (valid (structuralAdmission s Ann TV HV) (typeLeafTerm ty))) :
    D B Γ (measuredExists F s true (typeLeafTerm ty)) := by
  have rows := exact_GuardAtoms Ann (admittedType s TV) (admittedHead s HV) (admittedArrow s)
    B α Γ ty NumberedWindowInternalSparsePathEnvelopeTargets.z
  apply exact_OpenBottomGrammar F s B α Γ ty _ (grammarType s TV ty included (rows.2.2.mp accepted))
  intro β j Δ state terms args _ report
  rw [measuredExistsRename]
  change D B Δ (measuredExists F s true ((typeLeafTerm ty).relabel j))
  have shape : (typeLeafTerm ty).relabel j = typeLeafTerm (ty.relabel j) := by
    simp only [typeLeafTerm,rawConsRename,numeralRename,ID1Completion.InternalTagArithmeticSyntaxProof.zRelabel]
  rw [shape]
  exact introduceMeasuredTerm F s _ _ _ _ state terms args report

theorem measuredOrdinary (F : Program 1) (s : Settings) (Ann TV HV : Program 1)
    (h a : OTerm α)
    (earlier : D B Γ (measuredBelow F s (structuralAdmission s Ann TV HV)
      (structuralArgsAdmission s Ann TV HV) (ordinaryKey h a)))
    (accepted : D B Γ (valid (structuralAdmission s Ann TV HV) (ordinaryKey h a))) :
    D B Γ (measuredExists F s true (ordinaryKey h a)) := by
  let T := structuralAdmission s Ann TV HV
  let A := structuralArgsAdmission s Ann TV HV
  let raw := ordinaryKey h a
  have children := (exact_GuardOrdinary Ann (admittedType s TV) (admittedHead s HV) (admittedArrow s)
    B α Γ h a).mp accepted
  have head := grammarHead s HV h (andL children)
  have smaller := exact_PackedRawFieldBound B α Γ (numeral 4) [h,a] a (by simp)
  have paid := earlierArgs F s T A raw a smaller earlier (andR children)
  apply consumeMeasuredArgs F s a (measuredExists F s true raw) paid
  intro β j Δ m d w state terms args keep reports
  simp only [measuredExistsRename,raw,ordinaryRename]
  have chosen := renameInto head j Δ keep
  simp only [graphRename,headsTerm,numeralRename] at chosen
  apply exact_OpenOrdinaryGrammar F s B β Δ (h.relabel j) (a.relabel j)
    m d w state terms args _ chosen reports
  intro γ k Ξ out depth width st ts ars _ placed
  simp only [measuredExistsRename,ordinaryRename]
  exact introduceMeasuredTerm F s _ out depth width st ts ars placed

theorem measuredNumbered (F : Program 1) (s : Settings) (Ann TV HV : Program 1)
    (h ty k l r : OTerm α) (included : GrammarTypeInclusion s)
    (earlier : D B Γ (measuredBelow F s (structuralAdmission s Ann TV HV)
      (structuralArgsAdmission s Ann TV HV) (numberedTerm h ty k l r)))
    (accepted : D B Γ (valid (structuralAdmission s Ann TV HV) (numberedTerm h ty k l r))) :
    D B Γ (measuredExists F s true (numberedTerm h ty k l r)) := by
  let T := structuralAdmission s Ann TV HV
  let A := structuralArgsAdmission s Ann TV HV
  let raw := numberedTerm h ty k l r
  have children := (exact_GuardNumbered Ann (admittedType s TV) (admittedHead s HV) (admittedArrow s)
    B α Γ h ty k l r).mp accepted
  have head := grammarHead s HV h (andL children)
  have typed := grammarType s TV ty included (andL (andR children))
  have lowL := exact_PackedRawFieldBound B α Γ (numeral 5) [h,ty,k,l,r] l (by simp)
  have lowR := exact_PackedRawFieldBound B α Γ (numeral 5) [h,ty,k,l,r] r (by simp)
  have presentL := earlierArgs F s T A raw l lowL earlier (andL (andR (andR children)))
  have presentR := earlierArgs F s T A raw r lowR earlier (andR (andR (andR children)))
  apply consumeMeasuredArgs F s l (measuredExists F s true raw) presentL
  intro β j Δ ml dl wl ls lt la keep left
  simp only [measuredExistsRename,raw,numberedRename]
  have retained := renameInto presentR j Δ keep
  rw [measuredExistsRename] at retained
  apply consumeMeasuredArgs F s (r.relabel j) _ retained
  intro γ n Ξ mr dr wr rs rt ra retain right
  simp only [measuredExistsRename,numberedRename,Term.relabel_relabel]
  let map := n ∘ j
  have all := keepThrough j n keep retain
  have head' := renameInto head map Ξ all
  have ty' := renameInto typed map Ξ all
  simp only [graphRename,headsTerm,typesTerm,numeralRename] at head' ty'
  have ld := measuredArgsRename F s (l.relabel j) ml dl wl ls lt la n Ξ retain left
  simp only [Term.relabel_relabel] at ld right
  apply exact_OpenNumberedGrammar F s B γ Ξ (h.relabel map) (ty.relabel map) (k.relabel map)
    (l.relabel map) (r.relabel map) (ml.relabel n) (dl.relabel n) (wl.relabel n)
    (ls.relabel n) (lt.relabel n) (la.relabel n) mr dr wr rs rt ra _ head' ty' ld right
  intro δ g Ω out depth width st ts ars _ placed
  simp only [measuredExistsRename,numberedRename]
  exact introduceMeasuredTerm F s _ out depth width st ts ars placed

#print axioms measuredNamed
#print axioms measuredBottom
#print axioms measuredOrdinary
#print axioms measuredNumbered

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredAdmissionHeadsProofV1
