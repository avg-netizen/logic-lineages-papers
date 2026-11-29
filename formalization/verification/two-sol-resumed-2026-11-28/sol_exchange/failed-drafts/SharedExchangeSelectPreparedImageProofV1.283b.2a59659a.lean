module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedDispatchTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectImageReplayProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixWindowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectTypeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoObservationsProof

/-! The named actual lexical image windows supply the original typed replay and wrapper. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedImageProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.SourcePresentation (sourceBody)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open NumberedWindowInternalLiteralCoveredMemoObservationsProof (exact_OpenCoveredMemoObservations)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralRootDispatchOpenProof (bit)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneSharedExchangeSelectPreparedDispatchTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeSelectImageReplayProofV1 (exact_OpenSelectIndexedTypedReplay)
open Paper16AccessibilityMilestoneSharedExchangeTransparentLabelTargetsV1 (LabelEndpointReports)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixWindowsProofV1 (exact_OpenSelectOwnedPrefixWindows)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixWindowsTargetsV2 (PhysicalSelectPrefixWindows)
open Paper16AccessibilityMilestoneWrappedJoinedSelectTypeProofV1 (exact_OpenCommonSelectChosenType)
open SourceComputabilityFormulaSupportProof (numeral)
open Spine (ArrowPrefix)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
attribute [local irreducible] programGraph typedStrictDualRaw
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

private theorem moveWindow (Q : Program 3) (ctx t t' q q' : OTerm α)
    (typ : D B Γ (eqn t t')) (raw : D B Γ (eqn q q'))
    (held : D B Γ (windowAt Q ctx t q)) :
    D B Γ (windowAt Q ctx t' q') :=
  inputsTransport Q (suc z) ![ctx,t,q] ![ctx,t',q']
    (fun i => Fin.cases ⟨refl _⟩ (Fin.cases typ (Fin.cases raw (fun n => Fin.elim0 n))) i) held

private theorem selectedWindow (Q : Program 3) (ctx head label bs es selected : OTerm α)
    (τ : Ty) (domains : List Ty)
    (data : PhysicalSelectPrefixWindows Q B Γ ctx head label bs es τ selected domains) :
    D B Γ (windowAt Q ctx (numeral (encodeTy (ArrowPrefix domains τ))) selected) := by
  cases domains with
  | nil => exact data
  | cons dom tail => exact data.1

private theorem endpointBundle (s : Settings) (base : Program 2) (T V TV M : Program 1) (ctx ty p q : OTerm α)
    (a : D B Γ (windowAt (joinedAuxiliaryWindow s base T V TV M) ctx ty p))
    (b : D B Γ (windowAt (joinedAuxiliaryWindow s base T V TV M) ctx ty q)) :
    let C := measuredStrictCover V TV M
    let Va := unitAuxSyntax V TV
    LabelEndpointReports B Γ Va (coveredMemoWindow C s base T Va) (strictSealedWindow C s base T) ctx ty p q := by
  intro C Va
  obtain ⟨aS,aC⟩ := (exact_OpenJoinedAuxiliaryWindow s base T V TV M ctx ty p).mp a
  obtain ⟨bS,bC⟩ := (exact_OpenJoinedAuxiliaryWindow s base T V TV M ctx ty q).mp b
  exact ⟨(exact_OpenCoveredMemoObservations C s base T Va ctx ty p aC).map Derivation.conjunctionRight,
    (exact_OpenCoveredMemoObservations C s base T Va ctx ty q bC).map Derivation.conjunctionRight,aC,bC,aS,bS⟩
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)

set_option maxHeartbeats 1100000 in
theorem exact_OpenActualSelectPreparedImageAt : OpenActualSelectPreparedImageAt := by
  intro S K F Decl DA R TV HV fallback origin s P V Va Ann U Tg base baseM C Q leaves leaf old
    declaration headers A fuel attach M domains τ α Γ arg depth ctx ty r f ann label bs es flag index fields
    decoded suffix picked image extra q payload listed flagValue typeEq owner domainsEq rEq flagOK atImage qQ rQ
  let B := sourceBody A.presentation fuel
  have rightTyped := moveWindow Q ctx ty (numeral (encodeTy τ)) r r typeEq ⟨refl _⟩ rQ
  have all := exact_OpenSelectOwnedPrefixWindows S K F Decl DA R TV HV fallback declaration headers domains τ
    B α Γ ctx r f label bs es image rightTyped rEq
  have pickedQ := selectedWindow Q ctx f label bs es image τ domains all
  have imageAnn := (exact_OpenCommonSelectChosenType S K F Decl DA R TV HV fallback headers B α Γ
    ctx (numeral (encodeTy (ArrowPrefix domains τ))) image pickedQ).1
  have windows := endpointBundle s base Tg V TV baseM ctx ty q r qQ rQ
  have typed : G B Γ old (suc z) ![ctx,ty,q,rootWitnessTerm payload,r] ∧
      G B Γ (frameSlot 0 1) payload ![q,rootWitnessTerm payload,r] ∧
      D B Γ (bit (guard 2 3) ![q,payload,r]) :=
    exact_OpenSelectIndexedTypedReplay S K C s Ann Va Tg Tg U base base origin M domains τ B α Γ
      arg depth ctx ty r f ann label bs es flag index fields decoded suffix picked image extra
      listed flagValue owner domainsEq rEq imageAnn flagOK atImage windows
  exact attach α Γ ctx ty q (rootWitnessTerm payload) r payload [flag,index,fields] (by decide)
    typed.1 ⟨refl _⟩ typed.2.1 ⟨refl _⟩ typed.2.2

#print axioms exact_OpenActualSelectPreparedImageAt

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedImageProofV1
