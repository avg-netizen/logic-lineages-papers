module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneOpenRowsTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorInductionProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaInvariantProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierMatchingProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneArrowClosedProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBoundNeutralProofV2

/-! Proofs of the statements frozen in `Paper16AccessibilityMilestoneOpenRowsTargetsV2`
(Fable C2, 28 November 2026): the rows of the structural induction, and hence the all-terms
sentence, from the flat structure `OpenRows`. Pure assembly of gated theorems:

* field 1 `arrowClosed` — `exact_ArrowClosedOfClosed` (root);
* field 12 `boundNeutral` — `exact_BoundNeutral` (Fable D) at `P.bound = boundSource`;
* field 15 `constructorFact` — `exact_ConstructorFactFromRows`;
* field 16 `lambdaReducts` — `exact_LambdaReductsFromRows` (Fable C), its row `downward` from
  `exact_CarrierDownwardFromSeedLeast`;
* `exact_TypedComputabilityFromSubstitution` (Fable C) and the window's reduction
  `TypedCarrierComputability A c → AllTerms A c`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneOpenRowsProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus
open ID1Completion.SourcePresentation (sourceBody)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (SubstitutionRows)
open Paper16AccessibilityMilestoneSubstitutionInductionProofV2
  (exact_TypedComputabilityFromSubstitution)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorRows)
open Paper16AccessibilityMilestoneConstructorInductionProofV2 (exact_ConstructorFactFromRows)
open Paper16AccessibilityMilestoneLambdaInvariantTargetsV2 (LambdaInvariantRows)
open Paper16AccessibilityMilestoneLambdaInvariantProofV2 (exact_LambdaReductsFromRows)
open Paper16AccessibilityMilestoneCarrierMatchingProofV2 (exact_CarrierDownwardFromSeedLeast)
open Paper16AccessibilityMilestoneArrowClosedProofV2 (exact_ArrowClosedOfClosed)
open Paper16AccessibilityMilestoneBoundNeutralProofV2 (exact_BoundNeutral)
open Paper16AccessibilityMilestoneOpenRowsTargetsV2

theorem exact_SubstitutionRowsFromOpenRows : SubstitutionRowsFromOpenRows := by
  intro S K W A L₀ U c closed guard joined general P Q N bt r
  have constructorRows : ConstructorRows A c P Q N :=
    ⟨r.rankTotal, r.baseTotal, r.extrasTotal, r.labelCases, r.labelZero, r.baseAccessible,
      r.extrasAccessible, r.belowFinite, r.belowOmega, r.constructorStep⟩
  have down := exact_CarrierDownwardFromSeedLeast S K W A L₀ U c joined general
  have lambdaRows : LambdaInvariantRows A L₀ U c bt :=
    ⟨r.outcomeTarget, r.targetOutcome, r.targetTyped, r.variableTarget, r.lambdaStep,
      r.variableInstanceStep, r.instanceStep,
      fun τ α Γ w w' kw _ cw path => down τ α Γ w w' kw cw path⟩
  exact
    { arrowClosed := exact_ArrowClosedOfClosed K closed
      depthZero := r.depthZero
      depthTotal := r.depthTotal
      shape := r.shape
      instFree := r.instFree
      instBottom := r.instBottom
      instApplication := r.instApplication
      instLambda := r.instLambda
      pushBound := r.pushBound
      instEmpty := r.instEmpty
      emptyBound := r.emptyBound
      boundNeutral := fun α Γ x h => by
        rw [r.boundRecognizer] at h
        exact exact_BoundNeutral (sourceBody A.presentation c) α Γ x h
      boundStep := r.boundStep
      instHead := r.instHead
      constructorFact := exact_ConstructorFactFromRows S K W A c P Q N constructorRows
      lambdaReducts := exact_LambdaReductsFromRows S K W A L₀ U c bt guard joined lambdaRows }

theorem exact_AllTermsFromOpenRows : AllTermsFromOpenRows := by
  intro S K W A L₀ U c closed guard joined general close P Q N bt r
  exact close (exact_TypedComputabilityFromSubstitution S K W A L₀ U c P guard joined
    (exact_SubstitutionRowsFromOpenRows S K W A L₀ U c closed guard joined general P Q N bt r))

#print axioms exact_SubstitutionRowsFromOpenRows
#print axioms exact_AllTermsFromOpenRows

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneOpenRowsProofV2
