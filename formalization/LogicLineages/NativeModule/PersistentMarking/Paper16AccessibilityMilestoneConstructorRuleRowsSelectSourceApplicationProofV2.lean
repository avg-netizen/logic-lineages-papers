module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectSourceApplicationTargetsV2
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowAddressApplicationChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticLeastClassChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowApplicationDomainProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectSourceApplicationProofV2

open NumberedWindowAddressApplication (application)
open NumberedWindowAddressApplicationChecks (exact_DecodedApplication exact_ClassApplication)
open NumberedWindowApplicationDomainProof (annotation appEq)
open NumberedWindowArithmeticClassAddress (encodeAddress)
open NumberedWindowArithmeticLeastClass (finiteC leastCode)
open NumberedWindowArithmeticLeastClassChecks (exact_LeastCodeSpecification)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowConstructorArgumentAddresses (slot Slots)
open NumberedWindowDomain (InWindow)
open NumberedWindowExternalApplication (appCarrier appClass)
open NumberedWindowPathWitnessTargets (ActualCodeAt)
open NumberedWindowSimulationData (WindowCarrier classOf)
open NumberedWindowSyntax (NTerm NArgs applications)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectApplicationNumericTargetsV1 (addressedApplications)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectSourceApplicationTargetsV2

private theorem typedSlot (S : Spine.Signature) (K Γ : List Ty) (τ : Ty) (q : NTerm) (code : Nat)
    (asType : InWindow S K (finiteC Γ) τ q) (least : leastCode S K Γ τ q = some code) :
    slot S K Γ q = some (encodeAddress ⟨Γ,τ,code⟩) := by
  rw [slot,annotation asType.1,least]
  rfl

theorem exact_SelectAddressedApplications : SelectAddressedApplications := by
  intro S K Γ domains τ q n r closed hq hn result
  induction hn generalizing q with
  | nil =>
    have same : q = r := Option.some.inj result
    subst r
    obtain ⟨u,_,least,_⟩ := exact_LeastCodeSpecification S K Γ τ q closed hq
    have chosen := typedSlot S K Γ τ q u hq least
    exact ⟨encodeAddress ⟨Γ,τ,u⟩,[],encodeAddress ⟨Γ,τ,u⟩,chosen,rfl,chosen,rfl⟩
  | cons ha _ ih =>
    let fn : WindowCarrier S K (finiteC Γ) _ := ⟨q,hq⟩
    let arg : WindowCarrier S K (finiteC Γ) _ := ⟨_,ha⟩
    let next := appCarrier closed fn arg
    have hTail := (appEq hq.1 ha.1 _).symm.trans result
    obtain ⟨later,rest,output,step,slots,resultSlot,fold⟩ := ih next.val next.property hTail
    obtain ⟨a,_,leastA,_⟩ := exact_LeastCodeSpecification S K Γ _ fn.val closed fn.property
    obtain ⟨b,_,leastB,_⟩ := exact_LeastCodeSpecification S K Γ _ arg.val closed arg.property
    obtain ⟨c,_,leastC,_⟩ := exact_LeastCodeSpecification S K Γ _ next.val closed next.property
    have asFn := typedSlot S K Γ _ fn.val a fn.property leastA
    have asArg := typedSlot S K Γ _ arg.val b arg.property leastB
    have asNext := typedSlot S K Γ _ next.val c next.property leastC
    have chosen : encodeAddress ⟨Γ,_,c⟩ = later := Option.some.inj (asNext.symm.trans step)
    let fnAddress := encodeAddress ⟨Γ,fn.val.type,a⟩
    let argAddress := encodeAddress ⟨Γ,arg.val.type,b⟩
    have arrowType : fn.val.type = .arrow _ _ := annotation fn.property.1
    have domainType := annotation arg.property.1
    have applies : application (fixed S K) fnAddress argAddress = some later := by
      unfold fnAddress argAddress
      rw [arrowType,domainType,exact_DecodedApplication]
      apply (exact_ClassApplication S K Γ _ _ closed (classOf fn) (classOf arg) a b
        ⟨fn,rfl,leastA⟩ ⟨arg,rfl,leastB⟩ later).mpr
      exact ⟨c,chosen.symm,⟨next,rfl,leastC⟩⟩
    have first : slot S K Γ q = some fnAddress := by
      unfold fnAddress
      simpa only [arrowType,Spine.ArrowPrefix,fn] using asFn
    have member : slot S K Γ arg.val = some argAddress := by
      unfold argAddress
      simpa only [domainType] using asArg
    refine ⟨fnAddress,argAddress :: rest,output,first,?_,resultSlot,?_⟩
    · unfold Slots at slots ⊢
      rw [NArgs.toList,List.map_cons,List.map_cons,member,slots]
    · rw [addressedApplications,applies]
      exact fold

#print axioms exact_SelectAddressedApplications

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectSourceApplicationProofV2
