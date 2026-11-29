module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatInsertionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatPathProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticClassAddressProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticPathCodeChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowPreservationReplacementProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowPrimitiveWitnessChecks

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatInsertionProofV1

open NumberedWindowArithmeticAllContextBits (addressRSBit)
open NumberedWindowArithmeticClassAddress (encodeAddress)
open NumberedWindowArithmeticClassAddressProof (round)
open NumberedWindowArithmeticDirectMultisetBits (InsertedOccurrence)
open NumberedWindowArithmeticPathCheckBits (positiveClassPathCodeBit)
open NumberedWindowArithmeticPathCode (encodeClassPath)
open NumberedWindowArithmeticPathCodeChecks (exact_ClassPathListCodec)
open NumberedWindowConstructorArgumentAddresses (slot)
open NumberedWindowPreservationReplacementProof (decrease)
open NumberedWindowPrimitiveWitnessBits (markBit)
open NumberedWindowPrimitiveWitnessChecks (exact_LiteralMarkBit)
open NumberedWindowRules (MarkDecrease)
open NumberedWindowSyntax (NTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelProofV1 (exact_StatPathWithinFuel)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatInsertionTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsStatPathProofV1 (exact_StatReplacementPath)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatPathTargetsV1 (addressEdges markEdges)

private theorem firstDominator (removed : List NTerm) (a : NTerm)
    (found : ∃ b ∈ removed, MarkDecrease b a) :
    ∃ b, removed.find? (fun b => markBit b a) = some b ∧ b ∈ removed ∧ MarkDecrease b a := by
  induction removed with
  | nil =>
    obtain ⟨b,empty,_⟩ := found
    cases empty
  | cons b rest ih =>
    cases read : markBit b a with
    | true =>
      exact ⟨b,by simp [List.find?,read],List.mem_cons_self,(exact_LiteralMarkBit b a).mp read⟩
    | false =>
      have next : ∃ x ∈ rest, MarkDecrease x a := by
        obtain ⟨x,inList,lower⟩ := found
        rcases List.mem_cons.mp inList with equal | inTail
        · subst x
          have impossible := (exact_LiteralMarkBit b a).mpr lower
          rw [read] at impossible
          cases impossible
        · exact ⟨x,inTail,lower⟩
      obtain ⟨x,chosen,member,lower⟩ := ih next
      exact ⟨x,by simp [List.find?,read,chosen],List.mem_cons_of_mem _ member,lower⟩

theorem exact_StatInsertionChoice : StatInsertionChoice := by
  intro S K Γ removed a cap closed typed rawBounds targetBound exists_
  obtain ⟨b,chosen,present,step⟩ := firstDominator removed a exists_
  have before := typed b present
  have sameType := (decrease (S := S) closed step).1
  obtain ⟨src,dst,hops,bCode,aCode,path,_,positive⟩ :=
    exact_StatReplacementPath S K Γ b.type b a closed before step
  let i := encodeAddress ⟨Γ,b.type,src⟩
  let j := encodeAddress ⟨Γ,b.type,dst⟩
  let w := encodeClassPath hops
  let e : InsertedOccurrence := ⟨j,i,w⟩
  have old : slot S K Γ b = some i := by rw [slot,bCode]; rfl
  have new : slot S K Γ a = some j := by rw [slot,sameType,aCode]; rfl
  have built : statInsertion S K Γ removed a = some e := by
    unfold statInsertion
    rw [chosen]
    change (do
      let source ← slot S K Γ b
      let target ← slot S K Γ a
      let walk ← addressEdges S K Γ b.type (markEdges b a)
      pure (⟨target,source,encodeClassPath walk⟩ : InsertedOccurrence)) = some e
    rw [old,new,path] <;> rfl
  refine ⟨e,b,built,present,old,new,?_,?_⟩
  · change addressRSBit S K i w j = true
    simpa only [i,j,w,addressRSBit,round,decide_true,Bool.true_and,positiveClassPathCodeBit,
      exact_ClassPathListCodec.2.1] using positive
  · exact exact_StatPathWithinFuel S K Γ b.type b a cap hops closed before step
      (rawBounds b present) targetBound path

#print axioms exact_StatInsertionChoice

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatInsertionProofV1
