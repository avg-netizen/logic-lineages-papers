module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatSourceTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelRawReportProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticStatRootChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticRawWitnessCodeChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticTermCodeChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFieldAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticReplacementCodeProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowApplicationDomainProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowNumberedDomainProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowPrimitiveWitnessChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowPreservationGuardProof
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatSourceProofV1

open NumberedWindowApplicationDomainProof (annotation)
open NumberedWindowArithmeticFieldAlgorithmChecks (exact_ExactTaggedNodeCodec)
open NumberedWindowArithmeticMarkRootTargets (rootOn)
open NumberedWindowArithmeticPathCheckBits (between)
open NumberedWindowArithmeticRawRootCode (decodeReplacement encodeReplacement encodeRoot)
open NumberedWindowArithmeticRawWitnessCode (encodeWitness)
open NumberedWindowArithmeticRawWitnessCodeChecks (exact_RawRootWitnessCodec)
open NumberedWindowArithmeticReplacementCodeProof (partSound)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticStatRootChecks (exact_ExactStatRoot exact_RejectedStatPartition)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowArithmeticTermCodeChecks (exact_TermCodec)
open NumberedWindowAtomicRawStepFieldProof (codeOfNode)
open NumberedWindowDomain (InWindow BaseTyped)
open NumberedWindowNumberedDomainProof (parts ArgsGuard)
open NumberedWindowPreservationGuardProof (ordinaryParts consParts)
open NumberedWindowPrimitiveWitnessBits (ReplacementWitness)
open NumberedWindowPrimitiveWitnessChecks (exact_SuppliedReplacementBit)
open NumberedWindowPrimitiveWitnessTargets (SuppliedReplacementMatrix)
open NumberedWindowRawWitnessRootBits (rootBit)
open NumberedWindowStatAlgorithm (readPartition)
open NumberedWindowStatRootAlgorithm (stat)
open NumberedWindowSyntax (NTerm NArgs)
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelRawReportProofV1
  (exact_LabelRootPayloads exact_TypedRawLabelEndpoints)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatPartitionTargetsV1 (statPart)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatSourceTargetsV1

private theorem statData (S : Spine.Signature) (K : List Ty) (q r : NTerm) (part : ReplacementWitness)
    (held : rootOn S K (.stat part) (encodeTerm q) (encodeTerm r) = true) :
    ∃ f g k bs es target, q = .numbered f g.result (k+1) bs es ∧ r = .ordinary g target ∧
      SuppliedReplacementMatrix bs target part := by
  simp only [rootOn,between,exact_TermCodec.2.1,exact_RawRootWitnessCodec.2.1] at held
  cases q <;> simp only [rootBit,Bool.false_eq_true] at held
  rename_i f τ label bs es
  cases label with
  | zero => cases held
  | succ k =>
    cases r <;> simp only [rootBit,Bool.false_eq_true] at held
    rename_i g target
    simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] at held
    obtain ⟨same,_,_,partition⟩ := held
    subst τ
    exact ⟨f,g,k,bs,es,target,rfl,rfl,(exact_SuppliedReplacementBit bs target part).mp partition⟩

private theorem typedMember {S K C} (qs : NArgs) {types : List Ty}
    (typedArgs : BaseTyped C qs types) (guard : ArgsGuard S K qs) :
    ∀ q ∈ qs.toList, InWindow S K C q.type q := by
  cases qs with
  | nil => intro q absent; cases absent
  | cons q qs =>
    cases typedArgs with
    | cons hq hs =>
      obtain ⟨g,gs⟩ := consParts guard
      intro a present
      have found : a ∈ q :: qs.toList := present
      obtain rfl | tail := List.mem_cons.mp found
      · exact ⟨(annotation hq).symm ▸ hq,g⟩
      · exact typedMember qs hs gs a tail
termination_by sizeOf qs

theorem exact_OriginalStatSource : OriginalStatSource := by
  intro S K cv tv ctx ty q w r cvFit tvFit raw scope trigger
  obtain ⟨payload,fields,envelope,rule,len⟩ := exact_LabelRootPayloads 4 1 ctx ty q w r trigger
  obtain ⟨Γ,τ,q₀,r₀,ctxEq,tyEq,qEq,rEq,qTyped,rTyped,leaf⟩ :=
    exact_TypedRawLabelEndpoints S K cv tv ctx ty q w r payload cvFit tvFit raw scope envelope
  rcases fields with _ | ⟨code,_ | ⟨_,_⟩⟩ <;> simp at len
  have bits : ((readPartition code).isSome && stat S.entries (fixed S K).window.2 code q r) = true := by
    simpa only [NumberedWindowConcreteCheckers.root,NumberedWindowRootDispatchAlgorithm.check,
      rule,Option.any_some,NumberedWindowRootDispatchAlgorithm.parts,
      NumberedWindowRootDispatchAlgorithm.fixed] using leaf
  simp only [Bool.and_eq_true] at bits
  have accepted := bits.2
  cases found : decodeReplacement code with
  | none =>
    have error := exact_RejectedStatPartition S K code found q r
    change stat S.entries (NumberedWindowAdmissionTargets.window S K).2 code q r = true at accepted
    rw [error] at accepted
    cases accepted
  | some part =>
    have repr : code = encodeReplacement part := (partSound code part found).symm
    have root : rootOn S K (.stat part) (encodeTerm q₀) (encodeTerm r₀) = true := by
      rw [← exact_ExactStatRoot S K part,← repr,← qEq,← rEq]
      exact accepted
    obtain ⟨f,g,k,bs,es,target,rfl,rfl,partition⟩ := statData S K q₀ r₀ part root
    have same : g.result = τ := annotation rTyped.1
    subst τ
    have witness : w = encodeWitness (.root (.stat part)) := by
      rw [codeOfNode envelope,codeOfNode rule,repr,encodeWitness,exact_ExactTaggedNodeCodec.1,
        encodeRoot,exact_ExactTaggedNodeCodec.1]
    refine ⟨Γ,f,g,k,bs,es,target,part,ctxEq,tyEq,qEq,rEq,witness,qTyped,rTyped,partition,?_⟩
    obtain ⟨base,_,_,baseGuard,_⟩ := parts qTyped
    obtain ⟨after,_,afterGuard⟩ := ordinaryParts rTyped
    have retained (a : NTerm) (h : a ∈ part.kept) :=
      typedMember bs base baseGuard a (partition.1.mem_iff.mpr (List.mem_append_left _ h))
    have removed (a : NTerm) (h : a ∈ part.removed) :=
      typedMember bs base baseGuard a (partition.1.mem_iff.mpr (List.mem_append_right _ h))
    have inserted (a : NTerm) (h : a ∈ part.added) :=
      typedMember target after afterGuard a (partition.2.1.mem_iff.mpr (List.mem_append_right _ h))
    intro side
    exact Fin.cases retained (Fin.cases removed (Fin.cases inserted (fun k => Fin.elim0 k))) side

#print axioms exact_OriginalStatSource

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatSourceProofV1
