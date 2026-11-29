module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadTargetsV2
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticAnnotationProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowHeadEnumerationChecks

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadGrammarProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowArithmeticHeadCode (encodeHead)
open NumberedWindowArithmeticAnnotationProof
open NumberedWindowHeadEnumerationTargets (admittedHeads)
open NumberedWindowHeadEnumerationChecks (exact_AdmittedHeadEnumeration)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadTargetsV2

theorem exact_FixedHeadResultGrammar : FixedHeadResultGrammar := by
  intro S K Decl fit n found
  change n ∈ (admittedHeads S K).map encodeHead at found
  obtain ⟨f, admitted,rfl⟩ := List.mem_map.mp found
  have domain := ((exact_AdmittedHeadEnumeration S K).2 f).mp admitted
  have top : f.result ∈ TypeSupport.subtypes f.result := by
    cases f.result <;> simp [TypeSupport.subtypes]
  have uses : f.result ∈ DecisionInventory.declaration f :=
    List.mem_append_left _ top
  have accepted := domain.2 f.result uses
  change evaluate Decl (encodeHead f ::ᵥ nil) ∈ K.map encodeTy
  rw [fit,NumberedWindowArithmeticAnnotationProof.head]
  exact List.mem_map.mpr ⟨f.result,accepted,rfl⟩

#print axioms exact_FixedHeadResultGrammar

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadGrammarProofV1
