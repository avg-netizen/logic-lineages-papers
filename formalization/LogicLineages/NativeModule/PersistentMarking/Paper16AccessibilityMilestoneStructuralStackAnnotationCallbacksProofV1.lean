module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowAnnotationProgramProof
import LogicLineages.PersistentMarking.NumberedWindowFieldProgramProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkLeafNumericProofV1

/-! Select the original annotation fallback and the declaration readers.
Frozen target SHA-256 `9abab2b6ddb05a264504ec839ea31d39fcdaa45a46d56599b024add3c8625b71`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationCallbacksProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open NumberedWindowAnnotationAlgorithm (annotations declaration)
open NumberedWindowAnnotationProgramProof (annotationPrim)
open NumberedWindowHeadDeclarationPrograms (declarationPrim)
open NumberedWindowFieldProgramProof (fields)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkLeafNumericProofV1 (exact_LiteralHeadResultProgram)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1

theorem exact_OriginalAnnotationCallbacks : OriginalAnnotationCallbacks := by
  obtain ⟨F,fitF⟩ := (GorbowPRProgram.Proof.unaryCorrespondence _).mp (Primrec.fst.comp annotationPrim)
  obtain ⟨D,fitD⟩ := exact_LiteralHeadResultProgram
  obtain ⟨Pack,fitPack⟩ := fields.1
  obtain ⟨As,fitAs⟩ := (GorbowPRProgram.Proof.unaryCorrespondence _).mp
    (Primrec.encode.comp (Primrec.snd.comp declarationPrim))
  let DA : Program 1 := .composition Pack (fun _ : Fin 1 => As)
  refine ⟨F,D,DA,fitF,fitD,?_⟩
  intro f
  change evaluate Pack (List.Vector.ofFn (fun _ : Fin 1 => evaluate As (f ::ᵥ nil))) = _
  rw [fitAs]
  change evaluate Pack (Encodable.encode (declaration f).2 ::ᵥ nil) = _
  exact fitPack (declaration f).2

#print axioms exact_OriginalAnnotationCallbacks

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationCallbacksProofV1
