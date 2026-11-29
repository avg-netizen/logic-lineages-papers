module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowLexicalProgramProof
import LogicLineages.OrdinalComparison.TerminationOrdering.NumberedListCodecPrimrecProof
import LogicLineages.ComputabilityKnowledge.GorbowPRProgramProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalFallbackProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open NumberedListCodecPrimrecProof (encoderPrimitive)
open NumberedWindowLexicalAlgorithm (Requirement requirements)
open NumberedWindowLexicalProgramProof (reqPrim)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalFitTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1

theorem exact_LexicalOffLayoutFallback : ∃ fallback : Program 1, OffLayoutRequirementFit fallback := by
  let entries : List (Nat × Nat) → List Nat := List.map fun p => Nat.pair p.1 p.2
  have pairPrim : Primrec (fun p : (List (Nat × Nat)) × (Nat × Nat) => Nat.pair p.2.1 p.2.2) :=
    Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have entriesPrim : Primrec entries :=
    Primrec.list_map Primrec.id pairPrim.to₂
  have codePrim : Primrec requirementCode := encoderPrimitive.comp entriesPrim
  have positivePrim : Primrec positiveRequirementCode := by
    apply (Primrec.cond (Primrec.fst : Primrec (Prod.fst : Requirement → Bool))
      (Primrec.succ.comp (codePrim.comp Primrec.snd)) (Primrec.const 0)).of_eq
    rintro ⟨flag,need⟩
    cases flag <;> rfl
  let f (v : List.Vector Nat 1) := positiveRequirementCode (requirements v.head).1
  have primitive : Primrec f :=
    positivePrim.comp (Primrec.fst.comp (reqPrim.comp Primrec.vector_head))
  obtain ⟨fallback,fit⟩ := Proof.allPrimitiveFunctions 1 f primitive
  exact ⟨fallback,fun raw _ => fit (raw ::ᵥ nil)⟩

#print axioms exact_LexicalOffLayoutFallback

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalFallbackProofV1
