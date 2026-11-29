module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLambdaExchangeTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowAtomicApplicationTableProof
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaProvenanceProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLambdaExchangeEquationProofV1

open NumberedWindowPairAlgorithm (pair)
open NumberedWindowFieldAlgorithm (packNode unpackNode)
open NumberedWindowExchangeAtoms (HeadPairs)
open NumberedWindowExchangeAlgorithm (bits row table termNext parts)
open NumberedWindowSyntaxAlgorithm (syntaxBits)
open NumberedWindowAtomicApplicationTableProof (childRow rowAt)
open NumberedWindowAtomicRawStepFieldProof (nodePacked)
open NumberedWindowInternalCoverLambdaProvenanceProof (exact_CoverLambdaSourceProvenance)
open Paper16AccessibilityMilestoneBetaInstanceTransportLambdaExchangeTargetsV2

theorem exact_LiteralLambdaExchangeEquation : LiteralLambdaExchangeEquation := by
  intro hp dom child dom' child' left right
  have atChild : (table hp (pair left right)).getD (pair child child') (false,false) =
      row hp child child' :=
    childRow hp 2 2 [dom,child] [dom',child'] child child' (by simp) (by simp)
  have leftRead : unpackNode left = some (2,[dom,child]) := nodePacked 2 [dom,child]
  have rightRead : unpackNode right = some (2,[dom',child']) := nodePacked 2 [dom',child']
  have recurrence : (row hp left right).1 = ((dom == dom') && (row hp child child').1) := by
    rw [rowAt,termNext]
    have decoded : parts hp (table hp (pair left right)) 2 2 [dom,child] [dom',child'] =
        ((dom == dom') && ((table hp (pair left right)).getD (pair child child') (false,false)).1) := by
      rfl
    simpa only [leftRead,rightRead,Option.any_some,decoded,atChild]
  obtain ⟨_,leftSyntax,_⟩ := exact_CoverLambdaSourceProvenance left dom child leftRead
  obtain ⟨_,rightSyntax,_⟩ := exact_CoverLambdaSourceProvenance right dom' child' rightRead
  apply Bool.eq_iff_iff.mpr
  simp only [bits,recurrence,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨leftValid,rightValid⟩,same,checked⟩
    exact ⟨⟨⟨leftValid,rightValid⟩,same⟩,⟨⟨(leftSyntax.mp leftValid).2,
      (rightSyntax.mp rightValid).2⟩,checked⟩⟩
  · rintro ⟨⟨⟨leftValid,rightValid⟩,same⟩,_,checked⟩
    exact ⟨⟨leftValid,rightValid⟩,same,checked⟩

theorem exact_LiteralLambdaExchangeReject : LiteralLambdaExchangeReject := by
  intro hp dom child raw notLambda
  have leftRead := nodePacked 2 [dom,child]
  cases parse : unpackNode raw with
  | none =>
    have absent : (row hp (packNode 2 [dom,child]) raw).1 = false := by
      rw [rowAt]
      simp [termNext,leftRead,parse]
    simp [bits,absent]
  | some tagged =>
    obtain ⟨tag,fields⟩ := tagged
    by_cases other : tag = 2
    · subst tag
      have arity := notLambda fields parse
      have rejected : (syntaxBits raw).1 = false := by
        simp only [syntaxBits,NumberedWindowSyntaxAlgorithm.termNext,parse,Option.any_some]
        rcases fields with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩
        · rfl
        · rfl
        · exact False.elim (arity rfl)
        · rfl
      simp [bits,rejected]
    · have different : (row hp (packNode 2 [dom,child]) raw).1 = false := by
        rw [rowAt]
        simp [termNext,leftRead,parse,parts,Ne.symm other]
      simp [bits,different]

#print axioms exact_LiteralLambdaExchangeEquation
#print axioms exact_LiteralLambdaExchangeReject

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLambdaExchangeEquationProofV1
