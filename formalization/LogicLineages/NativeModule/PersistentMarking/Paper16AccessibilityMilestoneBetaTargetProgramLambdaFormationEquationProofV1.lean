module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLambdaFormationTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLexicalSourceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLexicalDischargeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaProvenanceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLambdaFormationEquationProofV1

open NumberedWindowScalarAlgorithm (Settings admitted)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowAnnotationAlgorithm (arrow annotations)
open NumberedWindowFieldAlgorithm (unpack unpackNode)
open NumberedWindowLexicalAlgorithm (requirements typed holds binder)
open NumberedWindowAddressAlgorithm (typeBit)
open NumberedWindowSyntaxAlgorithm (syntaxBits)
open NumberedWindowAdmissionAlgorithm (bits rawBits)
open NumberedWindowInternalSparseTypedRawTargets (packedWindow)
open NumberedWindowInternalAuxWindowMemoTargets (intrinsicWindow intrinsicType typeGuard)
open NumberedWindowInternalCoverLambdaProvenanceProof (exact_CoverLambdaSourceProvenance)
open NumberedWindowInternalCoverLambdaLexicalDischargeProof (exact_CoverRawLexicalBinder)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (cellAt splitUnpack)
open Paper16AccessibilityMilestoneBetaTargetProgramLambdaFormationTargetsV2

private theorem previous {X : Type} (tab : Nat → List X) (row : Nat → X)
    (init : tab 0 = []) (step : ∀ n, tab (n+1) = tab n ++ [row n]) :
    ∀ {i n : Nat}, i < n → (tab n)[i]? = some (row i) := by
  have length (n : Nat) : (tab n).length = n := by
    induction n with
    | zero => rw [init]; rfl
    | succ n ih => simp only [step,List.length_append,List.length_cons,List.length_nil,zero_add,ih]
  intro i n small
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases before : i < n
    · have within : i < (tab n).length := by
        rw [length n]
        exact before
      rw [step n,List.getElem?_append_left (l₁ := tab n) (l₂ := [row n]) within]
      exact ih before
    · have last : i = n := by omega
      subst i
      rw [step]
      simpa only [length] using (List.getElem?_concat_length (l := tab n) (a := row n))

private theorem oldAnn {i n : Nat} (small : i < n) :
    (NumberedWindowAnnotationAlgorithm.table n).getD i default = annotations i := by
  rw [List.getD_eq_getElem?_getD,previous NumberedWindowAnnotationAlgorithm.table annotations rfl
    (fun _ => rfl) small]
  rfl

private theorem oldLex {i n : Nat} (small : i < n) :
    (NumberedWindowLexicalAlgorithm.table n).getD i default = requirements i := by
  rw [List.getD_eq_getElem?_getD,previous NumberedWindowLexicalAlgorithm.table requirements rfl
    (fun _ => rfl) small]
  rfl

private theorem oldAdm (s : Settings) {i n : Nat} (small : i < n) :
    (NumberedWindowAdmissionAlgorithm.table s.window n).getD i (false,false) = rawBits s.window i := by
  rw [List.getD_eq_getElem?_getD,previous (NumberedWindowAdmissionAlgorithm.table s.window)
    (rawBits s.window) rfl (fun _ => rfl) small]
  rfl

theorem exact_LiteralLambdaWindowEquation : LiteralLambdaWindowEquation := by
  intro s ctx raw domain child parsed
  obtain ⟨small,syntaxParts,_⟩ := exact_CoverLambdaSourceProvenance raw domain child parsed
  have d₀ : ([domain,child] : List Nat).getD 0 0 = domain := rfl
  have d₁ : ([domain,child] : List Nat).getD 1 0 = child := rfl
  have annotation : intrinsicType raw = arrow domain (intrinsicType child) := by
    simp only [intrinsicType,annotations,NumberedWindowAnnotationAlgorithm.termNext,parsed,Option.map_some,
      Option.getD_some,NumberedWindowAnnotationAlgorithm.termParts,d₀,d₁,oldAnn small]
  have req : (requirements raw).1 = binder domain (requirements child).1 := by
    simp only [requirements,NumberedWindowLexicalAlgorithm.termNext,parsed,Option.map_some,
      Option.getD_some,NumberedWindowLexicalAlgorithm.termParts,d₀,d₁,oldLex small]
  have admittedRow : (rawBits s.window raw).1 =
      (s.window.1.contains (arrow domain (intrinsicType child)) &&
        s.window.1.contains domain && (rawBits s.window child).1) := by
    simp only [rawBits,NumberedWindowAdmissionAlgorithm.termNext,parsed,Option.any_some,
      NumberedWindowAdmissionAlgorithm.termParts,d₀,d₁,oldAdm s small,intrinsicType]
  have packed : packedWindow s ctx (intrinsicType raw) raw =
      (typeGuard s domain && s.window.1.contains (arrow domain (intrinsicType child)) &&
        packedWindow s (pair domain ctx+1) (intrinsicType child) child) := by
    have pushed := splitUnpack (cellAt domain ctx)
    unfold packedWindow
    rw [pushed]
    cases hctx : unpack ctx with
    | none => simp
    | some g =>
      simp only [Option.any_some,Option.map_some]
      apply Bool.eq_iff_iff.mpr
      have lexical := exact_CoverRawLexicalBinder g domain (requirements child).1
      simp only [admitted,typed,bits,intrinsicType,beq_self_eq_true,Bool.and_true,req,
        lexical,admittedRow,typeGuard,Bool.and_eq_true,syntaxParts]
      simp only [and_assoc,and_left_comm,and_comm,and_self_left]
  rw [intrinsicWindow,packed,annotation]

#print axioms exact_LiteralLambdaWindowEquation

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLambdaFormationEquationProofV1
