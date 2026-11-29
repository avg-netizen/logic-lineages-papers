module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeColumnStepTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeStepDataProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoStepDataProof
import LogicLineages.PersistentMarking.NumberedWindowRawExchangeVerticesCodecProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof

/-! All-input term-column evaluation for each of the original exchange branches.
Frozen target SHA-256 `ab9bf5ff24fa321adc9654044488217ac33ea2b1a25b378a485e42d3149eca6b`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermNumericProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (conjunction branch)
open InternalAcceptanceCalibrationProof (evalBranch)
open NumberedWindowAnnotationAlgorithm (declaration)
open NumberedWindowExchangeAlgorithm (termNext parts table)
open NumberedWindowExchangeAtoms (HeadPairs allowed bag)
open NumberedWindowFieldAlgorithm (unpackNode)
open NumberedWindowPairAlgorithm (decode pair)
open NumberedWindowRawExchangeVerticesCodecProof (decoded childKeyLt getFieldLt)
open NumberedWindowInternalAuxExchangeMemoStepTargets (unaryAfter binaryAfter rawSource rawTarget)
open NumberedWindowInternalAuxExchangeMemoStepDataProof (args foundKey unaryValue binaryValue)
open NumberedWindowInternalSparsePathEnvelope (run)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangeColumnStepTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeStepDataProofV1

private theorem branchAt (i old tag a b : Nat) (yes next : Program 4)
    (ha : evaluate rawSource (args i old) = a) (hb : evaluate rawTarget (args i old) = b) :
    evaluate (branch (conjunction (tagAt tag rawSource) (tagAt tag rawTarget)) next yes) (args i old) =
      if (unpackNode a).any (fun row => row.1 == tag) && (unpackNode b).any (fun row => row.1 == tag)
      then evaluate yes (args i old) else evaluate next (args i old) := by
  let p := (unpackNode a).any (fun row => row.1 == tag)
  let q := (unpackNode b).any (fun row => row.1 == tag)
  have move₁ : evaluate (tagAt tag rawSource) (args i old) = p.toNat := by
    rw [exchangeTagValue,ha]
  have move₂ : evaluate (tagAt tag rawTarget) (args i old) = q.toNat := by
    rw [exchangeTagValue,hb]
  rw [evalBranch,exchangeAndValue _ _ _ p q move₁ move₂]
  change (if (p && q).toNat = 0 then _ else _) = if p && q then _ else _
  cases p <;> cases q <;> rfl

private theorem matchingValue (hp : HeadPairs) (H : Program 2) (D : Program 1) (B : Program 2)
    (heads : ExchangeHeadFit hp H) (decl : DeclarationTypeFit D) (bags : ExchangeBagFit B)
    (i old a b tag : Nat) (fs gs : List Nat)
    (key : decode (i+1) = some (a,b)) (oldRows : ExchangeEarlier hp i old)
    (ha : unpackNode a = some (tag,fs)) (hb : unpackNode b = some (tag,gs)) :
    let atTag : Program 4 := if tag = 2 then exchangeLambda else if tag = 4 then exchangeOrdinary H D B
      else if tag = 5 then exchangeNumbered H B else if tag = 6 then exchangeAuxiliary
      else InternalAcceptance.constantZero 4
    evaluate atTag (args i old) = (parts hp (table hp (i+1)) tag tag fs gs).toNat := by
  intro atTag
  obtain ⟨_,aRead,bRead⟩ := foundKey i old a b key
  let xs := args i old
  have left (j : Nat) : evaluate (sourceField j) xs = fs.getD j 0 :=
    exchangeFieldValue rawSource xs a tag fs j aRead ha
  have right (j : Nat) : evaluate (targetField j) xs = gs.getD j 0 :=
    exchangeFieldValue rawTarget xs b tag gs j bRead hb
  have equal (j : Nat) : evaluate (equalField j) xs = (fs.getD j 0 == gs.getD j 0).toNat :=
    exchangeEqualityValue _ _ _ _ _ (left j) (right j)
  have child (terms : Bool) (j : Nat) :
      let bit := (table hp (i+1)).getD (pair (fs.getD j 0) (gs.getD j 0)) (false,false)
      evaluate (relatedField terms j) xs = (if terms then bit.1 else bit.2).toNat := by
    have smaller : pair (fs.getD j 0) (gs.getD j 0) < i+1 := by
      rw [← (decoded key).1]
      exact childKeyLt (getFieldLt ha j) (Nat.le_of_lt (getFieldLt hb j))
    exact exchangeRelatedValue hp i old _ _ _ _ (left j) (right j) smaller oldRows terms
  have headBit : evaluate (binaryAfter H (sourceField 0) (targetField 0)) xs =
      (allowed hp (fs.getD 0 0) (gs.getD 0 0)).toNat := by
    rw [binaryValue,left,right,heads]
  have declBit : evaluate (binaryAfter InternalEqualityTest.equalityTest
        (unaryAfter D (sourceField 0)) (unaryAfter D (targetField 0))) xs =
      ((declaration (fs.getD 0 0)).1 == (declaration (gs.getD 0 0)).1).toNat := by
    apply exchangeEqualityValue
    · rw [unaryValue,left,run,decl]
    · rw [unaryValue,right,run,decl]
  have bagBit (j : Nat) : evaluate (binaryAfter B (sourceField j) (targetField j)) xs =
      (bag (fs.getD j 0) (gs.getD j 0)).toNat := by
    rw [binaryValue,left,right,bags]
  by_cases l : tag = 2
  · subst tag
    simp only [atTag,if_true,parts,bne_self_eq_false,Bool.false_eq_true,if_false,exchangeLambda]
    exact exchangeAndValue _ _ _ _ _ (equal 0) (child true 1)
  · by_cases o : tag = 4
    · subst tag
      simp only [atTag,show (4 : Nat) ≠ 2 by decide,if_false,if_true,parts,bne_self_eq_false,Bool.false_eq_true,exchangeOrdinary]
      have root := exchangeAndValue _ _ _ _ _ headBit (exchangeAndValue _ _ _ _ _ declBit (bagBit 1))
      have recursive := exchangeAndValue _ _ _ _ _ (equal 0) (child false 1)
      have both := exchangeEitherValue _ _ _ _ _ root recursive
      simpa only [Bool.and_assoc,Bool.false_eq_true,if_false] using both
    · by_cases n : tag = 5
      · subst tag
        simp only [atTag,show (5 : Nat) ≠ 2 by decide,show (5 : Nat) ≠ 4 by decide,
          if_false,if_true,parts,bne_self_eq_false,Bool.false_eq_true,exchangeNumbered]
        have openHead := exchangeAndValue _ _ _ _ _ headBit (exchangeAndValue _ _ _ _ _ (bagBit 3) (equal 4))
        have changeBase := exchangeAndValue _ _ _ _ _ (child false 3) (equal 4)
        have changeExtra := exchangeAndValue _ _ _ _ _ (equal 3) (child false 4)
        have keepHead := exchangeAndValue _ _ _ _ _ (equal 0)
          (exchangeEitherValue _ _ _ _ _ changeBase changeExtra)
        have inside := exchangeEitherValue _ _ _ _ _ openHead keepHead
        have group := exchangeAndValue _ _ _ _ _ (equal 1) (exchangeAndValue _ _ _ _ _ (equal 2) inside)
        simpa only [Bool.and_assoc,Bool.false_eq_true,if_false,if_true] using group
      · by_cases aux : tag = 6
        · subst tag
          simp only [atTag,show (6 : Nat) ≠ 2 by decide,show (6 : Nat) ≠ 4 by decide,
            show (6 : Nat) ≠ 5 by decide,if_false,if_true,parts,bne_self_eq_false,Bool.false_eq_true,exchangeAuxiliary]
          have onFn := exchangeAndValue _ _ _ _ _ (child true 2) (equal 3)
          have onArg := exchangeAndValue _ _ _ _ _ (equal 2) (child true 3)
          have alt := exchangeEitherValue _ _ _ _ _ onFn onArg
          have group := exchangeAndValue _ _ _ _ _ (equal 0) (exchangeAndValue _ _ _ _ _ (equal 1) alt)
          simpa only [Bool.and_assoc,Bool.false_eq_true,if_false,if_true] using group
        · dsimp only [atTag]
          rw [if_neg l,if_neg o,if_neg n,if_neg aux]
          unfold parts
          simp only [bne_self_eq_false,Bool.false_eq_true,if_false]
          match tag, l, o, n, aux with
          | 0, _, _, _, _ | 1, _, _, _, _ | 3, _, _, _, _ | k+7, _, _, _, _ => rfl

theorem exact_ExchangeTermStepFit : ExchangeTermStepFit := by
  intro hp H D B heads decl bags i old a b key rows
  obtain ⟨_,aRead,bRead⟩ := foundKey i old a b key
  unfold exchangeTermStage
  simp only [exchangeTermRoute,branchAt _ _ _ _ _ _ _ aRead bRead,termNext]
  cases ha : unpackNode a with
  | none => simp [ha,Option.any] <;> rfl
  | some x =>
    obtain ⟨tag,fs⟩ := x
    cases hb : unpackNode b with
    | none => simp [ha,hb,Option.any] <;> rfl
    | some y =>
      obtain ⟨other,gs⟩ := y
      by_cases same : tag = other
      · subst other
        simp only [ha,hb,Option.any,Bool.and_self,beq_iff_eq]
        have stage := matchingValue hp H D B heads decl bags i old a b tag fs gs key rows ha hb
        by_cases h₂ : tag = 2
        · simpa only [if_pos h₂] using stage
        · by_cases h₄ : tag = 4
          · simpa only [if_neg h₂,if_pos h₄] using stage
          · by_cases h₅ : tag = 5
            · simpa only [if_neg h₂,if_neg h₄,if_pos h₅] using stage
            · by_cases h₆ : tag = 6
              · simpa only [if_neg h₂,if_neg h₄,if_neg h₅,if_pos h₆] using stage
              · simpa only [if_neg h₂,if_neg h₄,if_neg h₅,if_neg h₆] using stage
      · have falsePair (k : Nat) : ((tag == k) && (other == k)) = false := by
          by_contra possible
          have both := Bool.and_eq_true_iff.mp (Bool.eq_true_of_not_eq_false possible)
          exact same ((beq_iff_eq.mp both.1).trans (beq_iff_eq.mp both.2).symm)
        simp [ha,hb,Option.any,falsePair,parts,same] <;> rfl

#print axioms exact_ExchangeTermStepFit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermNumericProofV1
