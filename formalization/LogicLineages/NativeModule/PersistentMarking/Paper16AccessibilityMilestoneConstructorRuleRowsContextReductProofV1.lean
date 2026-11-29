module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextReductTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextArgumentsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsNeutralProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextReductProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
  (conjunctReport eitherReport stationaryCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2 (atEndpointRecover)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms lexBelow)
open Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroProofV2 (eitherAcceptLeft eitherAcceptRight)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextArgumentsProofV1 (exact_ContextArgumentsComputable)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextArgumentsTargetsV1 (ArgumentBagStep)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextReductTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsNeutralProofV1 (exact_EarlierConstructorComputable)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR hyp wk)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (computableOn)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem baseEarlier (d : Program 3) (Q : ConstructorPrograms) (bf ef : Program 2)
    (y x : OTerm α) (held : Nonempty (Derivation B Γ (Accepted (baseStep d Q bf) y x))) :
    Nonempty (Derivation B Γ (Accepted (compareConstructors d Q bf ef) y x)) := by
  let eb := multisetEarlier d Q.base bf
  let ee := multisetEarlier d Q.extras ef
  let tail := conjunction (baseSame Q) (either labelEarlier (conjunction labelSame ee))
  have report := conjunctReport (rankSame Q) eb y x held
  have bases := eitherAcceptLeft eb tail (andR report)
  exact eitherAcceptRight (rankEarlier Q) (conjunction (rankSame Q) (either eb tail))
    (conjunctionAccept (rankSame Q) (either eb tail) ![y,x] (andL report) bases)

private theorem extrasEarlier (d : Program 3) (Q : ConstructorPrograms) (bf ef : Program 2)
    (y x : OTerm α) (held : Nonempty (Derivation B Γ (Accepted (extrasStep d Q ef) y x))) :
    Nonempty (Derivation B Γ (Accepted (compareConstructors d Q bf ef) y x)) := by
  let eb := multisetEarlier d Q.base bf
  let ee := multisetEarlier d Q.extras ef
  let labelTail := conjunction labelSame ee
  let labels := either labelEarlier labelTail
  let tail := conjunction (baseSame Q) labels
  have outer := conjunctReport (rankSame Q) (conjunction (baseSame Q) labelTail) y x held
  have inner := conjunctReport (baseSame Q) labelTail y x (andR outer)
  have label := eitherAcceptRight labelEarlier labelTail (andR inner)
  have base := eitherAcceptRight eb tail (conjunctionAccept (baseSame Q) labels ![y,x] (andL inner) label)
  exact eitherAcceptRight (rankEarlier Q) (conjunction (rankSame Q) (either eb tail))
    (conjunctionAccept (rankSame Q) (either eb tail) ![y,x] (andL outer) base)

theorem exact_ContextReductComputable : ContextReductComputable := by
  intro S K W A c P Q slot bf ef τ listed cases down headEq argumentEq baseEq extrasEq belowEq
    α Γ x y carrier typed args prior held
  let B := sourceBody A.presentation c
  let i := A.scalar
  let d := dCore A.scalar A.path permutation
  let types := K.map encodeTy
  let fuel : Bool → Program 2 := fun extra => if extra then ef else bf
  let cb := canonicalBaseStep d i slot types Q bf
  let ce := canonicalExtrasStep d i slot types Q ef
  let eb := multisetEarlier d Q.base bf
  let ee := multisetEarlier d Q.extras ef
  let ht := atEndpoint constructorHead 0
  let ss := scratchSame i slot types true
  let se := scratchEmpty i slot types true
  have finish {Δ : List (Formula α)}
      (kept : ∀ f ∈ Γ, f ∈ Δ)
      (head : D A.presentation c Δ (Accepted ht y x))
      (below : D A.presentation c Δ (Accepted (compareConstructors d Q bf ef) y x))
      (moves : ∀ extra, ArgumentBagStep A c slot extra (fuel extra) Δ y x) :
      D A.presentation c Δ (computableOn A τ y) := by
    have input := exact_ContextArgumentsComputable S K W A c P slot fuel argumentEq cases down
      α Δ x y (by obtain ⟨h⟩ := args; exact ⟨Derivation.weakening kept h⟩) moves
    have tag : D A.presentation c Δ (atom P.head y) := by
      rw [headEq]
      exact atEndpointRecover constructorHead 0 ![y,x] (suc z) head
    have earlier : D A.presentation c Δ (lexBelow Q y x) := by
      simpa only [lexBelow,belowEq,Accepted,d] using below
    exact exact_EarlierConstructorComputable S K W A c P Q τ listed α Δ x y
      (by obtain ⟨h⟩ := prior; exact ⟨Derivation.weakening kept h⟩)
      (by obtain ⟨h⟩ := carrier; exact ⟨Derivation.weakening kept h⟩)
      tag input earlier
      (by obtain ⟨h⟩ := typed; exact ⟨Derivation.weakening kept h⟩)
  apply stationaryCases (eitherReport cb ce y x held)
  · let Δ := Accepted cb y x :: Γ
    have indicated : D A.presentation c Δ (Accepted cb y x) := hyp
    have shape := conjunctReport (baseStep d Q bf) (conjunction ht (either ss se)) y x indicated
    have head := conjunctReport ht (either ss se) y x (andR shape)
    have order := baseEarlier d Q bf ef y x (andL shape)
    have move := andR (conjunctReport (rankSame Q) eb y x (andL shape))
    have keep (p : Formula α) (hp : p ∈ Γ) (q : Formula α) : p ∈ q :: Δ :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)
    apply stationaryCases (eitherReport ss se y x (andR head))
    · apply finish (fun f h => keep f h (Accepted ss y x)) (wk (andL head)) (wk order)
      intro extra
      cases extra
      · right; right
        simpa only [eb,baseEq,d,i,types,fuel,Bool.false_eq_true,ite_false] using wk (g := Accepted ss y x) move
      · exact Or.inl hyp
    · apply finish (fun f h => keep f h (Accepted se y x)) (wk (andL head)) (wk order)
      intro extra
      cases extra
      · right; right
        simpa only [eb,baseEq,d,i,types,fuel,Bool.false_eq_true,ite_false] using wk (g := Accepted se y x) move
      · exact Or.inr (Or.inl hyp)
  · let Δ := Accepted ce y x :: Γ
    have indicated : D A.presentation c Δ (Accepted ce y x) := hyp
    have shape := conjunctReport (extrasStep d Q ef)
      (conjunction ht (scratchSame i slot types false)) y x indicated
    have head := conjunctReport ht (scratchSame i slot types false) y x (andR shape)
    have outer := conjunctReport (rankSame Q) (conjunction (baseSame Q) (conjunction labelSame ee)) y x
      (andL shape)
    have next := conjunctReport (baseSame Q) (conjunction labelSame ee) y x (andR outer)
    have move := andR (conjunctReport labelSame ee y x (andR next))
    apply finish (fun _ p => List.mem_cons_of_mem _ p) (andL head)
      (extrasEarlier d Q bf ef y x (andL shape))
    intro extra
    cases extra
    · exact Or.inl (andR head)
    · right; right
      simpa only [ee,extrasEq,d,i,types,fuel,if_pos rfl] using move

#print axioms exact_ContextReductComputable

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextReductProofV1
