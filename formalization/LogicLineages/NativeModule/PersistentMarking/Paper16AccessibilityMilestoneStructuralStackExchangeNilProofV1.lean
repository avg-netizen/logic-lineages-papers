module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImpossibleTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePairReportsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBooleanProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellProgramProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalMultiplicationLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! An actual argument exchange requires two genuine original cons cells, including at rank zero.
Frozen target SHA-256 `83b030434062c534045daea6c9cb45c8fb314fdb5571c776640e569121a9b87e`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNilProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (valueUnique programRename zeroSuccessorCases
  compositionValue recursionZeroValue outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalLessThanSupportProof (oneConstantValue zeroConstantValue)
open ID1Completion.InternalListCodec (consCode headCode)
open ID1Completion.InternalListCodecSupportProof (consDestruction)
open ID1Completion.InternalMultiplicationLawsProof (mulZero congMulLeft)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm trans addZero congSuc sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeMemoStepTargets (rawSource rawTarget unaryAfter)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (keyReports unaryGraph)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open NumberedWindowInternalSparseFieldCell (cellGood)
open NumberedWindowInternalSparseFieldCellProgramProof (nilReject)
open NumberedWindowInternalSparseFieldParser (scratchBase scratchStep scratchRow scratchTable)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePair (pair pairTerm)
open NumberedWindowInternalSparsePairGraphProof (pairGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoProofV1 (exact_OpenExchangeRowProjection)
open Paper16AccessibilityMilestoneStructuralStackExchangePairReportsProofV1 (exact_OpenExchangeStageProjection)
open Paper16AccessibilityMilestoneStructuralStackExchangeBooleanProofV1
  (exchangeConjunctionZeroLeft exchangeConjunctionZeroRight)
open Paper16AccessibilityMilestoneStructuralStackExchangeImpossibleTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem packedZero :
    D B Γ (eqn (rawCons z z : OTerm α) (suc z)) := by
  let s : OTerm α := OrdinaryArithmetic.addTerm z z
  let mul := OrdinaryArithmetic.mulTerm s s
  have product : Derivation B Γ (eqn mul z) := trans (congMulLeft s (addZero z)) (mulZero s)
  exact ⟨congSuc (trans (addZero mul) product)⟩

private theorem zeroRow (R : Program 4) :
    G B Γ (scratchRow (constantOne 2) R) (suc z) ![z,z,z] := by
  let goal := programGraph (scratchRow (constantOne 2) R) (suc z) (![z,z,z] : Fin 3 → OTerm α)
  apply programCases consCode (![suc z,z] : Fin 2 → OTerm α) goal
  intro β j Δ tab _ cons
  simp only [binaryInputsRename,sucRelabel,zRelabel] at cons
  simp only [goal,programRename,tripleInputsRename,sucRelabel,zRelabel]
  have init : G B Δ (scratchBase (constantOne 2)) tab ![z,z] :=
    compositionValue consCode ![constantOne 2,constantZero 2] tab ![z,z] ![suc z,z] cons
      (fun i => Fin.cases (oneConstantValue ![z,z]) (Fin.cases (zeroConstantValue ![z,z]) (fun k => Fin.elim0 k)) i)
  have full := recursionZeroValue (scratchBase (constantOne 2)) (scratchStep R) tab ![z,z] init
  obtain ⟨built⟩ := consDestruction tab (suc z) z cons
  apply compositionValue headCode (fun _ : Fin 1 => scratchTable (constantOne 2) R) (suc z) ![z,z,z] ![tab]
    ⟨.conjunctionLeft built⟩
  intro i
  obtain rfl := Fin.eq_zero i
  exact full

private theorem zeroPair (H : Program 2) (Dec : Program 1) (Bag : Program 2) (a b : OTerm α)
    (key : D B Γ (eqn (pairTerm a b) z))
    (edge : G B Γ (exchangeProjection false H Dec Bag) (suc z) ![a,b]) :
    D B Γ ⊥ := by
  let R := exchangeStage H Dec Bag
  have seed := outputTransport pair (pairTerm a b) z ![a,b] key (pairGraph a b)
  have observed : G B Γ (exchangeRow H Dec Bag) (suc z) ![a,b] :=
    compositionValue (scratchRow (constantOne 2) R) ![pair,constantZero 2,constantZero 2]
      (suc z) ![a,b] ![z,z,z] (zeroRow R)
      (fun i => Fin.cases seed (Fin.cases (zeroConstantValue ![a,b])
        (Fin.cases (zeroConstantValue ![a,b]) (fun k => Fin.elim0 k))) i)
  have packed := outputTransport (exchangeRow H Dec Bag) (suc z) (rawCons z z) ![a,b]
    (packedZero.map symm) observed
  have no := exact_OpenExchangeRowProjection false H Dec Bag B α Γ a b z z packed
  obtain ⟨e⟩ := valueUnique (exchangeProjection false H Dec Bag) (suc z) z ![a,b] edge no
  exact ⟨sucNeZeroApply e⟩

private theorem succPair (H : Program 2) (Dec : Program 1) (Bag : Program 2) (first : Bool)
    (a b prior old : OTerm α)
    (oneZero : D B Γ (eqn (if first then a else b) z))
    (key : D B Γ (eqn (suc prior) (pairTerm a b)))
    (table : G B Γ (scratchTable (constantOne 2) (exchangeStage H Dec Bag)) old ![prior,z,z])
    (edge : G B Γ (exchangeProjection false H Dec Bag) (suc z) ![a,b]) :
    D B Γ ⊥ := by
  let xs : Fin 4 → OTerm α := ![prior,old,z,z]
  let p := unaryAfter cellGood rawSource
  let q := unaryAfter cellGood rawTarget
  let shape := conjunction p q
  have tags := keyReports prior old a b key
  have absent : G B Γ shape z xs := by
    cases first
    · have raw := outputTransport rawTarget b z xs oneZero tags.target
      exact exchangeConjunctionZeroRight p q xs (unaryGraph cellGood rawTarget z z xs nilReject raw)
    · have raw := outputTransport rawSource a z xs oneZero tags.source
      exact exchangeConjunctionZeroLeft p q xs (unaryGraph cellGood rawSource z z xs nilReject raw)
  have run := (exact_OpenExchangeStageProjection false H Dec Bag B α Γ a b prior old (suc z) key table).mp edge
  unfold exchangeArgsStage at run
  have emptyRun : G B Γ (constantZero 4) (suc z) xs :=
    zeroBranchElim shape (constantZero 4) _ (suc z) xs absent run
  obtain ⟨e⟩ := valueUnique (constantZero 4) (suc z) z xs emptyRun (zeroConstantValue xs)
  exact ⟨sucNeZeroApply e⟩

theorem exact_OpenExchangeArgumentsRejectZero : OpenExchangeArgumentsRejectZero := by
  intro H Dec Bag first B α Γ a b oneZero edge
  let R := exchangeStage H Dec Bag
  apply zeroSuccessorCases Γ (pairTerm a b) ⊥
  · exact zeroPair H Dec Bag a b ⟨.hypothesis List.mem_cons_self⟩
      (edge.map (Derivation.weakening (fun _ s => List.mem_cons_of_mem _ s)))
  · intro β j Δ prior keep key
    simp only [typedPairRename] at key
    apply programCases (scratchTable (constantOne 2) R) ![prior,z,z] _
    intro γ k Ω old stay table
    simp only [tripleInputsRename,zRelabel] at table
    have chosen := renameInto key k Ω stay
    simp only [eqnRelabel,typedPairRename,sucRelabel] at chosen
    have even := renameInto (renameInto oneZero j Δ keep) k Ω stay
    have held := renameInto (renameInto edge j Δ keep) k Ω stay
    simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at held
    let u := (a.relabel j).relabel k
    let v := (b.relabel j).relabel k
    have off : D B Ω (eqn (if first then u else v) z) := by
      cases first <;> simpa only [Bool.false_eq_true,if_true,if_false,eqnRelabel,zRelabel,u,v] using even
    exact succPair H Dec Bag first u v (prior.relabel k) old off (chosen.map symm) table held

#print axioms exact_OpenExchangeArgumentsRejectZero

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNilProofV1
