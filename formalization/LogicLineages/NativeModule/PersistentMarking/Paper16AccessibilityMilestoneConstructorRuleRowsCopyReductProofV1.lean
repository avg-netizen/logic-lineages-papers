module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyReductTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentScalarProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelReductProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsNeutralProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonScratchFactsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectTypedListTargets
import LogicLineages.PersistentMarking.NumberedWindowInternalCoordinateChecks

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyReductProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph ID1Completion.SourcePresentation
open ID1Completion.InternalAcceptance (constantZero conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction)
open ID1Completion.InternalComputabilityApplicationSyntaxProof (programSubst)
open ID1Completion.InternalControlGraphSupportProof (projectionValue headTransport programRename)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalRecursionGraphSyntaxProof (liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb z suc zRelabel sucRelabel zSubst sucSubst)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalCoordinateChecks (exact_DomainRules)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalDirectTypedListTargets (jRaw)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralSingletonScratchFactsProof (exact_NoScratchNilMember)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneConstructorCoordinatesArgumentProofV2 (exact_ConstructorArgumentCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesArgumentScalarProofV1 (exact_ConstructorArgumentScalar)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument scratchBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderCasesProofV2 (conjunctReport)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2 (atEndpointRecover atEndpointValue)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms smallerOn smaller lexBelow)
open Paper16AccessibilityMilestoneConstructorInductionSyntaxV2 (relabelOfSubst layerSubstOf argumentsRename)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (canonicalLower emptyScratchTest)
open Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroProofV2 (eitherAcceptLeft)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1 (allCopyRelations)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardProofV1 (exact_OpenCopyGuardMember)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyReductTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelReductProofV1 (exact_LabelReductFromCanonicalGate)
open Paper16AccessibilityMilestoneConstructorRuleRowsNeutralProofV1 (exact_EarlierConstructorComputable)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
  (andL andR impI hyp conjunctionIntro binaryVecSubst)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem rejectedExtra (p : Program 1) (y x bag a : OTerm α)
    (nil : Nonempty (Derivation B Γ (Accepted (atEndpoint (emptyScratchTest p) 0) y x)))
    (actual : Nonempty (Derivation B Γ (unary p bag y)))
    (inside : Nonempty (Derivation B Γ (memberGraph bag a))) :
    Nonempty (Derivation B Γ (⊥ : Formula α)) := by
  have empty := atEndpointRecover (emptyScratchTest p) 0 ![y,x] (suc z) nil
  have eqTest := compositionRecover equalityTest ![p,constantZero 1]
    (suc z) ![y] ![bag,z] empty (fun j =>
      Fin.cases actual (Fin.cases (constantZeroValue ![y]) (fun k => Fin.elim0 k)) j)
  exact exact_NoScratchNilMember a (headTransport scratchMember (suc z) bag z ![a]
    (equalityOfAcceptance bag z eqTest) inside)

theorem exact_CheckedCopyMember : CheckedCopyMember := by
  intro i G types Q B α Γ y x a gate held
  apply exact_ConstructorArgumentCases i G types B α Γ y a (Accepted (canonicalLower i G types Q) a x) held
  intro extras β j Δ bag keep bagRun member
  simp only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel]
  let Y := y.relabel j
  let X := x.relabel j
  let child := a.relabel j
  let empty := atEndpoint (emptyScratchTest (scratchBag i G types true)) 0
  let copies := testCopyBag i G types Q
  let typ := atEndpoint constructorHead 0
  have actual := renameInto gate j Δ keep
  simp only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel] at actual
  have main := conjunctReport (rankEarlier Q) (conjunction typ (conjunction empty copies)) Y X actual
  have rest := conjunctReport typ (conjunction empty copies) Y X (andR main)
  have data := conjunctReport empty copies Y X (andR rest)
  cases extras
  · let check := allCopyRelations (canonicalLower i G types Q)
    let fields : Fin 2 → Program 2 := ![atEndpoint (scratchBag i G types false) 0,.projection 1]
    have listRun := atEndpointValue (scratchBag i G types false) 0 ![Y,X] bag bagRun
    have all := compositionRecover check fields (suc z) ![Y,X] ![bag,X] (andR data) (fun k =>
      Fin.cases listRun (Fin.cases (projectionValue 1 ![Y,X]) (fun t => Fin.elim0 t)) k)
    exact exact_OpenCopyGuardMember (canonicalLower i G types Q) B β Δ bag X child all member
  · obtain ⟨impossible⟩ := rejectedExtra (scratchBag i G types true) Y X bag child (andL data) bagRun member
    exact ⟨Derivation.explosion impossible⟩

private theorem lexSubst {α β : Type} (Q : ConstructorPrograms) (y x : OTerm α)
    (ts : α → OTerm β) :
    (lexBelow Q y x).subst (fun a => emb (ts a)) = lexBelow Q (y.subst ts) (x.subst ts) := by
  simp only [lexBelow,programSubst,binaryVecSubst,sucSubst,zSubst]

private theorem smallerRename {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}
    (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms) (Q : ConstructorPrograms)
    {α β : Type} (x : OTerm α) (j : α → β) :
    (smallerOn A c P Q x).relabel j = smallerOn A c P Q (x.relabel j) := by
  apply relabelOfSubst j
  unfold smallerOn smaller
  apply layerSubstOf
  simp only [lexSubst,liftSubst,← termRelabelAsSubst x j,Term.subst,Sum.elim_inr]

theorem exact_CopyReductFromCanonicalGate : CopyReductFromCanonicalGate := by
  intro S K W A c P Q slot bf ef τ listed hEq aEq oEq α Γ y x carrier typed sourceArgs smaller gate
  let B := sourceBody A.presentation c
  let types := K.map encodeTy
  let p := windowApp A
  let h := chosenH A.probes W
  let d := dCore A.scalar A.path permutation
  let empty := atEndpoint (emptyScratchTest (scratchBag A.scalar slot types true)) 0
  let copies := testCopyBag A.scalar slot types Q
  let header := atEndpoint constructorHead 0
  have parts := conjunctReport (rankEarlier Q) (conjunction header (conjunction empty copies)) y x gate
  have info := conjunctReport header (conjunction empty copies) y x (andR parts)
  have head : D A.presentation c Γ (atom P.head y) := by
    rw [hEq]
    exact atEndpointRecover constructorHead 0 ![y,x] (suc z) (andL info)
  let lowers := either (multisetEarlier d Q.base bf) (conjunction (baseSame Q)
    (either labelEarlier (conjunction labelSame (multisetEarlier d Q.extras ef))))
  have earlier : D A.presentation c Γ (lexBelow Q y x) := by
    rw [lexBelow,oEq]
    exact eitherAcceptLeft (rankEarlier Q) (conjunction (rankSame Q) lowers) (andL parts)
  have computed : D A.presentation c Γ (argumentsOn A P y) := by
    apply conjunctionIntro
    intro f present
    obtain ⟨σ,inTypes,rfl⟩ := List.mem_map.mp present
    obtain ⟨ρ,inK,rfl⟩ := List.mem_map.mp inTypes
    apply actualFiniteUniversalIntroduction B α 1 Γ (argumentsMatrix p h P (formulaType ρ) y)
    let j : α → α ⊕ Fin 1 := Sum.inl
    let a : OTerm (α ⊕ Fin 1) := .var (.inr 0)
    let premise := argumentOf P (y.relabel j) a ⊓ typedOn A ρ a
    let Δ := premise :: Γ.map (fun f => f.relabel j)
    have keep (f : Formula α) (hf : f ∈ Γ) : f.relabel j ∈ Δ :=
      List.mem_cons_of_mem premise (List.mem_map.mpr ⟨f,hf,rfl⟩)
    have seen : D A.presentation c Δ premise := hyp
    apply impI
    have arg : D A.presentation c Δ (Accepted (constructorArgument A.scalar slot types) (y.relabel j) a) := by
      simpa only [argumentOf,aEq,Accepted,types] using andL seen
    have ca := exact_ConstructorArgumentScalar A.scalar slot types B _ Δ (y.relabel j) a arg
    have carr : D A.presentation c Δ (carrierOn A c a) :=
      (exact_DomainRules A.scalar (jRaw A.scalar) A.path d false c B _ Δ a).2 ca
    have source := renameInto sourceArgs j Δ keep
    change D A.presentation c Δ ((argumentsComputable p h P (K.map formulaType) x).relabel j) at source
    rw [argumentsRename] at source
    have smaller' := renameInto smaller j Δ keep
    rw [smallerRename] at smaller'
    have gate' := renameInto gate j Δ keep
    simp only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel] at gate'
    have lower := exact_CheckedCopyMember A.scalar slot types Q B _ Δ (y.relabel j) (x.relabel j) a gate' arg
    exact exact_LabelReductFromCanonicalGate S K W A c P Q slot bf ef ρ inK hEq aEq oEq
      _ Δ a (x.relabel j) carr (andR seen) source smaller' (Or.inr lower)
  exact exact_EarlierConstructorComputable S K W A c P Q τ listed α Γ x y
    smaller carrier head computed earlier typed

#print axioms exact_CheckedCopyMember
#print axioms exact_CopyReductFromCanonicalGate

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyReductProofV1
