module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryLeastIntroTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxClassReadProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxProfileOnProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralHeaderOnEdgeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomGuardOnProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomOnEdgeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAuxShapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchControlChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof

/-! Reinstall the auxiliary-class filters from the actual child reports.
Frozen target SHA-256 `c05666277fe5bdd7ee2f957917701c2415bb7e626336e5faddbfa49af8320e0b`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryLeastIntroProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalEqualityTest (equalityTest predecessor)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (termReports onTape)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchControlChecks (exact_DispatchControlAST)
open NumberedWindowInternalLiteralAuxProfileLeastProof (auxProfileLeast)
open NumberedWindowInternalLiteralAuxProfileOnProof (exact_OpenAuxProfileFromTest)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open NumberedWindowInternalLiteralHeaderOnEdgeProof (exact_OpenHeaderLeastIntro)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (atomicTest)
open NumberedWindowInternalLiteralAtomicRawGuardProof (freeTest bottomTest)
open NumberedWindowInternalLiteralAuxFallback (sourceIsAux)
open NumberedWindowInternalLiteralAtomicAuxShapeProof (exact_OpenAuxiliaryNotAtoms)
open NumberedWindowInternalLiteralAtomOnEdgeProof (exact_OpenAtomStampZero atomicStamp)
open NumberedWindowInternalLiteralAtomGuardOnProof (exact_OpenAtomGuardFromValue)
open NumberedWindowInternalLiteralAuxClassLeastProof
open NumberedWindowInternalLiteralAuxClassReadProof
  (exact_OpenLiteralFunctionClass exact_OpenLiteralArgumentClass)
open NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof (childGuardedLeast fullAuxiliaryDecorator)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackAuxiliaryLeastIntroTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem tagSix (d c f a : OTerm α) :
    G B Γ cellHead (numeral 6) ![auxiliaryTerm d c f a] := by
  let tail := rawCons d (rawCons c (rawCons f (rawCons a z)))
  obtain ⟨head⟩ := canonicalCell (body := B) (Γ := Γ) (numeral 6) tail
  exact ⟨.conjunctionLeft (.conjunctionRight head)⟩

private theorem atomStampSix (d c f a : OTerm α) :
    G B Γ atomicStamp z ![auxiliaryTerm d c f a] := by
  let q := auxiliaryTerm d c f a
  obtain ⟨test,_⟩ := termReports (body := B) (Γ := Γ) d c f a
  have tapped : G B Γ sourceIsAux (suc z) ![q,z,z] :=
    onTape termShape 0 (suc z) ![q,z,z] test
  obtain ⟨atoms⟩ := exact_OpenAuxiliaryNotAtoms q z z tapped
  have absent : G B Γ atomicTest z ![q] :=
    zeroBranchIntro freeTest bottomTest (literal 1 1) z ![q]
      ⟨.conjunctionLeft atoms⟩ ⟨.conjunctionRight atoms⟩
  exact exact_OpenAtomStampZero q absent

theorem exact_AuxiliaryChildLeastIntro : AuxiliaryChildLeastIntro := by
  intro L B α Γ ctx dom cod fn arg targetFn targetArg source target actual test
  have profile := exact_OpenAuxProfileFromTest L ctx cod source target actual test
  have header := exact_OpenHeaderLeastIntro (auxProfileLeast L) ctx cod source target (numeral 6)
    profile (tagSix dom cod fn arg) (tagSix dom cod targetFn targetArg)
  exact exact_OpenAtomGuardFromValue (headerLeast (auxProfileLeast L)) ctx cod source target z
    header (atomStampSix dom cod fn arg) (atomStampSix dom cod targetFn targetArg)

private theorem matchClasses (P : Program 2) (ctx q r value : OTerm α)
    (left : G B Γ P value ![ctx,q]) (right : G B Γ P value ![ctx,r]) :
    G B Γ (compareChildClass P) (suc z) ![ctx,q,suc r] := by
  let xs : Fin 3 → OTerm α := ![ctx,q,suc r]
  have source : G B Γ (onSource P) value xs := by
    apply compositionValue P (Fin.cons (.projection 0) (Fin.cons (.projection 1) Fin.elim0))
      value xs ![ctx,q] left
    exact fun i => Fin.cases (projectionValue 0 xs)
      (Fin.cases (projectionValue 1 xs) (fun j => Fin.elim0 j)) i
  have raw : G B Γ resultRaw r xs := by
    unfold resultRaw
    rw [exact_DispatchControlAST.2.2.1]
    apply compositionValue predecessor (Fin.cons (.projection 2) Fin.elim0) r xs ![suc r]
      (predecessorSuccessor r)
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 2 xs
  have target : G B Γ (onResult P) value xs := by
    apply compositionValue P (Fin.cons (.projection 0) (Fin.cons resultRaw Fin.elim0))
      value xs ![ctx,r] right
    exact fun i => Fin.cases (projectionValue 0 xs) (Fin.cases raw (fun j => Fin.elim0 j)) i
  unfold compareChildClass
  rw [exact_DispatchControlAST.2.2.2.1]
  apply compositionValue equalityTest (Fin.cons (onSource P) (Fin.cons (onResult P) Fin.elim0))
    (suc z) xs (Fin.cons value (Fin.cons value Fin.elim0)) (equalitySelf value)
  exact fun i => Fin.cases source (Fin.cases target (fun j => Fin.elim0 j)) i

theorem exact_FilteredAuxiliaryLeastIntro : FilteredAuxiliaryLeastIntro := by
  intro L B α Γ ctx dom cod fn arg targetFn targetArg fnClass argClass source target
    actual fnLeft fnRight argLeft argRight
  let F := childGuardedLeast L
  let inputs : Fin 3 → OTerm α := ![ctx,cod,source]
  let comparisons : Fin 3 → OTerm α := ![ctx,source,suc target]
  let f := functionClass F
  let a := argumentClass F
  have left := matchClasses f ctx source target fnClass
    ((exact_OpenLiteralFunctionClass F ctx dom cod fn arg fnClass).1 fnLeft)
    ((exact_OpenLiteralFunctionClass F ctx dom cod targetFn targetArg fnClass).1 fnRight)
  have right := matchClasses a ctx source target argClass
    ((exact_OpenLiteralArgumentClass F ctx dom cod fn arg argClass).1 argLeft)
    ((exact_OpenLiteralArgumentClass F ctx dom cod targetFn targetArg argClass).1 argRight)
  obtain ⟨shape,_⟩ := termReports (body := B) (Γ := Γ) dom cod fn arg
  have chosen : G B Γ selectedAuxiliary (suc z) comparisons := by
    apply compositionValue termShape (Fin.cons (.projection 1) Fin.elim0)
      (suc z) comparisons ![source] shape
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 comparisons
  have matches := conjunctionAccept (compareChildClass f) (compareChildClass a) comparisons left right
  have accepted := successorBranchIntro selectedAuxiliary (constantOne 3) (childClassesAgree F)
    (suc z) z comparisons chosen matches
  have leftOver := successorBranchIntro (checkAuxiliaryClasses F) (constantZero 3) (.projection 2)
    (suc target) z comparisons accepted (projectionValue 2 comparisons)
  have withClass : G B Γ (fullAuxiliaryDecorator L) (suc target) inputs := by
    apply compositionValue (retainClasses F)
      (Fin.cons (.projection 0) (Fin.cons (.projection 2) (Fin.cons F Fin.elim0)))
      (suc target) inputs comparisons leftOver
    exact fun i => Fin.cases (projectionValue 0 inputs)
      (Fin.cases (projectionValue 2 inputs) (Fin.cases actual (fun j => Fin.elim0 j))) i
  have header := exact_OpenHeaderLeastIntro (fullAuxiliaryDecorator L) ctx cod source target (numeral 6)
    withClass (tagSix dom cod fn arg) (tagSix dom cod targetFn targetArg)
  exact exact_OpenAtomGuardFromValue (headerLeast (fullAuxiliaryDecorator L)) ctx cod source target z
    header (atomStampSix dom cod fn arg) (atomStampSix dom cod targetFn targetArg)

#print axioms exact_AuxiliaryChildLeastIntro
#print axioms exact_FilteredAuxiliaryLeastIntro

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryLeastIntroProofV1
