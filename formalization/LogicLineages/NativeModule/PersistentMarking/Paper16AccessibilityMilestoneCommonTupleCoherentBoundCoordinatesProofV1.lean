module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentBoundCoordinatesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentBoundSlotProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoordinateChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeParsedTypedResultProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicShapeDecodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginalFirstHopCoreProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseCanonicalAddressFieldsThinProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseCanonicalCoordinatesLiteralThinProof

/-! Coherent-base successor of the previously checked finite-front proof.
The original object-term conclusion uses the actual coherent window. Target
hashes and the source mapping are recorded in
`verification/codex-after-fable-2026-11-28/RAW-CALIBRATION-SOURCE-MAP.md`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentBoundCoordinatesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalControlGraphSupportProof (equalEqn headTransport outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoordinateChecks (exact_DomainRules)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalDirectTypedListTargets (jRaw)
open NumberedWindowInternalFreshProbeParsedEmitter (addressGood rawContext rawResult rawLeast)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFreshProbeParsedTypedResultProof (openResult)
open NumberedWindowInternalLiteralAtomicAddressReportProof (rebuildAddress)
open NumberedWindowInternalLiteralAtomicShapeDecodeProof (exact_OpenLiteralAtomicShapeDecode)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteScalar finiteCodes storedTypeIn)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalOriginalFirstHopCoreProof (exact_OriginalLiteralAddressReport)
open NumberedWindowInternalProbeTargets (typeCode)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseCanonicalAddressFieldsThinProof (reported)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalSparseCanonicalCoordinatesLiteralThinProof (openTest)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell cellEquation)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open SourceComputabilityFormulaSupportProof (numeral)
open Paper16AccessibilityMilestoneCommonTupleCoherentBoundCoordinatesTargetsV1
open Paper16AccessibilityMilestoneCommonTupleCoherentBoundSlotProofV1 (exact_CoherentJoinedBoundSlot)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (carrierRename typedRename)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn typedOn)

attribute [local irreducible] programGraph

private abbrev F (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (f : Formula α) :=
  Nonempty (Derivation B Γ f)

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem consCongr (x y u v : OTerm α)
    (head : F B Γ (eqn x u)) (tail : F B Γ (eqn y v)) :
    F B Γ (eqn (rawCons x y) (rawCons u v)) := by
  let cell := rawCons x y
  obtain ⟨row⟩ := canonicalCell (body := B) (Γ := Γ) x y
  exact cellEquation cell u v ⟨Derivation.conjunctionLeft row⟩
    (outputTransport cellHead x u ![cell] head ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight row)⟩)
    (outputTransport cellTail y v ![cell] tail ⟨Derivation.conjunctionRight (Derivation.conjunctionRight row)⟩)

private theorem canonicalReport (q ctx ty raw : OTerm α)
    (is : F B Γ (eqn q (addressTerm ctx ty raw))) :
    F B Γ (addressReport q ctx ty raw) := by
  let a := addressTerm ctx ty raw
  obtain ⟨same⟩ := is
  obtain ⟨base⟩ := exact_OriginalLiteralAddressReport (B := B) (Γ := Γ) ctx ty raw
  have input (p : Program 1) (o : OTerm α) (h : Derivation B Γ (unary p o a)) :
      Derivation B Γ (unary p o q) :=
    Classical.choice (headTransport p o a q Fin.elim0 ⟨symm same⟩ ⟨h⟩)
  let fields := Derivation.conjunctionRight base
  let last := Derivation.conjunctionRight fields
  exact ⟨Derivation.conjunctionIntroduction (input addressGood (suc z) (Derivation.conjunctionLeft base))
    (Derivation.conjunctionIntroduction (input rawContext ctx (Derivation.conjunctionLeft fields))
      (Derivation.conjunctionIntroduction (input rawResult ty (Derivation.conjunctionLeft last))
        (input rawLeast raw (Derivation.conjunctionRight last))))⟩

theorem exact_ScalarCoordinateReports : ScalarCoordinateReports := by
  intro cv tv Q L codes B α Γ q ctx ty raw scalar address
  let i := addressScalar cv tv Q L
  obtain ⟨parts⟩ := conjunctionRecover i (storedTypeIn codes) ![q] scalar
  obtain ⟨law⟩ := reported cv tv Q L B α Γ q ctx ty raw
  obtain ⟨addr⟩ := address
  let got := Derivation.implicationElimination
    (Derivation.conjunctionLeft (Derivation.implicationElimination law addr))
    (Derivation.conjunctionLeft parts)
  obtain ⟨test⟩ := openTest Q L B α Γ ctx ty raw
  let coordinates := Derivation.implicationElimination (Derivation.conjunctionLeft test)
    (Derivation.conjunctionRight (Derivation.conjunctionRight got))
  exact ⟨⟨Derivation.conjunctionLeft got⟩,⟨Derivation.conjunctionLeft coordinates⟩,
    ⟨Derivation.conjunctionRight coordinates⟩⟩

theorem exact_CoherentBoundCoordinateCases : CoherentBoundCoordinateCases := by
  intro S K W A c s inner lexical T V M ρ α Γ b goal Tg base Q scalarEq carrier typed bound use
  let B := sourceBody A.presentation c
  apply exact_OpenLiteralAtomicShapeDecode 1 1 b goal bound
  intro β j Δ ctx ty tail keep len works
  rcases tail with _ | ⟨idx,_ | ⟨other,rest⟩⟩ <;> simp at len
  let q := b.relabel j
  let raw := namedTerm 1 ty idx
  let code := (numeral (typeCode (formulaType ρ)) : OTerm β)
  let canonical := namedTerm 1 code idx
  have baseAddr := canonicalReport (B := B) q ctx ty raw works
  have typed' : D A.presentation c Δ (typedOn A ρ q) := by
    simpa only [typedRename] using renameInto typed j Δ keep
  obtain ⟨addr⟩ := baseAddr
  have rd : F B Δ (unary rawResult ty q) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight (Derivation.conjunctionRight addr))⟩
  have actual := openResult A.probes W (formulaType ρ) B β Δ q ty typed' rd
  rw [equalEqn] at actual
  have rawEq : F B Δ (eqn raw canonical) :=
    consCongr (numeral 1) (rawCons ty (rawCons idx z)) (numeral 1) (rawCons code (rawCons idx z))
      ⟨refl _⟩ (consCongr ty (rawCons idx z) code (rawCons idx z) actual ⟨refl _⟩)
  have eq := rebuildAddress q ctx ty raw ctx code canonical ⟨addr⟩ ⟨refl _⟩ actual rawEq
  have now := canonicalReport q ctx code canonical eq
  have carry : D A.presentation c Δ (carrierOn A c q) := by
    simpa only [carrierRename] using renameInto carrier j Δ keep
  have isScalar := (exact_DomainRules A.scalar (jRaw A.scalar) A.path (dCore A.scalar A.path permutation)
    false c B β Δ q).mp carry
  rw [scalarEq] at isScalar
  obtain ⟨_,here,_⟩ := exact_ScalarCoordinateReports A.contextGuard A.typeGuard Q A.least (finiteCodes W)
    B β Δ q ctx code canonical isScalar now
  have slot := (exact_CoherentJoinedBoundSlot s inner lexical T V A.typeGuard M B β Δ ctx code idx code here).1
  exact use β j Δ ctx idx keep eq now slot

#print axioms exact_ScalarCoordinateReports
#print axioms exact_CoherentBoundCoordinateCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentBoundCoordinatesProofV1
