module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSingletonContextTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsBoundedIntroProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectSelectorsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoordinateChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonStepProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressSingletonChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

/-! Earlier singleton coordinate from the actual bottom reduction in the
selected child. Frozen target SHA-256
dc244a08a62d50af48087ea132817f04e23c1fb0b83280c2535deb7634361e0b. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSingletonContextProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAccessibilityRules (certificate)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof (compositionValue successorValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalPositiveUnfoldingSupportProof (weakenClosed)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoordinateChecks (exact_CertificateRules)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalDirectTypedListTargets (jRaw)
open NumberedWindowInternalDirectWitnessEnvelopeTargets (tripleTerm)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalLiteralSingletonStepAssembleProof (singletonWitness singletonRow)
open NumberedWindowInternalLiteralSingletonStepProof (exact_OriginalSingletonCertificateLift)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalOriginalFirstHopCoreProof (exact_OriginalLiteralAddressReport)
open NumberedWindowInternalScalarSingletonInductionProof (singletonCode)
open NumberedWindowInternalSparseAddressSingletonTargets (singletonInputs singletonCertificate)
open NumberedWindowInternalSparseAddressSingletonChecks (exact_OpenInstalledSingleton)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons hopCodeTerm edgeCodeTerm)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (atEndpoint)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2 (atEndpointValue)
open Paper16AccessibilityMilestoneConstructorCoordinatesScanTargetsV2 (checkedCertificate)
open Paper16AccessibilityMilestoneConstructorRuleRowsBoundedIntroProofV2 (exact_MultisetEarlierFromBound)
open Paper16AccessibilityMilestoneConstructorRuleRowsSingletonContextTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI mp)

attribute [local irreducible] programGraph

section Emitter

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem childReport (coord : Program 1) (x child : OTerm α)
    (read : Nonempty (Derivation B Γ (unary coord (singletonCode child) x))) :
    Nonempty (Derivation B Γ (unary (singletonChild coord) child x)) := by
  obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Γ) child z
  have head : Nonempty (Derivation B Γ (unary cellHead child (singletonCode child))) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩
  exact makeUnary cellHead coord child x (singletonCode child) head read

private theorem appendCell {n : Nat} {p q : Program n} {h t : OTerm α}
    (xs : Fin n → OTerm α)
    (left : Nonempty (Derivation B Γ (programGraph p h xs)))
    (right : Nonempty (Derivation B Γ (programGraph q t xs))) :
    Nonempty (Derivation B Γ (programGraph (consOf p q) (rawCons h t) xs)) :=
  consOfGraph p q h t xs left right

theorem exact_SingletonBottomFuelGraph : SingletonBottomFuelGraph := by
  intro coord B α Γ x' x ctx ty q r source target witness left right
  let xs : Fin 2 → OTerm α := ![x',x]
  have q' := childReport coord x source left
  have r' := childReport coord x' target right
  have rawQ : Nonempty (Derivation B Γ (unary rawLeast q source)) :=
    (NumberedWindowInternalAtomicRefinementObjectSelectorsProof.literalAddress (body := B) (Γ := Γ) ctx ty q).2.2.2
  have rawR : Nonempty (Derivation B Γ (unary rawLeast r target)) :=
    (NumberedWindowInternalAtomicRefinementObjectSelectorsProof.literalAddress (body := B) (Γ := Γ) ctx ty r).2.2.2
  have vq := atEndpointValue (singletonChild coord) 1 xs source q'
  have vr := atEndpointValue (singletonChild coord) 0 xs target r'
  have vqRaw := atEndpointValue (rawChild coord) 1 xs q
    (makeUnary rawLeast (singletonChild coord) q x source rawQ q')
  have vrRaw := atEndpointValue (rawChild coord) 0 xs r
    (makeUnary rawLeast (singletonChild coord) r x' target rawR r')
  have zero := constantZeroValue (body := B) (Gamma := Γ) xs
  have rawStep := appendCell xs zero (appendCell xs (appendCell xs (literalGraph 7 xs) zero) zero)
  have edge := appendCell xs (literalGraph 1 xs)
    (appendCell xs vqRaw (appendCell xs vrRaw (appendCell xs rawStep zero)))
  have hop := appendCell xs (literalGraph 2 xs) (appendCell xs vrRaw (appendCell xs edge zero))
  have path := appendCell xs hop zero
  have row := appendCell xs (literalGraph 4 xs) (appendCell xs vr (appendCell xs vq (appendCell xs path zero)))
  have inserted := appendCell xs row zero
  have removed := appendCell xs vq zero
  have allFields := appendCell xs (literalGraph 5 xs)
    (appendCell xs zero (appendCell xs removed (appendCell xs inserted zero)))
  have built : Nonempty (Derivation B Γ (programGraph (singletonBottomWitnessProgram coord) witness xs)) := by
    simpa only [singletonBottomWitnessProgram, witness, singletonWitness, singletonCode, singletonRow,
      bottomChildPath, bottomRawWitness, singletonCertificate, hopCodeTerm, edgeCodeTerm, tripleTerm,
      packedBody, SourceComputabilityFormulaSupportProof.numeral] using allFields
  apply compositionValue .succ (fun _ : Fin 1 => singletonBottomWitnessProgram coord) (suc witness)
    xs ![witness] (successorValue ![witness])
  intro i
  obtain rfl := Fin.eq_zero i
  exact built

end Emitter

theorem exact_SingletonBottomContextEarlier : SingletonBottomContextEarlier := by
  intro S K W A c coord α Γ x' x ctx ty q r source target raw left right sc tc gc gt called
  let d := dCore A.scalar A.path permutation
  let B := sourceBody A.presentation c
  let path := bottomChildPath q r
  let witness := singletonWitness source path target
  have inputs : D A.presentation c Γ (singletonInputs A.contextGuard A.typeGuard raw A.least
      source target ctx ty q r q bottomRawWitness r) :=
    andI (exact_OriginalLiteralAddressReport ctx ty q)
      (andI (exact_OriginalLiteralAddressReport ctx ty r) (andI gc (andI gt called)))
  have introClosed := exact_OpenInstalledSingleton A.scalar (jRaw A.scalar) A.contextGuard
    A.typeGuard d raw A.least c α source target ctx ty q r q bottomRawWitness r
  have openCert : D A.presentation c Γ (accepts A.path source path target) :=
    mp (introClosed.map (fun proof => weakenClosed proof Γ)) inputs
  have scalarCert : D A.presentation c Γ (certificate A.presentation false c source target path) :=
    (exact_CertificateRules A.scalar (jRaw A.scalar) A.path d false c B α Γ source target path).2 openCert
  have multisetCert := exact_OriginalSingletonCertificateLift A.scalar A.path c α Γ
    source target path sc tc scalarCert
  have tested := (exact_CertificateRules A.scalar (jRaw A.scalar) A.path d true c B α Γ
    (singletonCode source) (singletonCode target) witness).1 multisetCert
  have accepted : D A.presentation c Γ (checkedCertificate d (singletonCode source) (singletonCode target) witness) := by
    unfold checkedCertificate programGraph
    exact tested
  have budget := exact_SingletonBottomFuelGraph coord B α Γ x' x ctx ty q r left right
  exact exact_MultisetEarlierFromBound d coord (singletonBottomFuel coord) B α Γ
    x' x (singletonCode target) (singletonCode source) (suc witness) witness right left budget
    accepted ⟨equalToNext (refl witness)⟩

#print axioms exact_SingletonBottomFuelGraph
#print axioms exact_SingletonBottomContextEarlier

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSingletonContextProofV2
