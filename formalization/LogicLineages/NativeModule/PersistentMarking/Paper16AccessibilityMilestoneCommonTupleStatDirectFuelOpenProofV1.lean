module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDirectFuelOpenTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

/-! Frozen81c4d2da2438196e532f327992f11b149057499729b7431fb4a3da890250e854.
Exact original program reports and the actual final strict bound. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDirectFuelOpenProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue successorValue valueUnique)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderRight)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalDirectWitnessEnvelopeTargets (tripleTerm)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1 (statRepeat)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1 (statPathFuel)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectFuelTargetsV1 (statDirectFuel)
open Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsTargetsV1
open Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsProofV1 (exact_OpenStatDirectCapBound)
open Paper16AccessibilityMilestoneCommonTupleStatDirectFuelOpenTargetsV1
attribute [local irreducible] programGraph

private def tripleProgram {n : Nat} (tag : Nat) (a b c : Program n) : Program n :=
  consOf (literal n tag) (consOf a (consOf b (consOf c (constantZero n))))
private theorem tripleValue {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)} {n : Nat}
    (tag : Nat) (pa pb pc : Program n) (a b c : OTerm α) (xs : Fin n → OTerm α)
    (ha : D B Γ (programGraph pa a xs)) (hb : D B Γ (programGraph pb b xs))
    (hc : D B Γ (programGraph pc c xs)) :
    D B Γ (programGraph (tripleProgram tag pa pb pc) (tripleTerm tag a b c) xs) := by
  have zero : D B Γ (programGraph (constantZero n) z xs) := constantZeroValue xs
  have last := consOfGraph pc (constantZero n) c z xs hc zero
  have middle := consOfGraph pb (consOf pc (constantZero n)) b (rawCons c z) xs hb last
  have fields := consOfGraph pa (consOf pb (consOf pc (constantZero n))) a (rawCons b (rawCons c z)) xs ha middle
  exact consOfGraph (literal n tag) (consOf pa (consOf pb (consOf pc (constantZero n))))
    (numeral tag) (rawCons a (rawCons b (rawCons c z))) xs (literalGraph tag xs) fields

theorem exact_OpenStatDirectFuelReport : OpenStatDirectFuelReport := by
  intro B α Γ cap ctx ty path keys rows pathRun keyRun rowRun
  let capP : Program 3 := .projection 0
  let ctxP : Program 3 := .projection 1
  let tyP : Program 3 := .projection 2
  let address := tripleProgram 3 ctxP tyP capP
  let pathP : Program 3 := .composition statPathFuel (fun _ : Fin 1 => capP)
  let row := tripleProgram 4 address address pathP
  let keyList : Program 3 := .composition statRepeat ![capP,address]
  let rowList : Program 3 := .composition statRepeat ![capP,row]
  let encoded := tripleProgram 5 keyList keyList rowList
  let xs : Fin 3 → OTerm α := ![cap,ctx,ty]
  have capRead : D B Γ (programGraph capP cap xs) := projectionValue 0 xs
  have ctxRead : D B Γ (programGraph ctxP ctx xs) := projectionValue 1 xs
  have tyRead : D B Γ (programGraph tyP ty xs) := projectionValue 2 xs
  have addressRun : D B Γ (programGraph address (addressCapTerm cap ctx ty) xs) :=
    tripleValue 3 ctxP tyP capP ctx ty cap xs ctxRead tyRead capRead
  have pathReport : D B Γ (programGraph pathP path xs) := by
    apply compositionValue statPathFuel (fun _ : Fin 1 => capP) path xs ![cap] pathRun
    intro i
    obtain rfl := Fin.eq_zero i
    exact capRead
  have rowReport : D B Γ (programGraph row (insertionCapTerm cap ctx ty path) xs) :=
    tripleValue 4 address address pathP _ _ path xs addressRun addressRun pathReport
  have keyReport : D B Γ (programGraph keyList keys xs) := by
    apply compositionValue statRepeat (![capP,address] : Fin 2 → Program 3) keys xs
      ![cap,addressCapTerm cap ctx ty] keyRun
    intro i
    exact Fin.cases capRead (Fin.cases addressRun (fun q => Fin.elim0 q)) i
  have rowsReport : D B Γ (programGraph rowList rows xs) := by
    apply compositionValue statRepeat (![capP,row] : Fin 2 → Program 3) rows xs
      ![cap,insertionCapTerm cap ctx ty path] rowRun
    intro i
    exact Fin.cases capRead (Fin.cases rowReport (fun q => Fin.elim0 q)) i
  have encodedRun : D B Γ (programGraph encoded (directCapTerm keys rows) xs) :=
    tripleValue 5 keyList keyList rowList keys keys rows xs keyReport keyReport rowsReport
  have final : D B Γ (programGraph (.composition .succ (fun _ : Fin 1 => encoded))
      (suc (directCapTerm keys rows)) xs) := by
    apply compositionValue .succ (fun _ : Fin 1 => encoded) (suc (directCapTerm keys rows)) xs
      ![directCapTerm keys rows] (successorValue ![directCapTerm keys rows])
    intro i
    obtain rfl := Fin.eq_zero i
    exact encodedRun
  exact final

theorem exact_OpenStatDirectCertificateWithinFuel : OpenStatDirectCertificateWithinFuel := by
  intro B α Γ cap ctx ty path keys rows fuel kept removed inserted pathRun keyRun rowRun actual hk hr hi
  have expected := exact_OpenStatDirectFuelReport B α Γ cap ctx ty path keys rows pathRun keyRun rowRun
  obtain ⟨equal⟩ := valueUnique statDirectFuel fuel (suc (directCapTerm keys rows)) ![cap,ctx,ty] actual expected
  obtain ⟨bound⟩ := exact_OpenStatDirectCapBound B α Γ kept removed inserted keys rows hk hr hi
  exact ⟨orderRight _ (symm equal) bound⟩
#print axioms exact_OpenStatDirectFuelReport
#print axioms exact_OpenStatDirectCertificateWithinFuel
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDirectFuelOpenProofV1
