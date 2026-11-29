module

public import LogicLineages.PersistentMarking.NumberedWindowInternalProbeTargets
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowOriginalComputabilityFormulaTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof

/-! Literal arrow type codes have their actual object-cons coordinates.
Only closed numerical type-code arithmetic is used; no program acceptance
is inferred from numerical leaf calibration. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaTypeCodeTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalProbeTargets (typeCode)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)

def LiteralArrowTypeCode : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (σ ρ : Ty),
    D B Γ (eqn (numeral (typeCode (formulaType (.arrow σ ρ))))
      (rawCons (numeral (typeCode (formulaType σ))) (numeral (typeCode (formulaType ρ)))))

def OpenArrowTypeCoordinates : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (σ ρ : Ty) (dom cod : OTerm α),
    D B Γ (eqn (rawCons dom cod) (numeral (typeCode (formulaType (.arrow σ ρ))))) →
    D B Γ (eqn dom (numeral (typeCode (formulaType σ)))) ∧
    D B Γ (eqn cod (numeral (typeCode (formulaType ρ))))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaTypeCodeTargetsV2
