module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalAssemblyCalibratedTargets
public import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersHullTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16SourceBHAssemblyTargetsV1

open Paper16PohlersHullTargetsV1 ConditionalUpperUniformTargets
open ConditionalUpperTargets ConditionalHeightEffectiveTargets
open ConditionalMain16UniformEffectiveCodedTargets

/-- Original upper, effective native height and coded principal statements at
independently defined source BH. Accessibility is the only remaining input. -/
def SourceBHConsequencesFromAccessibility : Prop :=
  UniformAccessibility →
    UpperStatement bachmannHoward ∧ HeightIsBHEffective bachmannHoward ∧
      Main16StatementCodedEffective bachmannHoward

end LogicLineages.PersistentMarking.Paper16SourceBHAssemblyTargetsV1
