module

public import LogicLineages.NativeModule.PersistentMarking.Paper16TowerCofinalitySourceTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersBHProofV2

/-! Exact full tower-cofinality statement, including its independently
specified source BH endpoint. Source statement and assumptions were checked
against ordinals.tex and Pohlers9.3.5,9.4.1,9.5.6 before adoption. -/

public section
namespace LogicLineages.PersistentMarking.Paper16TowerCofinalityStatementChecks

open Paper16TowerCofinalitySourceTargetsV2 Paper16PohlersBHProofV2

theorem exact_TowerCofinality : FullTowerCofinality := exact_TowerCofinalityAtBH

#print axioms exact_TowerCofinality

end LogicLineages.PersistentMarking.Paper16TowerCofinalityStatementChecks
