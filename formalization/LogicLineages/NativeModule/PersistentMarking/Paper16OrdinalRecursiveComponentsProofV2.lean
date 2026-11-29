module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalRecursiveComponentsTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportMinimalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCriticalSourcesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCriticalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalOmegaCriticalProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalRecursiveComponentsProofV2

open Ordinal
open Paper16OrdinalHullTargetsV1 Paper16OrdinalHullCollapseTargetsV1
open Paper16OrdinalHullOrderTargetsV1 Paper16OrdinalNormalSupportTargetsV1
open Paper16OrdinalNormalSupportProofV1 Paper16OrdinalNormalSupportMinimalProofV1
open Paper16OrdinalHullCriticalSourcesProofV1 Paper16OrdinalHullCriticalProofV1
open Paper16OrdinalOmegaCriticalProofV1 Paper16OrdinalRecursiveComponentsTargetsV2

theorem exact_RecursiveHullComponents : RecursiveHullComponents := by
  intro a x
  exact exact_HullNormalSupport ω₁ a (fun b _ => recursiveCollapse ω₁ b)
    exact_OmegaOneStrongCritical (fun b _ => exact_HullCollapseStrongCritical ω₁ b) x

theorem exact_RecursiveHullComponentSources : RecursiveHullComponentSources := by
  intro a x
  rw [exact_RecursiveHullComponents a x]
  constructor
  · intro h g hg
    have critical := (exact_NormalSupportElements x g hg).1
    obtain source | ⟨b, member, smaller, value⟩ :=
      (exact_HullStrongCriticalSources ω₁ a (fun b _ => recursiveCollapse ω₁ b) g critical).mp
        (h g hg)
    · exact Or.inl source
    · exact Or.inr ⟨b, member, smaller, value⟩
  · intro h g hg
    have critical := (exact_NormalSupportElements x g hg).1
    apply (exact_HullStrongCriticalSources ω₁ a
      (fun b _ => recursiveCollapse ω₁ b) g critical).mpr
    rcases h g hg with source | ⟨b, member, smaller, value⟩
    · exact Or.inl source
    · exact Or.inr ⟨b, member, smaller, value⟩

#print axioms exact_RecursiveHullComponents
#print axioms exact_RecursiveHullComponentSources

end LogicLineages.PersistentMarking.Paper16OrdinalRecursiveComponentsProofV2
