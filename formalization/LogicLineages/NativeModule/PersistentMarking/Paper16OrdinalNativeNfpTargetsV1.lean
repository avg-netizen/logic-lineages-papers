module

public import LogicLineages.PersistentMarking.OrdinalOmegaOrbitProof
public import Mathlib.SetTheory.Ordinal.FixedPoint

/-! Relate the repository's actual full-prefix omega iteration to Mathlib's
nearest fixed-point construction. The first equality needs no normality. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNativeNfpTargetsV1

open OrdinalRealizationTargets OrdinalNativeOrbitProof OrdinalOmegaOrbitProof

def OmegaOrbitNfp : Prop :=
  ∀ (F : Ordinal.{0} → Ordinal.{0}) (f : CountableOrdinal → CountableOrdinal),
    (∀ x, (f x).val = F x.val) → ∀ start : CountableOrdinal,
      (orbit .base f start omegaValue).val = Ordinal.nfp F start.val

def NativeFixNfp : Prop :=
  ∀ (F : Ordinal.{0} → Ordinal.{0}) (s f : CountableOrdinal → CountableOrdinal),
    (∀ x, (s x).val = x.val + 1) → (∀ x, (f x).val = F x.val) →
    ∀ z : CountableOrdinal, (fixValue s f z).val = Ordinal.nfp F (z.val + 1)

def NativeNormalFixLeast : Prop :=
  ∀ (F : Ordinal.{0} → Ordinal.{0}), Order.IsNormal F →
    ∀ (s f : CountableOrdinal → CountableOrdinal),
      (∀ x, (s x).val = x.val + 1) → (∀ x, (f x).val = F x.val) →
      ∀ z : CountableOrdinal,
        IsLeast {e : Ordinal.{0} | z.val < e ∧ F e = e} (fixValue s f z).val

end LogicLineages.PersistentMarking.Paper16OrdinalNativeNfpTargetsV1
