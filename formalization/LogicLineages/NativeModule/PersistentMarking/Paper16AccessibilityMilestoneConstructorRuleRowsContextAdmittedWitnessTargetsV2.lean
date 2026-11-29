module

public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowRawWitnessBits
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowRules
public import LogicLineages.NativeModule.PersistentMarking.DecisionSourceUniverse

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedWitnessTargetsV2

open Spine NumberedWindowSyntax NumberedWindowDomain
open NumberedWindowRawWitnessBits (RawWitness rawBit argsAtBit finiteWindowWitnessBit)

/-- Along the actual witness, test the original child's annotation at
the focused position of each constructor argument context. -/
def focusedAnnotations : RawWitness → NTerm → NTerm → Bool
  | .root _, _, _ => true
  | .lam w, .lam _ q, .lam _ r => focusedAnnotations w q r
  | .ordinaryBase i w, .ordinary _ qs, .ordinary _ rs =>
    argsAtBit (fun q r => decide (q.type = r.type) && focusedAnnotations w q r) i qs rs
  | .numberedBase i w, .numbered _ _ _ qs _, .numbered _ _ _ rs _ =>
    argsAtBit (fun q r => decide (q.type = r.type) && focusedAnnotations w q r) i qs rs
  | .numberedExtra i w, .numbered _ _ _ _ qs, .numbered _ _ _ _ rs =>
    argsAtBit (fun q r => decide (q.type = r.type) && focusedAnnotations w q r) i qs rs
  | .auxFunction w, .auxApp _ _ q _, .auxApp _ _ r _ => focusedAnnotations w q r
  | _, _, _ => false

def FocusedAnnotationsOnAcceptedWitness : Prop :=
  ∀ (S : Signature) (K : List Ty), DecisionSourceUniverse.Closed K →
  ∀ (w : RawWitness) (C : BoundContext) (q r : NTerm),
    InWindow S K C q.type q → rawBit S K w q r = true → focusedAnnotations w q r = true

def FocusedAnnotationsOnWindowWitness : Prop :=
  ∀ (S : Signature) (K : List Ty), DecisionSourceUniverse.Closed K →
  ∀ (w : RawWitness) (Γ : List Ty) (τ : Ty) (q r : NTerm),
    (finiteWindowWitnessBit S K Γ τ w q r && focusedAnnotations w q r) =
    finiteWindowWitnessBit S K Γ τ w q r

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedWitnessTargetsV2
