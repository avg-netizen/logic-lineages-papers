module

public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticPathCode
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticLeastClassTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLowerPathTargetsV2

open NumberedWindowArithmeticLeastClass (finiteC leastCode)
open NumberedWindowArithmeticPathCode (encodeClassPath)
open NumberedWindowClassPathWitnessBits (ClassHop classWalkBit positiveClassPathBit)
open NumberedWindowDomain (InWindow)
open NumberedWindowSyntax (NTerm NArgs)

/-- Emit the original canonical class path by executing each of the
literal one-label descents, with a genuine raw witness at every hop. -/
def lowerClassHops (S : Spine.Signature) (K Γ : List Ty) (f : Head) (τ : Ty) (bs es : NArgs) :
    Nat → Nat → Option (List ClassHop)
  | 0, last => if last = 0 then some [] else none
  | k+1, last =>
    if last = k+1 then some []
    else do
      let source := NTerm.numbered f τ (k+1) bs es
      let target := NTerm.numbered f τ k bs es
      let code ← leastCode S K Γ τ target
      let tail ← lowerClassHops S K Γ f τ bs es k last
      pure (⟨code,⟨source,target,.root .lower⟩⟩ :: tail)

def LowerClassWalk : Prop :=
  ∀ (S : Spine.Signature) (K Γ : List Ty) (f : Head) (τ : Ty) (bs es : NArgs)
    (first last : Nat), DecisionSourceUniverse.Closed K →
    InWindow S K (finiteC Γ) τ (.numbered f τ first bs es) → last ≤ first →
    ∃ src dst hops,
      leastCode S K Γ τ (.numbered f τ first bs es) = some src ∧
      leastCode S K Γ τ (.numbered f τ last bs es) = some dst ∧
      lowerClassHops S K Γ f τ bs es first last = some hops ∧
      hops.length = first-last ∧ classWalkBit S K Γ τ src hops dst = true

def LowerClassPathCertificate : Prop :=
  ∀ (S : Spine.Signature) (K Γ : List Ty) (f : Head) (τ : Ty) (bs es : NArgs)
    (first last : Nat), DecisionSourceUniverse.Closed K →
    InWindow S K (finiteC Γ) τ (.numbered f τ first bs es) → last < first →
    ∃ src dst hops,
      leastCode S K Γ τ (.numbered f τ first bs es) = some src ∧
      leastCode S K Γ τ (.numbered f τ last bs es) = some dst ∧
      lowerClassHops S K Γ f τ bs es first last = some hops ∧
      positiveClassPathBit S K Γ τ src hops dst = true

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLowerPathTargetsV2
