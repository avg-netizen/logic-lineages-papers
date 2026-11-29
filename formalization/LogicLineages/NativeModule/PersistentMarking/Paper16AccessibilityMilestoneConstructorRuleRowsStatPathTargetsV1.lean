module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLowerPathTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowRules

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatPathTargetsV1

open NumberedWindowArithmeticLeastClass (finiteC leastCode)
open NumberedWindowClassPathWitnessBits (ClassEdgeWitness ClassHop positiveClassPathBit)
open NumberedWindowDomain (InWindow)
open NumberedWindowRules (MarkDecrease)
open NumberedWindowSyntax (NTerm NArgs)

def lambdaEdge (σ : Ty) (e : ClassEdgeWitness) : ClassEdgeWitness :=
  ⟨.lam σ e.source,.lam σ e.target,.lam e.witness⟩

def lowerEdges (f : Head) (τ : Ty) (bs es : NArgs) : Nat → Nat → List ClassEdgeWitness
  | 0, _ => []
  | k+1,l =>
    if l ≤ k then
      ⟨.numbered f τ (k+1) bs es,.numbered f τ k bs es,.root .lower⟩ :: lowerEdges f τ bs es k l
    else []

/-- Emit the literal steps of a Stat replacement, including their
common lambda context. The endpoints' class codes are computed anew. -/
def markEdges : NTerm → NTerm → List ClassEdgeWitness
  | .ordinary f bs, .numbered _ _ k _ _ =>
    [⟨.ordinary f bs,.numbered f f.result k bs .nil,.root (.mark k)⟩]
  | .numbered f τ k bs es, .numbered _ _ l _ _ => lowerEdges f τ bs es k l
  | .lam σ q, .lam _ r => (markEdges q r).map (lambdaEdge σ)
  | _,_ => []
termination_by q _ => sizeOf q

def addressEdges (S : Spine.Signature) (K Γ : List Ty) (τ : Ty) :
    List ClassEdgeWitness → Option (List ClassHop)
  | [] => some []
  | first::rest => do
    let target ← leastCode S K Γ τ first.target
    let tail ← addressEdges S K Γ τ rest
    pure (⟨target,first⟩ :: tail)

def StatReplacementPath : Prop :=
  ∀ (S : Spine.Signature) (K Γ : List Ty) (τ : Ty) (q r : NTerm),
    DecisionSourceUniverse.Closed K → InWindow S K (finiteC Γ) τ q → MarkDecrease q r →
    ∃ source target hops,
      leastCode S K Γ τ q = some source ∧ leastCode S K Γ τ r = some target ∧
      addressEdges S K Γ τ (markEdges q r) = some hops ∧
      hops.length = (markEdges q r).length ∧
      positiveClassPathBit S K Γ τ source hops target = true

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatPathTargetsV1
