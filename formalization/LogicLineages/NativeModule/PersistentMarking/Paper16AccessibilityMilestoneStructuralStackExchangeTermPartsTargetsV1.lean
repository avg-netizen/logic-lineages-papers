module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeFieldLinksTargetsV1

/-! The original literal term comparisons and exact earlier term/list exchange branches. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D exchangeProjection)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1 (packedEndpoint)
open Paper16AccessibilityMilestoneStructuralStackExchangeFieldLinksTargetsV1 (comparedDeclaration)

def exchangeTermAlternatives {α : Type} (H : Program 2) (Dec : Program 1) (Bag : Program 2)
    (tag : Nat) (fs gs : List (OTerm α)) : Formula α :=
  let x i := fs.getD i z
  let y i := gs.getD i z
  let equal i := eqn (x i) (y i)
  let test (p : Program 2) i := programGraph p (suc z) ![x i,y i]
  let recurse (terms : Bool) i := test (exchangeProjection terms H Dec Bag) i
  match tag with
  | 2 => equal 0 ⊓ recurse true 1
  | 4 => (test H 0 ⊓ (test (comparedDeclaration Dec) 0 ⊓ test Bag 1)) ⊔
      (equal 0 ⊓ recurse false 1)
  | 5 => equal 1 ⊓ (equal 2 ⊓
      ((test H 0 ⊓ (test Bag 3 ⊓ equal 4)) ⊔
        (equal 0 ⊓ ((recurse false 3 ⊓ equal 4) ⊔ (equal 3 ⊓ recurse false 4)))))
  | 6 => equal 0 ⊓ (equal 1 ⊓ ((recurse true 2 ⊓ equal 3) ⊔ (equal 2 ⊓ recurse true 3)))
  | _ => ⊥

def OpenExchangeTermParts : Prop :=
  ∀ (H : Program 2) (Dec : Program 1) (Bag : Program 2) (tag arity : Nat)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (fs gs : List (OTerm α)),
    (tag,arity) ∈ [(2,2),(4,2),(5,5),(6,4)] →
    fs.length = arity → gs.length = arity →
    (G B Γ (exchangeProjection true H Dec Bag) (suc z) ![packedEndpoint tag fs,packedEndpoint tag gs] ↔
      D B Γ (exchangeTermAlternatives H Dec Bag tag fs gs))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsTargetsV1
