module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesProfileTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowPrimitiveWitnessTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseCoverScratchTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeParsedEmitterDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalArithmeticProgramsDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatCapTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalArithmeticPrograms (addition)
open List.Vector
open NumberedMultisetNumeric (numbersNumber)
open NumberedWindowArithmeticLeastClass (finiteC)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowDomain (InWindow)
open NumberedWindowInternalSparseCoverScratch (scratchVertices)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowPrimary (Primary)
open NumberedWindowPrimitiveWitnessBits (ReplacementWitness)
open NumberedWindowPrimitiveWitnessTargets (SuppliedReplacementMatrix)
open NumberedWindowScalarAlgorithm (Settings vertices)
open NumberedWindowSyntax (NTerm NArgs)
open Paper16AccessibilityMilestoneConstructorCoordinatesProfileTargetsV1 (sourceAddress)

def statOwnerCap (C : Program 3) (s : Settings) : Program 2 :=
  let cover := Program.composition (scratchVertices C s) (fun _ => rawLeast)
  .composition addition ![.composition cover (fun _ => .projection 0),
    .composition cover (fun _ => .projection 1)]

def StatOwnerCapCorrect : Prop :=
  ∀ (S : Spine.Signature) (K Γ : List Ty) (C : Program 3)
    (f g : Head) (k : Nat) (bs es out : NArgs) (x y : NTerm) (part : ReplacementWitness),
    let s := fixed S K
    let q := NTerm.numbered f g.result (k+1) bs es
    let r := NTerm.ordinary g out
    let cap := evaluate (statOwnerCap C s)
      (sourceAddress Γ g.result y ::ᵥ sourceAddress Γ g.result x ::ᵥ nil)
    DecisionSourceUniverse.Closed K →
    (∀ n, evaluate (scratchVertices C s) (n ::ᵥ nil) = numbersNumber (vertices s n)) →
    InWindow S K (finiteC Γ) g.result x → InWindow S K (finiteC Γ) g.result y →
    Primary S K (finiteC Γ) g.result q x → Primary S K (finiteC Γ) g.result r y →
    SuppliedReplacementMatrix bs out part →
    part.removed.length ≤ cap ∧ part.added.length ≤ cap ∧ part.kept.length ≤ cap ∧
    (∀ b ∈ part.removed, encodeTerm b ≤ cap) ∧
    (∀ a ∈ part.added, encodeTerm a ≤ cap) ∧
    (∀ a ∈ part.kept, encodeTerm a ≤ cap)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatCapTargetsV1
