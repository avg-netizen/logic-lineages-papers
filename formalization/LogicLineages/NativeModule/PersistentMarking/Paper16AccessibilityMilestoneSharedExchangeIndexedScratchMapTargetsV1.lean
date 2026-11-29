module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapCasesTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof

/-! Indexed naturality for the original dense map and original dense tail
iteration, with the actual positive suffix and selected child retained. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeIndexedScratchMapTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalRawListRecursionSyntaxProof (dropGraph lookupGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)

def indexedMapFacts {α : Type} (F : Program 3) (arg depth index source mapped tail target : OTerm α) :
    Formula α :=
  programGraph (scratchMap F) mapped ![source,arg,depth] ⊓
    (dropGraph (suc tail) index source ⊓ dropGraph target index mapped)

def indexedMapConclusion {α : Type} (F : Program 3) (arg depth tail target : OTerm α) : Formula α :=
  programGraph (scratchMap F) target ![suc tail,arg,depth]

def indexedMapBody {α : Type} (F : Program 3) (arg depth index : OTerm α) : Formula (α ⊕ Fin 4) :=
  let v : Fin 4 → OTerm (α ⊕ Fin 4) := fun i => .var (.inr i)
  (indexedMapFacts F (arg.relabel Sum.inl) (depth.relabel Sum.inl) (index.relabel Sum.inl)
    (v 0) (v 1) (v 2) (v 3)).imp
    (indexedMapConclusion F (arg.relabel Sum.inl) (depth.relabel Sum.inl) (v 2) (v 3))

def indexedMapsAt {α : Type} (F : Program 3) (arg depth index : OTerm α) : Formula α :=
  allBlock (indexedMapBody F arg depth index)

def IndexedScratchMapStep : Prop :=
  ∀ (F : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth index source mapped tail target : OTerm α),
    D B Γ (indexedMapsAt F arg depth index) →
    D B Γ (indexedMapFacts F arg depth (suc index) source mapped tail target) →
    D B Γ (indexedMapConclusion F arg depth tail target)

def OpenIndexedScratchMapSuffix : Prop :=
  ∀ (F : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth index source mapped tail target : OTerm α),
    D B Γ (indexedMapFacts F arg depth index source mapped tail target) →
    D B Γ (indexedMapConclusion F arg depth tail target)

def OpenIndexedScratchMapChoice : Prop :=
  ∀ (F : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth index source mapped tail target picked image : OTerm α),
    D B Γ (indexedMapFacts F arg depth index source mapped tail target) →
    D B Γ (lookupGraph picked index source) →
    D B Γ (lookupGraph image index mapped) →
    D B Γ (programGraph F image ![arg,depth,picked] ⊓ (eqn target z).not)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeIndexedScratchMapTargetsV1
