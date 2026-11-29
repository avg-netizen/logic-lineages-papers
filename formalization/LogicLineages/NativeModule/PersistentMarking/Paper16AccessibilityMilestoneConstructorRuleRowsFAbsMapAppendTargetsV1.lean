module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsMapAppendTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructors (graph2 graph3)
open ID1Completion.InternalApplicationValidityStackAppend (append)
open ID1Completion.InternalClosedPrograms (allBlock)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)

abbrev mapped {α : Type} (F : Program 3) (raw arg depth out : OTerm α) : Formula α :=
  graph3 (scratchMap F) out raw arg depth

abbrev appended {α : Type} (left right out : OTerm α) : Formula α := graph2 append out left right

def mapAppendClause {α : Type} (F : Program 3)
    (front suffix arg depth mappedSuffix joined mappedFront mappedJoined : OTerm α) : Formula α :=
  (appended front suffix joined ⊓
    (mapped F front arg depth mappedFront ⊓ mapped F joined arg depth mappedJoined)).imp
    (appended mappedFront mappedSuffix mappedJoined)

def mapAppendMatrix {α : Type} (F : Program 3) (front suffix arg depth mappedSuffix : OTerm α) :
    Formula (α ⊕ Fin 3) :=
  mapAppendClause F (front.relabel Sum.inl) (suffix.relabel Sum.inl) (arg.relabel Sum.inl)
    (depth.relabel Sum.inl) (mappedSuffix.relabel Sum.inl) (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2))

def mapAppendAt {α : Type} (F : Program 3) (front suffix arg depth mappedSuffix : OTerm α) : Formula α :=
  allBlock (mapAppendMatrix F front suffix arg depth mappedSuffix)

def mapAppendMotive {α : Type} (F : Program 3) (suffix arg depth mappedSuffix : OTerm α) :
    Formula (α ⊕ Fin 1) :=
  mapAppendAt F (.var (.inr 0)) (suffix.relabel Sum.inl) (arg.relabel Sum.inl)
    (depth.relabel Sum.inl) (mappedSuffix.relabel Sum.inl)

/-- The arguments in FAbs are a genuine append singleton. Its image
uses the same ordered scratch append with the original callback. -/
def OpenScratchMapAppend : Prop :=
  ∀ (F : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (front suffix arg depth mappedSuffix joined mappedFront mappedJoined : OTerm α),
    D B Γ (mapped F suffix arg depth mappedSuffix) →
    D B Γ (appended front suffix joined) →
    D B Γ (mapped F front arg depth mappedFront) →
    D B Γ (mapped F joined arg depth mappedJoined) →
    D B Γ (appended mappedFront mappedSuffix mappedJoined)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsMapAppendTargetsV1
