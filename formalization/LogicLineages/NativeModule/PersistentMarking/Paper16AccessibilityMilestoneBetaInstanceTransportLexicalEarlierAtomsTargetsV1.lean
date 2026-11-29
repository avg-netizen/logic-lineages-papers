module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierNonAtomTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverTypeLeavesTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLexicalSlotTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierAtomsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open NumberedWindowInternalCoverTypeLeavesTargets (typeLeafTerm)
open NumberedWindowInternalCoverNumberedTypeWindowTargets (numberedTypeWindow)
open NumberedWindowInternalSettingsGrammarGuardDefinitions (grammarTypeAt)
open NumberedWindowInternalAuxWindowOpenTargets (windowGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierNonAtomTargetsV1 (earlierSeed)

def OpenEarlierNamedWindow : Prop :=
  ∀ (s : Settings) (seed : Program 2) (T : Program 1) (bound : Bool)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty index : OTerm α),
    D B Γ (programGraph seed (suc ty) ![ctx,namedTerm bound.toNat ty index]) →
    D B Γ (unary (grammarTypeAt s) (suc z) ty) →
    (bound = true → D B Γ (programGraph slotCheck (suc z) ![index,ctx,ty])) →
    D B Γ (windowGraph (numberedTypeWindow s (earlierSeed seed T) T)
      ctx ty (namedTerm bound.toNat ty index))

def OpenEarlierTypeLeafWindow : Prop :=
  ∀ (s : Settings) (seed : Program 2) (T : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty parsed : OTerm α),
    D B Γ (parserGraph (suc parsed) ctx) →
    D B Γ (unary T (suc z) ty) →
    D B Γ (unary (grammarTypeAt s) (suc z) ty) →
    D B Γ (windowGraph (numberedTypeWindow s (earlierSeed seed T) T) ctx ty (typeLeafTerm ty))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierAtomsTargetsV1
