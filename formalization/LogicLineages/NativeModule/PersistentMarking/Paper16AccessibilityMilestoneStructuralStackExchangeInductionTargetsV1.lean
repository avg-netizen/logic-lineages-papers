module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionDefinitions

/-! Simultaneous term/list image preservation at the original sparse pair rank. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalStrongInduction (below)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (structuralSyntax structuralArgsSyntax)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D exchangeProjection)
open Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageTargetsV1 (rawExchangeImage)

structure ExchangeImagePrograms where
  head : Program 2
  declaration : Program 1
  bound : Program 3
  annotation : Program 1
  type : Program 1
  headSyntax : Program 1

def imageExchange (P : ExchangeImagePrograms) (terms : Bool) :=
  exchangeProjection terms P.head P.declaration rawExchangeBag

def imageSyntax (P : ExchangeImagePrograms) (terms : Bool) : Program 1 :=
  if terms then structuralSyntax P.annotation P.type P.headSyntax
  else structuralArgsSyntax P.annotation P.type P.headSyntax

def exchangeImagePremises {α : Type} (P : ExchangeImagePrograms) (terms : Bool)
    (rawPair : OTerm α) (v : Fin 6 → OTerm α) : Formula α :=
  eqn (pairTerm (v 0) (v 1)) rawPair ⊓
    (unary (imageSyntax P terms) (suc z) (v 0) ⊓
      (unary (imageSyntax P terms) (suc z) (v 1) ⊓
        (programGraph (imageExchange P terms) (suc z) ![v 0,v 1] ⊓
          (matrixColumnReport terms P.bound (v 2) (v 3) (v 0) (v 4) ⊓
            matrixColumnReport terms P.bound (v 2) (v 3) (v 1) (v 5)))))

def exchangeImageLaw {α : Type} (P : ExchangeImagePrograms) (terms : Bool) (rawPair : OTerm α)
    (v : Fin 6 → OTerm α) : Formula α :=
  (exchangeImagePremises P terms rawPair v).imp (rawExchangeImage (imageExchange P terms) (v 4) (v 5))

def exchangeImageBody {α : Type} (P : ExchangeImagePrograms) (terms : Bool)
    (rawPair : OTerm α) : Formula (α ⊕ Fin 6) :=
  exchangeImageLaw P terms (rawPair.relabel Sum.inl) (fun i => .var (.inr i))

def exchangeImageAt {α : Type} (P : ExchangeImagePrograms) (rawPair : OTerm α) : Formula α :=
  allBlock (exchangeImageBody P true rawPair) ⊓ allBlock (exchangeImageBody P false rawPair)

def exchangeImagePredicate {α : Type} (P : ExchangeImagePrograms) : Formula (α ⊕ Fin 1) :=
  exchangeImageAt P (.var (.inr 0))

def exchangeImageBelow {α : Type} (P : ExchangeImagePrograms) (rawPair : OTerm α) : Formula α :=
  below (exchangeImagePredicate P) rawPair

def ExchangeImagesStep : Prop :=
  ∀ (P : ExchangeImagePrograms) (terms : Bool) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (a b input depth l r : OTerm α),
    D B Γ (exchangeImageBelow P (pairTerm a b)) →
    D B Γ (unary (imageSyntax P terms) (suc z) a) →
    D B Γ (unary (imageSyntax P terms) (suc z) b) →
    G B Γ (imageExchange P terms) (suc z) ![a,b] →
    D B Γ (matrixColumnReport terms P.bound input depth a l) →
    D B Γ (matrixColumnReport terms P.bound input depth b r) →
    D B Γ (rawExchangeImage (imageExchange P terms) l r)

def OpenExchangeMatrixImages : Prop :=
  ∀ (P : ExchangeImagePrograms) (terms : Bool) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (a b input depth l r : OTerm α),
    D B Γ (unary (imageSyntax P terms) (suc z) a) →
    D B Γ (unary (imageSyntax P terms) (suc z) b) →
    G B Γ (imageExchange P terms) (suc z) ![a,b] →
    D B Γ (matrixColumnReport terms P.bound input depth a l) →
    D B Γ (matrixColumnReport terms P.bound input depth b r) →
    D B Γ (rawExchangeImage (imageExchange P terms) l r)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
