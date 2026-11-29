module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLambdaExchangeTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLexicalShapeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLambdaExchangeOpenProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept conjunctionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (equalityOfAcceptance)
open ID1Completion.InternalEqualityTestCompositionProof (equalityOfEqual)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverLambdaLexicalShapeProof (actualLambdaLexicalShape)
open Paper16AccessibilityMilestoneBetaInstanceTransportLambdaExchangeTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem onSlot (P : Program 1) (i : Fin 2) (xs : Fin 2 → OTerm α) (value : OTerm α) :
    D B Γ (unary P value (xs i)) ↔ D B Γ (programGraph (lambdaExchangeAt P i) value xs) := by
  have projection (j : Fin 1) :
      D B Γ (programGraph (.projection i) ((![xs i] : Fin 1 → OTerm α) j) xs) := by
    obtain rfl := Fin.eq_zero j
    exact projectionValue i xs
  exact ⟨fun native => compositionValue P (fun _ : Fin 1 => .projection i) value xs ![xs i] native projection,
    fun placed => compositionRecover P (fun _ : Fin 1 => .projection i) value xs ![xs i] placed projection⟩

private theorem onPair (P F G : Program 2) (xs : Fin 2 → OTerm α) (out x y : OTerm α)
    (head : D B Γ (programGraph F x xs)) (tail : D B Γ (programGraph G y xs)) :
    D B Γ (programGraph P out ![x,y]) ↔ D B Γ (programGraph (.composition P ![F,G]) out xs) := by
  have reads (j : Fin 2) : D B Γ
      (programGraph ((![F,G] : Fin 2 → Program 2) j) ((![x,y] : Fin 2 → OTerm α) j) xs) :=
    Fin.cases head (Fin.cases tail (fun impossible => Fin.elim0 impossible)) j
  exact ⟨fun truth => compositionValue P ![F,G] out xs ![x,y] truth reads,
    fun tape => compositionRecover P ![F,G] out xs ![x,y] tape reads⟩

private theorem both (P Q : Program 2) (xs : Fin 2 → OTerm α) :
    D B Γ (programGraph (conjunction P Q) (suc z) xs) ↔
      D B Γ (programGraph P (suc z) xs) ∧ D B Γ (programGraph Q (suc z) xs) :=
  ⟨fun accepted => by
     obtain ⟨checked⟩ := conjunctionRecover P Q xs accepted
     exact ⟨⟨Derivation.conjunctionLeft checked⟩,⟨Derivation.conjunctionRight checked⟩⟩,
   fun h => conjunctionAccept P Q xs h.1 h.2⟩

set_option maxHeartbeats 400000 in
theorem exact_OpenLiteralLambdaExchange : OpenLiteralLambdaExchange := by
  intro X V B α Γ dom child dom' child' q r
  let xs : Fin 2 → OTerm α := ![q,r]
  let headerQ := lambdaExchangeAt (header 2 2) 0
  let headerR := lambdaExchangeAt (header 2 2) 1
  let vq := lambdaExchangeAt V 0
  let vr := lambdaExchangeAt V 1
  let binders := lambdaExchangeBinders
  let children := lambdaExchangeBodies X
  let tail := conjunction binders children
  let validRight := conjunction vr tail
  let validBoth := conjunction vq validRight
  have L := actualLambdaLexicalShape (body := B) (Γ := Γ) dom child
  have R := actualLambdaLexicalShape (body := B) (Γ := Γ) dom' child'
  have headerLeft : D B Γ (programGraph headerQ (suc z) xs) :=
    (onSlot (header 2 2) 0 xs (suc z)).mp L.lambdaYes
  have headerRight : D B Γ (programGraph headerR (suc z) xs) :=
    (onSlot (header 2 2) 1 xs (suc z)).mp R.lambdaYes
  have dL := (onSlot (field 0) 0 xs dom).mp L.domainRead
  have dR := (onSlot (field 0) 1 xs dom').mp R.domainRead
  have cL := (onSlot (field 1) 0 xs child).mp L.childRead
  have cR := (onSlot (field 1) 1 xs child').mp R.childRead
  have readDomains : D B Γ (programGraph equalityTest (suc z) ![dom,dom']) ↔
      D B Γ (programGraph binders (suc z) xs) :=
    onPair equalityTest (lambdaExchangeAt (field 0) 0) (lambdaExchangeAt (field 0) 1)
      xs (suc z) dom dom' dL dR
  have readChildren : D B Γ (programGraph X (suc z) ![child,child']) ↔
      D B Γ (programGraph children (suc z) xs) :=
    onPair X (lambdaExchangeAt (field 1) 0) (lambdaExchangeAt (field 1) 1)
      xs (suc z) child child' cL cR
  constructor
  · intro held
    have active := successorBranchElim headerQ X (lambdaExchangeActive X V) (suc z) z xs headerLeft held
    have checked := ((both headerR validBoth xs).mp active).2
    obtain ⟨leftSyntax,rest⟩ := (both vq validRight xs).mp checked
    obtain ⟨rightSyntax,branches⟩ := (both vr tail xs).mp rest
    obtain ⟨eqReport,childReport⟩ := (both binders children xs).mp branches
    exact ⟨(onSlot V 0 xs (suc z)).mpr leftSyntax,(onSlot V 1 xs (suc z)).mpr rightSyntax,
      equalityOfAcceptance dom dom' (readDomains.mpr eqReport),readChildren.mpr childReport⟩
  · rintro ⟨leftSyntax,rightSyntax,same,childAccepted⟩
    have payload := (both binders children xs).mpr
      ⟨readDomains.mp (equalityOfEqual dom dom' same),readChildren.mp childAccepted⟩
    have right := (both vr tail xs).mpr ⟨(onSlot V 1 xs (suc z)).mp rightSyntax,payload⟩
    have checked := (both vq validRight xs).mpr ⟨(onSlot V 0 xs (suc z)).mp leftSyntax,right⟩
    have active := (both headerR validBoth xs).mpr ⟨headerRight,checked⟩
    exact successorBranchIntro headerQ X (lambdaExchangeActive X V) (suc z) z xs headerLeft active

#print axioms exact_OpenLiteralLambdaExchange

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLambdaExchangeOpenProofV1
