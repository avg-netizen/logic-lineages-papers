module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapCasesTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralScratchEraseDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalLiteralScratchErase (state)

def scratchEraseHit {α : Type} (raw needle code rest : OTerm α) : Formula α :=
  graph2 state code raw needle ⊓ graph2 ID1Completion.InternalPairing.pairing code (suc z) rest

/-- Source-shape inversion of successful physical erasure. Its head-hit
case reads the exact residual tail. Its tail-hit case keeps the identical
head and gives the actual earlier erased result. -/
def ScratchEraseCases : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw needle code rest : OTerm α) (goal : Formula α),
    D B Γ (scratchEraseHit raw needle code rest) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (consGraph (raw.relabel j) (needle.relabel j) (rest.relabel j)) →
      D B Δ (goal.relabel j)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (head tail subCode subRest : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (consGraph (raw.relabel j) head tail) →
      D B Δ (consGraph (rest.relabel j) head subRest) →
      D B Δ (scratchEraseHit tail (needle.relabel j) subCode subRest) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesTargetsV1
