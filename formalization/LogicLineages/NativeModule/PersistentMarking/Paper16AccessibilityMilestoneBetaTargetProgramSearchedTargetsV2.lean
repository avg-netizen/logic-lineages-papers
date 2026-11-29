module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramWitnessScanTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (conjunction constantZero)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseCoverScratch (scratchVertices)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalFreshProbeDispatchProgram (literal predOne)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralBetaLeafProof (instanceAt)
open Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3
  (applicationSeed applicationAddress applicationCheck rawBetaWitness)
open Paper16AccessibilityMilestoneBetaTargetProgramWitnessScanTargetsV1 (witnessScan)

/-- A bounded witness stores the original operands together and keeps the
actual raw source as its own coordinate. The fourth coordinate is the
size of the search list and is unused by the checked hop. -/
def atWitnessSlot (p : Program 1) (i : Fin 4) : Program 4 :=
  .composition p ![.projection i]

def unbundle : Fin 3 → Program 4 :=
  ![atWitnessSlot cellHead 0,atWitnessSlot cellTail 0,.projection 1]

def witnessApplication (L : Program 3) : Program 4 :=
  .composition (applicationAddress L) unbundle

def witnessInstance (U : Program 2) : Program 4 :=
  .composition predOne
    ![.composition (instanceAt U) ![.projection 2,constantZero 4,constantZero 4] ]

/-- Certificate constructor on the literal original source, singleton
result and selected destination. -/
def witnessCertificate : Program 3 :=
  let nilCode := constantZero 3
  let edge := consOf (literal 3 1)
    (consOf (.projection 0) (consOf (.projection 1) (consOf rawBetaWitness nilCode)))
  consOf (literal 3 2) (consOf (.projection 2) (consOf edge nilCode))

def witnessTape (U : Program 2) : Program 4 :=
  .composition witnessCertificate ![.projection 2,witnessInstance U,atWitnessSlot rawLeast 1]

/-- A candidate is accepted only by the original guarded application and
original physical hop at its literal root-beta witness. -/
def witnessCheck (p h L : Program 3) (U : Program 2) : Program 4 :=
  conjunction (.composition (applicationCheck p L) unbundle)
    (.composition h ![witnessApplication L,witnessTape U,.projection 1])

def applicationPool (C : Program 3) (s : Settings) : Program 3 :=
  .composition (scratchVertices C s) ![applicationSeed]

def betaSearch (p h L C : Program 3) (s : Settings) (U : Program 2) : Program 3 :=
  .composition (witnessScan (witnessCheck p h L U))
    ![applicationPool C s,consOf (.projection 0) (.projection 1),.projection 2]

/-- The original accepted witness for a source member runs the concrete
searched beta program on the supplied destination. -/
def BetaSearchIntro : Prop :=
  ∀ (p h L C : Program 3) (s : Settings) (U : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (x u y pool q : OTerm α),
    D B Γ (programGraph (applicationPool C s) pool ![x,u,y]) →
    D B Γ (memberGraph pool q) →
    D B Γ (acceptEdge (witnessCheck p h L U) (rawCons x u) y q pool) →
    D B Γ (programGraph (betaSearch p h L C s U) (suc z) ![x,u,y])

/-- A success of the concrete searched beta program yields its actual
original pool result and a physically accepted raw witness in that pool. -/
def BetaSearchCases : Prop :=
  ∀ (p h L C : Program 3) (s : Settings) (U : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (x u y : OTerm α) (goal : Formula α),
    D B Γ (programGraph (betaSearch p h L C s U) (suc z) ![x,u,y]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (pool q : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D B Δ (programGraph (applicationPool C s) pool ![x.relabel j,u.relabel j,y.relabel j]) →
      D B Δ (memberGraph pool q) →
      D B Δ (acceptEdge (witnessCheck p h L U) (rawCons (x.relabel j) (u.relabel j)) (y.relabel j) q pool) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedTargetsV2

