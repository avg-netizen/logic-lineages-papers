module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAtomicRowsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRankProjectionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPhysicalRouteProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAtomicRowsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalApplicationCertificateConstructors (graph2 pairOf)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (unaryValue binaryValue)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalControlGraphSupportProof (projectionValue successorValue)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalLessThanSupportProof (oneConstantValue)
open ID1Completion.InternalPairing (pairing)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody rawConsRename packedBodyRename unaryRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparseFieldParser (nextRaw scratchTable)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1 (requirementEntry)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRankProjectionProofV1 (exact_LexicalRankProjection)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPhysicalRouteProofV1 (exact_OpenLexicalPhysicalRoute)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAtomicRowsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem termAtTag (F Ann AnnArgs DeclArgs : Program 1) (tag arity : Nat)
    (fields : List (OTerm α)) (value : OTerm α)
    (before after : List (Nat × Nat × Program 4)) (arm : Program 4)
    (rows : requirementTermRows Ann AnnArgs DeclArgs = before ++ (tag,arity,arm) :: after)
    (size : fields.length = arity) (distinct : ∀ row ∈ before, row.1 ≠ tag)
    (run : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (old : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (programGraph arm (value.relabel j)
        ![pairTerm (numeral tag) (packedBody (fields.map (·.relabel j))),old,z,z])) :
    D B Γ (unary (selectedTermRequirements F Ann AnnArgs DeclArgs) value
      (rawCons (numeral tag) (packedBody fields))) := by
  let R := requirementTableStep F Ann AnnArgs DeclArgs
  let p := pairTerm (numeral tag) (packedBody fields)
  apply programCases (scratchTable requirementBase R) ![p,z,z] _
  intro β j Δ old keep table
  simp only [tripleInputsRename,zRelabel,p,typedPairRename,numeralRename,packedBodyRename] at table
  simp only [unaryRename,rawConsRename,packedBodyRename,numeralRename]
  let fs := fields.map (·.relabel j)
  let pp := pairTerm (numeral tag) (packedBody fs)
  let raw := rawCons (numeral tag) (packedBody fs)
  let xs : Fin 4 → OTerm β := ![pp,old,z,z]
  let route := requirementRoute F (requirementTermRows Ann AnnArgs DeclArgs)
  have pRead : D B Δ (programGraph nextRaw raw xs) :=
    unaryValue .succ (.projection 0) raw pp xs (successorValue ![pp]) (projectionValue 0 xs)
  have selected : D B Δ (programGraph (requirementRoute F (before ++ (tag,arity,arm) :: after))
      (value.relabel j) xs) :=
    (exact_OpenLexicalPhysicalRoute F B β Δ tag arity fs before after arm pp old (value.relabel j)
      (by simp only [fs,List.length_map,size]) distinct pRead).mpr (run β j Δ old keep)
  have actual : D B Δ (programGraph route (value.relabel j) xs) := by
    simpa only [route,rows] using selected
  exact (exact_LexicalRankProjection true requirementBase route requirementArgsRow B β Δ pp old
    (value.relabel j) table).mpr actual

theorem exact_OpenLexicalRetainedAtomRequirements : OpenLexicalRetainedAtomRequirements := by
  intro F Ann AnnArgs DeclArgs B α Γ ty name Req
  let rows := requirementTermRows Ann AnnArgs DeclArgs
  constructor
  · apply termAtTag F Ann AnnArgs DeclArgs 0 2 [ty,name] (suc z) [] (rows.drop 1)
      (constantOne 4) rfl rfl (by simp)
    intro β j Δ old keep
    simp only [sucRelabel,zRelabel]
    exact oneConstantValue _
  · apply termAtTag F Ann AnnArgs DeclArgs 3 1 [ty] (suc z) (rows.take 3) (rows.drop 4)
      (constantOne 4) rfl rfl (by intro item mem; simp [rows,requirementTermRows] at mem; rcases mem with h|h|h <;> cases h <;> simp)
    intro β j Δ old keep
    simp only [sucRelabel,zRelabel]
    exact oneConstantValue _

private theorem singleton (index ty entry need : OTerm α)
    (entryGraph : D B Γ (requirementEntry entry index ty))
    (cell : D B Γ (consGraph need entry z)) :
    D B Γ (graph2 singletonRequirement (suc need) index ty) := by
  let pair : Program 2 := pairOf (.projection 0) (.projection 1)
  let payload : Program 2 := .composition consCode ![pair,constantZero 2]
  let xs : Fin 2 → OTerm α := Fin.cons index (Fin.cons ty Fin.elim0)
  have read : D B Γ (programGraph pair entry xs) :=
    binaryValue pairing (.projection 0) (.projection 1) entry index ty xs entryGraph
      (projectionValue 0 xs) (projectionValue 1 xs)
  have output : D B Γ (programGraph payload need xs) :=
    binaryValue consCode pair (constantZero 2) need entry z xs cell read (constantZeroValue xs)
  exact unaryValue .succ payload (suc need) need xs (successorValue ![need]) output

set_option maxHeartbeats 670000 in
theorem exact_OpenLexicalBoundRequirement : OpenLexicalBoundRequirement := by
  intro F Ann AnnArgs DeclArgs B α Γ ty index entry need Req accepted cell
  let rows := requirementTermRows Ann AnnArgs DeclArgs
  let arm : Program 4 := .composition singletonRequirement ![fieldAt 1,fieldAt 0]
  apply termAtTag F Ann AnnArgs DeclArgs 1 2 [ty,index] (suc need) (rows.take 1) (rows.drop 2)
    arm rfl rfl (by intro item mem; simp [rows,requirementTermRows] at mem; cases mem; simp)
  intro β j Δ old keep
  let a := ty.relabel j
  let i := index.relabel j
  let raw := rawCons (numeral 1) (packedBody [a,i])
  let p := pairTerm (numeral 1) (packedBody [a,i])
  let xs : Fin 4 → OTerm β := ![p,old,z,z]
  have rawAt : D B Δ (programGraph nextRaw raw xs) :=
    unaryValue .succ (.projection 0) raw p xs (successorValue ![p]) (projectionValue 0 xs)
  have fields := (packedNode (body := B) (Γ := Δ) (literal 1 1) (numeral 1) [a,i] (literalGraph 1 ![raw])).2
  have r0 : D B Δ (programGraph (fieldAt 0) a xs) :=
    unaryValue (field 0) nextRaw a raw xs fields.1 rawAt
  have r1 : D B Δ (programGraph (fieldAt 1) i xs) :=
    unaryValue (field 1) nextRaw i raw xs fields.2.1 rawAt
  have paired := renameInto accepted j Δ keep
  have stored := renameInto cell j Δ keep
  simp only [requirementEntry,graph2Rename] at paired
  simp only [consGraphRename,zRelabel] at stored
  have output := singleton i a (entry.relabel j) (need.relabel j) paired stored
  simp only [sucRelabel,List.map_cons,List.map_nil]
  exact binaryValue singletonRequirement (fieldAt 1) (fieldAt 0) (suc (need.relabel j)) i a xs output r1 r0

#print axioms exact_OpenLexicalRetainedAtomRequirements
#print axioms exact_OpenLexicalBoundRequirement

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAtomicRowsProofV1
