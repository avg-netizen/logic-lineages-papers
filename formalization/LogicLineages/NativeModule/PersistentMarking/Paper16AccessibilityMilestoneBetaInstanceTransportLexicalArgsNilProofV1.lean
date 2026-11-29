module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsNilTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsNilProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (unaryValue binaryValue pairLeft pairRight)
open ID1Completion.InternalControlGraphSupportProof (compositionValue recursionZeroValue programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalLessThanSupportProof (oneConstantValue)
open ID1Completion.InternalListCodec (consCode headCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consDestruction)
open ID1Completion.InternalPairing (pairing)
open ID1Completion.InternalTagArithmeticSyntaxProof (zRelabel sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc unary)
open NumberedWindowInternalSparseFieldParser (scratchBase scratchStep scratchTable scratchRow)
open Paper16AccessibilityMilestoneStructuralStackRawRankProjectionTargetsV1 (selectedRawRow)
open Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1 (exact_RawRankSelectedRow)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRankTargetsV1 (lexicalColumn)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsNilTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem atZero (R : Program 4) (row : OTerm α)
    (pair : D B Γ (graph2 pairing row z (suc z))) :
    D B Γ (unary (selectedRawRow requirementBase R) row z) := by
  apply (exact_RawRankSelectedRow requirementBase R B α Γ z row).mpr
  apply programCases consCode ![row,z] _
  intro β j Δ table keep built
  simp only [binaryInputsRename,zRelabel] at built
  have given := renameInto pair j Δ keep
  simp only [graph2Rename,sucRelabel,zRelabel] at given
  simp only [programRename,tripleInputsRename,zRelabel]
  let found := row.relabel j
  let params : Fin 2 → OTerm β := ![z,z]
  have base : D B Δ (programGraph requirementBase found params) :=
    binaryValue pairing (constantZero 2) (constantOne 2) found z (suc z) params given
      (constantZeroValue params) (oneConstantValue params)
  have cell : D B Δ (consGraph table found z) := by
    have tape : (Fin.cons found (Fin.cons z Fin.elim0) : Fin 2 → OTerm β) = ![found,z] := by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (fun q => Fin.elim0 q)) i
    change D B Δ (programGraph consCode table (Fin.cons found (Fin.cons z Fin.elim0)))
    rw [tape]
    exact built
  have start : D B Δ (programGraph (scratchBase requirementBase) table params) :=
    binaryValue consCode requirementBase (constantZero 2) table found z params cell base
      (constantZeroValue params)
  have memo := recursionZeroValue (scratchBase requirementBase) (scratchStep R) table params start
  obtain ⟨contents⟩ := consDestruction table found z cell
  exact unaryValue headCode (scratchTable requirementBase R) found table ![z,z,z]
    ⟨Derivation.conjunctionLeft contents⟩ memo

private theorem nilColumn (R : Program 4) (term : Bool) :
    let value := if term then z else suc z
    D B Γ (unary (after (lexicalColumn term) (selectedRawRow requirementBase R)) value z) := by
  intro value
  let target := unary (after (lexicalColumn term) (selectedRawRow requirementBase R)) value z
  apply programCases pairing ![z,suc z] target
  intro β j Δ row keep actual
  simp only [binaryInputsRename,sucRelabel,zRelabel] at actual
  have pair : D B Δ (graph2 pairing row z (suc z)) := by
    have tape : (Fin.cons z (Fin.cons (suc z) Fin.elim0) : Fin 2 → OTerm β) = ![z,suc z] := by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (fun q => Fin.elim0 q)) i
    change D B Δ (programGraph pairing row (Fin.cons z (Fin.cons (suc z) Fin.elim0)))
    rw [tape]
    exact actual
  have old := atZero R row pair
  cases term
  · simp only [target,unaryRename,value,Bool.false_eq_true,if_false,sucRelabel,zRelabel,
      lexicalColumn,after]
    exact unaryValue _ _ (suc z) row ![z] (pairRight row z (suc z) pair) old
  · simp only [target,unaryRename,value,if_true,zRelabel,lexicalColumn,after]
    exact unaryValue _ _ z row ![z] (pairLeft row z (suc z) pair) old

theorem exact_OpenLexicalNilColumns : OpenLexicalNilColumns := by
  intro F Ann AnnArgs DeclArgs B α Γ
  let R := requirementTableStep F Ann AnnArgs DeclArgs
  exact ⟨nilColumn R true,nilColumn R false⟩

#print axioms exact_OpenLexicalNilColumns

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsNilProofV1
