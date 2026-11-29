module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierGuardsTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypeMembershipProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierGuardsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalLiteralTypeMembershipProof (exact_FiniteProgramImageTransfer)
open NumberedWindowInternalSettingsGrammarGuardDefinitions (grammarTypeAt refitGuard)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (finiteTypeProgram)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierGuardsTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenLexicalFiniteMember : OpenLexicalFiniteMember := by
  intro codes B α Γ ty
  let code := Encodable.encode codes
  let parts : Fin 2 → Program 1 := ![literal 1 code,.projection 0]
  let inputs : Fin 2 → OTerm α := ![numeral code,ty]
  have calls (i : Fin 2) : D B Γ (programGraph (parts i) (inputs i) ![ty]) :=
    Fin.cases (literalGraph code ![ty])
      (Fin.cases (projectionValue 0 ![ty]) (fun j => Fin.elim0 j)) i
  exact ⟨fun held => compositionRecover scratchMember parts (suc z) ![ty] inputs held calls,
    fun found => compositionValue scratchMember parts (suc z) ![ty] inputs found calls⟩

theorem exact_OpenLexicalEarlierTypeReports : OpenLexicalEarlierTypeReports := by
  intro s inside TV B α Γ ty valid member
  have window : D B Γ (literalMembership s.window.1 ty) :=
    (exact_OpenLexicalFiniteMember s.window.1 B α Γ ty).mp member
  have identity : D B Γ (unary (.projection 0) ty ty) := projectionValue 0 ![ty]
  have included (code : Nat) (found : code ∈ s.window.1) :
      evaluate (.projection 0) (code ::ᵥ nil) ∈ s.types := by
    change code ∈ s.types
    exact inside code found
  have grammar : D B Γ (literalMembership s.types ty) :=
    exact_FiniteProgramImageTransfer (.projection 0) s.window.1 s.types included B α Γ ty ty window identity
  have guard : D B Γ (unary (grammarTypeAt s) (suc z) ty) :=
    (exact_OpenLexicalFiniteMember s.types B α Γ ty).mpr grammar
  let T := finiteTypeProgram s TV
  have finite : D B Γ (unary T (suc z) ty) :=
    conjunctionAccept TV (literalMember s.window.1) ![ty] valid member
  have core : D B Γ (unary (refitGuard s T) (suc z) ty) :=
    conjunctionAccept T (grammarTypeAt s) ![ty] finite guard
  let Tg := selectedBiAuxType s T TV
  have primary : D B Γ (unary Tg (suc z) ty) :=
    conjunctionAccept (refitGuard s T) TV ![ty] core valid
  have earlier : D B Γ (unary (refitGuard s Tg) (suc z) ty) :=
    conjunctionAccept Tg (grammarTypeAt s) ![ty] primary guard
  exact ⟨window,grammar,guard,primary,earlier⟩

#print axioms exact_OpenLexicalFiniteMember
#print axioms exact_OpenLexicalEarlierTypeReports

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierGuardsProofV1
