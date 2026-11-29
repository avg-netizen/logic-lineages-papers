# Sources and exact theory

Paul Gorbow, *A genuinely untyped explanation of common belief and knowledge*, The Review of Symbolic Logic 18 (2025), no. 1, 160–185, [DOI](https://doi.org/10.1017/S175502032400025X), [publisher text](https://www.cambridge.org/core/journals/review-of-symbolic-logic/article/genuinely-untyped-explanation-of-common-belief-and-knowledge/FD5A6FAEFB8B073742CF33ADBDDABBE5), supplies the source theories, fixed-point constructor and question in concluding discussion 5(d).

The manuscript uses the published DCB/FS/KT axioms, Equation (8)'s fixed point, and the original DCB-indexed provability predicate. Its consistency case is exactly Base = PA(L), with the source's standard definitional syntactic apparatus. It does not silently replace the index by KT or strengthen Base arbitrarily. The source's domains allow full-language sentences and one-free-variable selectors.

Löb's provability metatheorem is a published input, also supplied by Gorbow's Theorem 2. The local proof derives the needed provability implication and applies that theorem; no modal Löb axiom is assumed. Gorbow's Theorem 15 and Corollary 16 give published consistency background. The manuscript additionally includes the direct single-agent eventual-validity construction and checks all theorem rules and the actual UBF schema.

The local results are the DCB collapse, selector-sensitive KT equivalences, explicit theorem/common-knowledge counterinstance, and its finite-iteration consequence. Every local argument appears in the paper. These statements do not classify arithmetic-only necessitation, arbitrary stronger bases or every other extension mentioned in the source discussion.

The 29 November 2026 revision fills a literal-code step that was explicit in
the Lean development but omitted from the prose. A D-provable implication
transports through the same chosen common-knowledge constructor: the proof
uses its two actual fixed-point instances, selected distribution and Löb's
theorem. This connects the selector-guarded counterexample with the displayed
simplified sentence while retaining their different codes. The correspondence
is recorded by `ChosenCommonKnowledgeTransport.StatementChecks.exactImplication`
and `exactDisplayedCommonKnowledge`, followed by
`SameSourceLiteralCounterexample.Proof.exactSource`, under
`formalization/LogicLineages/ComputabilityKnowledge/CertifiedSourceProvabilityCompletion/Continuation20261117/`.
No numbered theorem is changed by the prose completion.
