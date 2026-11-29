# Published sources and mathematical dependencies

The bibliography in `references.bib` is the paper's mathematical reference
list. No private research packet is needed to read or build the paper.

| Published source | Interface used |
| --- | --- |
| Gunnar Wilken and Andreas Weiermann, *Derivation Lengths Classification of Gödel's T Extending Howard's Assignment*, LMCS 8(1:19), 2012, DOI 10.2168/LMCS-8(1:19)2012 | Original literal system T and the structural ordering question. |
| Cynthia Kop, *Higher Order Termination*, doctoral thesis, Vrije Universiteit Amsterdam, 2012, Chapter 5 | Marked recursive comparisons and numbered computability architecture. The relation in this paper is defined and proved separately. |
| Wolfram Pohlers, *Proof Theory: The First Step into Impredicativity*, Springer, 2009, DOI 10.1007/978-3-540-69319-2 | Definitions 6.3.1, 6.3.5 and 9.1.2, Lemma 6.5.2, and Theorems 9.5.5–9.5.6 supply the stage/rank convention and the individual positive-inductive-membership norm bound. |
| Harold Simmons, *A Comparison of Two Systems of Ordinal Notations*, Archive for Mathematical Logic 43, 65–83, 2004, DOI 10.1007/s00153-003-0177-z | Full finite-type function spaces and full-prefix iteration, terminal-zero extractors, exact tower calibration, and the norm-controlled Veblen collapse convention. |
| Harold Simmons, *Fruitful and Helpful Ordinal Functions*, Archive for Mathematical Logic 47, 677–709, 2008, DOI 10.1007/s00153-008-0102-6 | Theorem 5.10 supplies helpfulness; Lemma 6.6 and its following identity identify the direct Veblen base pair. |

The manuscript supplies the ordinary-final cut, exact finite observer,
strict numerical label lowering, finite-window locality, arithmetic
accessibility, native realizers, and endpoint cofinality arguments in full.
The lower bound uses the same confined relation whose upper bound is proved.
Descending height is not identified with a linear-extension order type.

## Relationship to the earlier public source

The previous public source was read at commit
`4028a9e34506f4339af2992749464cf2d4d55eb9`. The checked obstruction to the
earlier local stable-pair presentation is not removed. The new strict rule
allows persistent marking of an already-marked source; its numerical
simulation instead strictly lowers a finite label. The auxiliary cut relation
can have reflexive marked strict judgments and is not used for accessibility.
The head window retains original head declarations after retyping.

The manuscript makes no allegation that Kop's published theorem is false.
No old source-correspondence or global composition theorem is imported as a
theorem about this new relation. The existing Lean register is a separate
record of what has actually been checked. Preparation and mathematical hand
review were carried out by OpenAI Codex under the repository owner's direction.
All 38 numbered statements now have exact source-matched Lean acceptance
records in the [current register](../formalization/CURRENT-COMPARISON-TARGETS.json),
completed on 29 November 2026. This records focused proof checks, with the
fixed-point structural scope and corrected backward realization direction;
it does not certify every unnumbered prose step or claim a full-root/CI build,
independent human review, or historical priority.
