# Import-complete fresh assembly and lexical binding

`FreshAssemblyTargetsV2` is frozen at
`28d4615f4b6f690ac397c5552e71f7fe92eafda218015b9628cd55a8010f2f16`.
It adds the arithmetic namespace for the existing `Positive` binder.
The exact open-row and raw substitution goals are the same as V1,
whose target failed in `1795862606742603616-2475738`.

`LexicalFreshTargetsV2` is frozen at
`93ebb3c43cbea98a0980a5aa60f2d50de1e60f75ad9bd92b5e90d65c1765f7f5`.
It imports the corrected fresh target. The underlying mathematical
sources are recorded in `FRESH-RAW-ASSEMBLY-SOURCE-MAP.md` and
`LEXICAL-FRESH-SOURCE-MAP.md`.
