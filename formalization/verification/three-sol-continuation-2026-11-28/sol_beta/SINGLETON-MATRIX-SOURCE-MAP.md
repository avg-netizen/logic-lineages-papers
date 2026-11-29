# Physical singleton table

`SingletonMatrixTargetsV1`, frozen at
`7d88f210fa3eb5a44667ce33cd9bc95a6b6b9834ffb156b945f4bc3d5e4c01de`,
defines one physical scratch recursion over the usual source pair
`pair depth raw`. The inserted code is a passive parameter. The
previous table row has both the transformed term and the transformed
argument list, stored in an original raw cell. The lambda, ordinary,
numbered, auxiliary, and argument-list rows use smaller actual pair
keys. It uses the same substitution constructors as
`NumberedWindowSingletonAlgorithm` with the existing bound callback and
actual syntax tests around the result.

`SingletonRankTargetsV1`, frozen at
`e84c9a4fb297a79e4d9d831ad0313f22aefdcb6eb0b6849236733c3b68fb50c9`,
states the numeric and original-calculus strict decrease at both
ordinary (same-depth) and lexical lambda (incremented-depth) children.
The original raw-cons bounds carry the lambda child through its three
nested cells, leaving enough strict slack for the lexically incremented
pair coordinate. Calibration of the full matrix and result admission
in the typed window are separate proof obligations.

`SingletonLookupTargetsV1`, frozen at
`4c7eb388d7d6305cd59ba13a5e9f062fc5c5e2d3c0f4a4d9c27bb192f393838b`,
reads the binder depth and raw code from the ordinary pair at the actual
next index. It proves that an actual stage lookup on a strictly smaller
pair reads the exact same recursive table call on that child and the
same passive input. The two directions use respectively graph recovery
and graph introduction with the same computed offset. The stored term
can be read from an actual combined term/argument row.

`SingletonLambdaCasesTargetsV1`, frozen at
`947c7af15532b53ea605d2994b817920a84152baff9456f49713ce36964cc2d6`,
uses the same actual bound callback, insertion, and table on both
calls. The transformed child under the binder is read at its
incremented-depth pair. The original tag-two constructor is rebuilt
and its value is read back through the actual parent table.

`SingletonNumericTargetsV1`, frozen at
`e44dccc564d24093f295d92cf641d43a50c3ce04d727378f9c00850c3f6e1503`,
is the direct evaluation counterpart of the same raw keys and table
calls. It exposes both row components at the input's predecessor and
reads any existing original raw field. This lets the final all-input
calibration compare the physical programs constructor by constructor.

`SingletonRowsTargetsV1`, frozen at
`ee1016f00f0659b323c3807571657be71923db59b9b25340b512635fccef767b`,
gives all seven raw term constructors, empty Args, and cons Args for
the physical matrix with an arbitrary bound callback. Its proof
uses the actual row evaluator and predecessor table, with direct
original packed fields and child keys. No external syntax
substitution theorem is assumed at this interface.

`SingletonMatrixFitProofV1` proves `ConcreteSingletonMatrixFit`
from the full constructor rows. The argument and body syntax tests
handle raw numbers that fail to decode. Valid raw numbers reduce
to the original mutual term/argument-list substitution equations.
The bound row uses the original shift callback and the original
singleton calibration at named bound keys. The result law is
`DepthInstanceFit` on all natural inputs.

`SingletonTableCasesTargetsV1`, frozen at
`abe33f13506b0efe8a406a783eead9349ef298920efc7c6b982f4a849eb52264`,
exports the physical previous table and both output members at any
positive pair key. The lambda inversion uses the totality of those
same child row calls, then functionality of the actual emitted
parent graph to expose its exact transformed lambda body.
