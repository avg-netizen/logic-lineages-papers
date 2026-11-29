# Stack program assembly

Source: `ordinals.tex` lines 183–187 and the `StackPrograms`, `depthZero`,
`depthTotal`, `instFree`, `instBottom`, `instEmpty`, and `emptyBound`
fields of the frozen structural and open-row targets. The assembly chooses
the actual compiled raw and lexical programs and uses the same `A.least`
for result normalization. The constructor recognizers are taken as inputs
to this stack packet. `PushedStackTargetContext` uses only the actual typed
cell selection and the newest argument's given context graph, as required
for the witness in the lambda branch.
