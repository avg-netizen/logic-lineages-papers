# Actual fresh variable and its application

`FreshSourceApplication` opens the installed typed probe in the
arithmetic derivation. It simultaneously supplies the same fresh
variable, its scalar carrier proof, its free-variable tag proof and
the accepted original application. This supplies the probe in
`ordinals.tex`, lines 129–131, and the free-carrier side of
`LambdaInvariantRows.variableTarget`. The beta step from that
accepted application is a separate obligation.
