# Working proof plan: concrete relative semantic collapse

The relative semantic collapse described here is now checked in native receipt
`1795885768761755627-3140223`, exact `exact_RelativeSemanticCollapse`, with only
standard axioms. This is supporting work, not a numbered adoption.
Read the actual source excerpt9.4.5, now inspected through the critical case.
The unchanged finite ID1 derivation embedding is also still required.

Write Omega=omega1, H_g(X)=sourceOperator Omega g X and psi(g)=sourceCollapse
Omega g. Skolem laws, arithmetic closure, initial-segment control, countability,
monotonicity and restricted strictness of this actual family are natively proved.
Controlled finite cut elimination, original first-order translation/identity and
bounded stage extraction are also proved. Exact evidence is in the root JSON.

For the one fixed original positive body B define the canonical negative closure
formula Theta as `exists n, (body(B,Omega,n) AND negativeMember(Omega,n))` in the
infinitary syntax. Its exact connection to the actual finite closure schema must
be proved during embedding; it is not declared an axiom of the infinitary system.

Prove, by ordinal induction on b, uniformly in g and Gamma:

- g belongs to H_g(empty);
- every ordinal parameter of Gamma belongs to H_g(empty);
- Gamma is in the actual Omega-type fragment;
- H_g derives Theta,Gamma with cut rank Omega and height b;
- then Gamma has capped truth at theta=psi(g+omega^b).

This semantic conclusion is sufficient for the eventual norm theorem. It does
not claim to construct the stronger controlled proof output in Pohlers9.4.5.
Working directly with the concrete family avoids assuming an iteration/addition
identity for a general unproved controlling operator.

For a last rule whose principal formula is in Gamma, apply induction to its
premises, then transfer capped truth from psi(g+omega^b_i) to the larger cap.
Omega-type guarantees this monotonicity. The checked bounded logical-rule and
parameter-closure proofs handle conjunction and disjunction. Cuts have smaller
rank than Omega, so their formulas have no large stage atom; capped truth agrees
with actual truth for the two dual cut formulas.

The critical last rule selects n from Theta. Its premise contains
body(B,Omega,n) AND negativeMember(Omega,n). Controlled inversion gives both
components at the same smaller height b0. Apply induction first to the positive
body component. Unless Gamma already has the desired capped truth, this gives
truth of body(B,theta0,n), hence the original stage at theta0, where
theta0=psi(g+omega^b0).

Put g'=g+omega^b0+1. The original source hull closure proves theta0 belongs to
H_g'(empty): g+omega^b0 is in the larger hull and is below its index. Countability
gives theta0<Omega. Invert negativeMember(Omega,n) at the actual ordinal theta0,
enlarge the operator to H_g', and apply the same smaller-height induction again.
The new body component is negative at the small stage theta0, so capped truth
agrees with the actual negation of the stage already obtained, a contradiction.

The second cap is psi(g'+omega^b0). Its index is below g+omega^b because
omega^b0+1+omega^b0 < omega^(b0+1) <= omega^b. Source collapse monotonicity then
transfers any Gamma truth to the desired cap. The new base g' itself belongs to
H_g'(empty), by arithmetic closure and operator monotonicity. Thus the induction
really applies at the changed base; no norm theorem is inserted as a hypothesis.

Positive-body polarity, capped-translation evaluation and monotonicity,
kept-context inversion, source-index arithmetic and the full collapse induction
are now checked. The remaining input is the actual finite ID1 atom embedding.

Once finite atom embedding supplies cut rank Omega+k and height below
Lambda=epsilon(Omega+1), checked finite cut elimination preserves that bound.
Use the collapse result at g=0. Its index omega^b is below Lambda and belongs to
H_Lambda(empty); checked restricted strictness gives psi(omega^b)<source BH.
The resulting capped positive atom is exactly an original stage below that BH.
