# Native N_B comparison, current exact obligations

NativeGammaProofV1 and NativeGammaOrbitProofV1 are checked comparison functions,
not an identification of N_B. Their actual fix of the ordinary Veblen diagonal
has the right critical class, and the value at omega is gamma0. The target
N_B remains exactly NativeTowerSequenceTargets.veblenValue.

The source definitions are ordinals.tex(B), and NativeTowerProof's public
exact towerValue_zero/towerValue_one equations. The manuscript cites Simmons
2008 Lemma6.6 for N_B(omega)=gamma0 and the explicit following identity.
No theorem is adopted just from that citation.

Next construction:

1. For a normal F, enumerate insert0(range F) by augmentedEnum. This starts
   from the same physical zero as B0's orbit, rather than F0. Prove normality,
   g(a)<=F(a)<=g(a+1), equality at nonzero limit inputs, and equality of their
   positive fixed-point classes if F ranges over limit ordinals.
   Frozen AugmentedEnumTargetsV1 f86789a15a0b0a80f15a36e9c1534f4189987991cdb5c0c48ec9d9c87e907318;
   proof candidate queued, not yet accepted.
2. Relate the actual full-prefix orbit of a least-next-range function h from
   zero to g by zero/successor/limit equations. Then the actual B0 h is the
   least positive F fixed point above its input, using NativeNfp and(1).
3. Instantiate F=veblen x for x>=1, using veblen_add_one=deriv(veblen x).
   Starting from the already checked Next least-epsilon function, iterate
   B0 at the actual function-space orbit. Its countable limit cases must
   use the actual pointwise supremum, not an assumed calibration.
4. The resulting diagonal of B0^alpha Next at zero should be
   veblen(1+alpha)0. Prove its positive fixed points match veblen alpha0,
   then identify B1 B0 Next with the checked next-critical comparison.
   Both this formula and the comparison remain obligations, not assumptions.
5. Only then transport the checked actual critical orbit class into the
   manuscript norm-controlled collapse. Canonical component hull comparison,
   norm equivalence, BH endpoint identity and the actual ID1 norm theorem
   still require proofs.

This is a scoped proof-construction plan for the existing five pending rows.
It does not resume private research, add axioms, or change original targets.
