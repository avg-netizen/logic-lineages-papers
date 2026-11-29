# Numeric rank target namespace correction

The native driver stopped in V1 because the source `Head` datatype
is declared directly in `LogicLineages.PersistentMarking`. V2 changes
the incorrect qualifier to `Head` and keeps the binder, premises
and conclusion otherwise identical. The rejected V1 source remains
available for comparison.

[Target and proof digests](RANK-NUMERIC-V2-SHA256SUMS)
