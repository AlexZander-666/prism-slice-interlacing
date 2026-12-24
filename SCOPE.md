# Formal scope

The input consists of a natural number k at least 2, a vector of n positive integral capacities with sum greater than k, and a marked index of capacity at least 2. A unit split puts a new unit coordinate first and decrements just that index. Permuting coordinates preserves the integer lattice in every dilation.

* [Geometry](formal/Prism/Geometry.lean) defines the real slice and counts integer points of actual dilations, including the zeroth. Its affine dimension gives the exponent in each series.
* [The statement](formal/Prism/Statement.lean) connects the marked split to the list representation. [The geometric theorem](formal/Prism/GeometricSplit.lean) identifies the two polynomials by equality of formal power series. The root multisets split over the reals, have no repetitions and consist entirely of negative roots. The two inequalities order the roots from zero towards the left, with a zero sentinel for each list.
* [The contract](formal/Contract.lean) states both numerical thresholds and the full conclusion independently of the proof term. It type-checks the geometric theorem against this proposition. [Audit](formal/Audit.lean) requests types and axiom dependencies for 1,532 declarations.

The proof of the upper bound uses no numerical root oracle or external certificate. The paper obtains the order of growth by combining this bound with [ProgramComputer, Theorem 1](https://doi.org/10.5281/zenodo.24552196). That separate lower bound is cited literature. Neither the optimal linear constant nor interlacing for unrestricted dimensions is asserted.
