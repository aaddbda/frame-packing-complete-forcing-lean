# Lean 4.36.0 verification map

The sources import Lean Std and local modules only. Run `bash verify.sh --quick` from the archive root. It copies the sources into a fresh temporary directory, builds the modules in the import order of `lean/Audit.lean`, checks every theorem name against the audit, and compares the output to `logs/axioms.txt`. All theorem declarations in the local sources use the keyword theorem. The audit includes the three declarations with simp attributes. The reported 201 declarations include supporting lemmas. They are not 201 research claims.

## Entry points for review

| Claim | File | Lean theorem names |
|---|---|---|
| Dual subdivisions, primal orders, long and square face lengths | Sphere | Surface.thetaBuilt, doubleBuilt, thetaOrder, doubleOrder, thetaLong, doubleLong, thetaSq, doubleSq |
| Generic finite incidence argument | Incidence, Components | Incidence.ordered, Alternating.degreeTwo, switched, component, frameCriterion |
| Actual vertex equations and matching data | Ladder, Model | Ladder.vertexEquations, thetaVertices, doubleVertices, decode, transfer |
| Complete forcing | Three, Two | Ladder.theta_cf, double_cf |
| Ordered difference lower bound | Loss | Ladder.twoInside |
| Fractional bounds and exact packings | Bags, Squares, Packing | Ladder.weak3, weak2, packThree, packHalf, packTwo, theta_main, double_main |
| Facial cover | Facial | Ladder.theta_face, double_face |
| T forcing and anti-forcing maxima | Individual, Force, Anti | Ladder.fLow, antiLow, theta_F, theta_Af |
| D forcing and anti-forcing maxima | Even, Double | Ladder.evenAt, double_specific with both Boolean values |
| Simultaneous attainment | Model | Ladder.thetaJoint, doubleJoint |
| Alternating faces | Faces, Fries | Ladder.theta_Cl, theta_Fr, double_faces |

All family bounds use only the parameter restrictions in the paper. In particular none takes a packing witness, an oracle answer, a finite test, a conjecture or the output of the C++ programs as a hypothesis. The earlier short abstract inequalities remain auxiliary lemmas.

## What the encoding means

1. The last column index is n. T has n=2p and D has n=2p−1. At each gap X is the lower rail at even gaps and the upper at odd gaps. Y is the other rail. The port order is left top, left bottom, right top, right bottom for T. The two right entries exchange places for D. The two incidence equations at each column force every used coordinate to be zero or one. Coordinates outside the displayed ranges are ignored by Same, Keep, costs and capacities.
2. PM3 identifies the two appearances of each C connector and enforces one edge at each pole. PM2 identifies all four connector labels by transposition. In a mask, the cost and tests read each physical connector only once, using the outgoing copy on T and the first strip on D. Copies in a packed difference have identical multiplicities, so repeating a capacity check imposes no extra constraint.
3. Complete means containment of marked records forces identity. Fix and FixD compare a single matching with every competitor. False tests the matching's own marks and true tests a competitor's marks against it. A positive integer mask is interpreted by support. Replacing positive entries by one and discarding irrelevant edges can only reduce cost. Conversely every ordinary subset gives a unit mask of its cardinality. This elementary translation to set cardinalities is a reading convention.
4. An ordered row is a nonempty ordered difference of two perfect matchings. A Bag concatenates finitely many actual rows, adding all loads. Capacity one encodes disjointness. Capacity d and integer demand d represent rational weights with common positive denominator d. Theorems supply the witnesses as well as universal inequalities after clearing denominators. The real-weight version follows directly by finite double counting against the explicit attaining cover or packing, as in the paper.
5. The generic finite incidence proof defines a frame by a switch with connected symmetric difference. It proves degree two on changed vertices and finds a connected sub-switch by strictly decreasing the number of candidate edges. Thus a difference can be restricted to a frame without increasing load. This makes both packing and hitting optima identical. The proof is separate from the concrete indexed implementation. It does not instantiate a graph library or a real linear program.
6. Face3 and Face2 list the two phases of each facial boundary. Mark3 and Mark2 use a square selection function and two long-face bits per strip. The restrictions count vertex-disjoint faces for true and arbitrary alternating faces for false. Touch and TouchD impose the closure conditions at the extra rung and poles. For instance the bottom even phase in T uses the current Q and the next right rung. The odd phase uses the next Q and the current C.
7. Surface.Built is an inductive certificate. It starts with exactly the four or eight seed triangles and replaces a pair of adjacent triangles by four using a fresh vertex. Every step and freshness condition is checked. The face lengths are triangle-incidence counts. The inference that these moves preserve a simple triangulated sphere, the standard theorem on its three-connected dual, and the identification of dual triangles with primal columns and poles are mathematical arguments outside the kernel. The code checks vertex equations and face selections using explicit indices without deriving them automatically from this triangle list.

## Independent checks and proof boundaries

For 16 parameter choices, `src/geometry.py` constructs the labelled triangles independently of the primal cycle builder, reconstructs primal adjacency by two common labels, and compares every face phase and every pairwise face conflict with the cyclic vertex lists. `src/families.py` independently checks both matching-specific witnesses on all matchings of eleven smaller members. These tests help detect indexing errors. They do not establish the unbounded results. Neither the enumeration nor the correspondence of every indexed predicate to a general-purpose planar graph library is claimed as a kernel theorem.

The second anti-forcing witness in T switches to the third path and uses two new horizontal pairs. Restoring the old end rungs twice would erroneously reuse two nonmatching edges. See Ladder.antiLow in Individual.lean. In D with all connectors used, Ladder.pinFix forces the lower left and upper right connectors by different deletions. This is the case where simply taking the complement of the standard marks would cost one edge too many.
