# From the statements to the code

Use [Verify/Endpoints.lean](lean/Verify/Endpoints.lean) as the index and [its checked output](lean/expected/endpoints.txt) for the full types. All modules reachable from [roots.txt](lean/roots.txt) are part of the audit.

| Paper | Lean entry | Point to check |
|---|---|---|
| Theorem 1 | [X09.optimal_vertex](lean/X09Polytope.lean), [X09.exact_optimization](lean/X09Polytope.lean) | The user of the theorem supplies a vertex optimal for that linear cost. Every attainable integer target may have its own witness. The same-target version needs integer feasibility. |
| Theorem 6 | [X09.valuated_vertex and X09.valuated_sensitivity](lean/X09Valuation.lean) | Extremality applies to the optimal **marginals**. In sensitivity the first discrete optimum is specified. |
| Corollary 7 | [FC7.edge_hamming, FC7.integer_hull_hamming](lean/FC7Hamming.lean) | The segment is a face of the optimal integral hull. A perturbation selects the two endpoints. No assumption that only two optima existed before the perturbation. |
| Corollary 8 | [X09.grid_proximity and X09.grid_sensitivity](lean/FC8Corollary.lean) | On a finite M-convex integer domain the lower convex extension is the least mean cost. The proof includes attainment. |
| Corollary 9 | [X09.grid_saturated](lean/FC9Saturation.lean), [X09.grid_consecutive](lean/FC9Gap.lean), [X09.grid_primitive](lean/FC9Edge.lean) | A lattice point of the optimal hull is optimal. Consecutive lattice points on a face segment and primitive directions have the stated bound. A whole edge can be arbitrarily long. |

The formal model uses finite types for elements and rows and all functions into the reals for costs, with values outside the relevant finite family ignored. In paper notation the row bound and number of rows are positive. The constants are defined by `X09.T`, `X09.L`, `X09.P` and `X09.D`. The Steinitz and transport arguments have a larger collection of internal statements. The checker tests the resulting theorem types, not a line-by-line transcription of the printed proof. For example, the last corollary uses a short coordinatewise monotone step in a face, whereas the paper lifts the face to a binary polytope. An edge is used as a segment that is a face. A general theorem classifying all one-dimensional convex sets is unnecessary.

The inequality application, oracle algorithm, complexity estimates, bibliography and novelty analysis are outside the audited mathematical statements. No automatic check of the interpretation of the English source is asserted.
