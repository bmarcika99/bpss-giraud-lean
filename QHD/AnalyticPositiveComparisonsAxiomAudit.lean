import QHD.StacksBridge.AnalyticPositiveComparisons
import Lean.Util.CollectAxioms

/-! # Overlap solutions, second finite dimensionality theorem and the six comparisons -/

#print axioms QHD.StacksBridge.Analytification.LineCover.Windows.TopInput
#print axioms QHD.StacksBridge.Analytification.LineCover.Windows.OverlapPrimitive
#print axioms QHD.StacksBridge.Analytification.LineCover.Windows.solve_near_pair
#print axioms QHD.StacksBridge.Analytification.LineCover.Windows.solve_near_all
#print axioms QHD.StacksBridge.Analytification.LineCover.Windows.finite_two
#print axioms QHD.StacksBridge.Analytification.finite_function_two
#print axioms QHD.StacksBridge.Analytification.finite_pull_line
#print axioms QHD.StacksBridge.Analytification.positive_comparisons
#print axioms QHD.StacksBridge.Analytification.functionComparisonMap_bijective_1
#print axioms QHD.StacksBridge.Analytification.functionComparisonMap_bijective_2
#print axioms QHD.StacksBridge.Analytification.covectorComparisonMap_bijective_1
#print axioms QHD.StacksBridge.Analytification.covectorComparisonMap_bijective_2
#print axioms QHD.StacksBridge.Analytification.volumeComparisonMap_bijective_1
#print axioms QHD.StacksBridge.Analytification.volumeComparisonMap_bijective_2
#print axioms QHD.StacksBridge.Analytification.projective_formsComparison

open Lean in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    ``QHD.StacksBridge.Analytification.LineCover.Windows.TopInput,
    ``QHD.StacksBridge.Analytification.LineCover.Windows.OverlapPrimitive,
    ``QHD.StacksBridge.Analytification.LineCover.Windows.solve_near_pair,
    ``QHD.StacksBridge.Analytification.LineCover.Windows.solve_near_all,
    ``QHD.StacksBridge.Analytification.LineCover.Windows.finite_two,
    ``QHD.StacksBridge.Analytification.finite_function_two,
    ``QHD.StacksBridge.Analytification.finite_pull_line,
    ``QHD.StacksBridge.Analytification.positive_comparisons,
    ``QHD.StacksBridge.Analytification.functionComparisonMap_bijective_1,
    ``QHD.StacksBridge.Analytification.functionComparisonMap_bijective_2,
    ``QHD.StacksBridge.Analytification.covectorComparisonMap_bijective_1,
    ``QHD.StacksBridge.Analytification.covectorComparisonMap_bijective_2,
    ``QHD.StacksBridge.Analytification.volumeComparisonMap_bijective_1,
    ``QHD.StacksBridge.Analytification.volumeComparisonMap_bijective_2,
    ``QHD.StacksBridge.Analytification.projective_formsComparison
  ]
  let mut failures := 0
  for decl in targets do
    for dep in (← Lean.collectAxioms decl) do
      unless allowed.contains dep do
        failures := failures + 1
        logError m!"{decl} depends on the disallowed axiom {dep}"
  if failures == 0 then
    logInfo m!"Passed the axiom check for all {targets.size} declarations."
