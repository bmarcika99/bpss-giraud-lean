import QHD.StacksBridge.ABCLogarithmicBound
import Lean.Util.CollectAxioms

/-! # Transitive axiom audit: algebraic BPSS estimate only -/

#print axioms QHD.StacksBridge.LogTangent.closedIdeal_qc
#print axioms QHD.StacksBridge.LogTangent.affineUnit_surjective
#print axioms QHD.StacksBridge.LogTangent.conormalDifferential_affine_test
#print axioms QHD.StacksBridge.LogTangent.normalDerivativeMap_affine_iff
#print axioms QHD.StacksBridge.LogTangent.normalDerivativeMap_subscheme_iff
#print axioms QHD.StacksBridge.OpenCech.Cover.app_zero_iff_on_affines
#print axioms QHD.StacksBridge.OpenCech.ComponentEquation.normal_zero_iff
#print axioms QHD.StacksBridge.OpenCech.NormalChart.normal_kernel_below
#print axioms QHD.StacksBridge.OpenCech.TangentCharts.equationPresentation
#print axioms QHD.StacksBridge.OpenCech.TangentCharts.equation_kernel_affine
#print axioms QHD.StacksBridge.OpenCech.TangentCharts.logarithmicTangentSubmodule_eq
#print axioms QHD.StacksBridge.OpenCech.TangentCharts.exists_logarithmicTangentIso
#print axioms QHD.StacksBridge.CanonicalGeometry.intrinsic_logarithmic_formula
#print axioms QHD.StacksBridge.LineFrameGeometry.logarithmic_cohomology
#print axioms QHD.StacksBridge.abc_logarithmic_cohomology
#print axioms QHD.StacksBridge.abc_logarithmic_bound

open Lean in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    ``QHD.StacksBridge.LogTangent.closedIdeal_qc,
    ``QHD.StacksBridge.LogTangent.affineUnit_surjective,
    ``QHD.StacksBridge.LogTangent.conormalDifferential_affine_test,
    ``QHD.StacksBridge.LogTangent.normalDerivativeMap_affine_iff,
    ``QHD.StacksBridge.LogTangent.normalDerivativeMap_subscheme_iff,
    ``QHD.StacksBridge.OpenCech.Cover.app_zero_iff_on_affines,
    ``QHD.StacksBridge.OpenCech.ComponentEquation.normal_zero_iff,
    ``QHD.StacksBridge.OpenCech.NormalChart.normal_kernel_below,
    ``QHD.StacksBridge.OpenCech.TangentCharts.equationPresentation,
    ``QHD.StacksBridge.OpenCech.TangentCharts.equation_kernel_affine,
    ``QHD.StacksBridge.OpenCech.TangentCharts.logarithmicTangentSubmodule_eq,
    ``QHD.StacksBridge.OpenCech.TangentCharts.exists_logarithmicTangentIso,
    ``QHD.StacksBridge.CanonicalGeometry.intrinsic_logarithmic_formula,
    ``QHD.StacksBridge.LineFrameGeometry.logarithmic_cohomology,
    ``QHD.StacksBridge.abc_logarithmic_cohomology,
    ``QHD.StacksBridge.abc_logarithmic_bound
  ]
  let mut failures := 0
  for decl in targets do
    for dep in (← Lean.collectAxioms decl) do
      unless allowed.contains dep do
        failures := failures + 1
        logError m!"{decl} depends on the disallowed axiom {dep}"
  if failures == 0 then
    logInfo m!"Passed the axiom check for all {targets.size} declarations."
