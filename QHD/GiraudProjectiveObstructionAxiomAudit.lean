import QHD.StacksBridge.GiraudProjectiveObstruction
import Lean.Util.CollectAxioms

/-! # Axiom audit for the projective BPSS comparison and obstruction -/

#print axioms AlgebraicGeometry.qhd_isIso_fiberToSpecResidueField_genericPoint_of_isBirational
#print axioms Stacks.SteinFactorization.qhd_isIso_c_of_isNormal
#print axioms QHD.StacksBridge.resolution_structureSheaf_pushforward_isIso
#print axioms QHD.StacksBridge.resolution_unit_pushforward_isIso
#print axioms QHD.StacksBridge.resolution_structureSheaf_pushforward_iso
#print axioms QHD.StacksBridge.resolution_higherDirectImage_stalk
#print axioms QHD.StacksBridge.Analytification.finite_coordinate_slices
#print axioms QHD.StacksBridge.Analytification.surface_chart_meets_open
#print axioms QHD.StacksBridge.Analytification.integral_of_geometrically_connected_smooth
#print axioms QHD.StacksBridge.Analytification.clopen_constant_on_basic_open
#print axioms QHD.StacksBridge.Analytification.connected_points_of_charts
#print axioms QHD.StacksBridge.Analytification.complexManifold_connected
#print axioms QHD.StacksBridge.HodgeComparison.forms_of_smooth_projective
#print axioms QHD.StacksBridge.HodgeComparison.projective_surface_euler
#print axioms QHD.StacksBridge.HodgeComparison.compact_comparisons_of_projective
#print axioms QHD.StacksBridge.SurfaceFamily.StalkParameter.giraud_wahl_of_projective_surfaces
#print axioms QHD.StacksBridge.no_qhd_giraud_of_projective_surfaces

open Lean in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    ``AlgebraicGeometry.qhd_isIso_fiberToSpecResidueField_genericPoint_of_isBirational,
    ``Stacks.SteinFactorization.qhd_isIso_c_of_isNormal,
    ``QHD.StacksBridge.resolution_structureSheaf_pushforward_isIso,
    ``QHD.StacksBridge.resolution_unit_pushforward_isIso,
    ``QHD.StacksBridge.resolution_structureSheaf_pushforward_iso,
    ``QHD.StacksBridge.resolution_higherDirectImage_stalk,
    ``QHD.StacksBridge.Analytification.finite_coordinate_slices,
    ``QHD.StacksBridge.Analytification.surface_chart_meets_open,
    ``QHD.StacksBridge.Analytification.integral_of_geometrically_connected_smooth,
    ``QHD.StacksBridge.Analytification.clopen_constant_on_basic_open,
    ``QHD.StacksBridge.Analytification.connected_points_of_charts,
    ``QHD.StacksBridge.Analytification.complexManifold_connected,
    ``QHD.StacksBridge.HodgeComparison.forms_of_smooth_projective,
    ``QHD.StacksBridge.HodgeComparison.projective_surface_euler,
    ``QHD.StacksBridge.HodgeComparison.compact_comparisons_of_projective,
    ``QHD.StacksBridge.SurfaceFamily.StalkParameter.giraud_wahl_of_projective_surfaces,
    ``QHD.StacksBridge.no_qhd_giraud_of_projective_surfaces
  ]
  let mut failures := 0
  for decl in targets do
    for dep in (← Lean.collectAxioms decl) do
      unless allowed.contains dep do
        failures := failures + 1
        logError m!"{decl} depends on the disallowed axiom {dep}"
  if failures == 0 then
    logInfo m!"Passed the axiom check for all {targets.size} declarations."
