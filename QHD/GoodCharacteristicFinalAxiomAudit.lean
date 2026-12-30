import QHD.StacksBridge.ABCGoodCharacteristic
import Lean.Util.CollectAxioms

/-! # Audit the intrinsic good-characteristic theorem and its constructors

Run this file after building `QHD.StacksBridge.ABCGoodCharacteristic`.
Only the standard logical axioms are permitted. Every dependency of each
target is checked transitively by `Lean.collectAxioms`.
-/

#check @QHD.StacksBridge.abc_logarithmic_bound_goodCharacteristic

#print axioms QHD.GoodCharacteristic.enoughScalars_of_factorial
#print axioms QHD.Numerical.Intersection.badCharacteristicInteger_ne_zero
#print axioms QHD.Numerical.Intersection.certificate_of_goodCharacteristic
#print axioms QHD.Log.PolynomialField.chain_endpoints
#print axioms QHD.StacksBridge.IntrinsicIntersection.crossing_card_le
#print axioms QHD.StacksBridge.LineFrameGeometry.parameters
#print axioms QHD.StacksBridge.abc_logarithmic_bound_goodCharacteristic
#print axioms QHD.StacksBridge.abc_logarithmic_bound_of_charZero_via_goodCharacteristic

open Lean in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    ``QHD.GoodCharacteristic.enoughScalars_of_factorial,
    ``QHD.Numerical.Intersection.GraphCertificate.badInteger_ne_zero,
    ``QHD.Numerical.Intersection.badCharacteristicInteger_ne_zero,
    ``QHD.Numerical.Intersection.goodCharacteristic_of_charZero,
    ``QHD.Numerical.Intersection.certificate_of_goodCharacteristic,
    ``QHD.Log.PolynomialField.chain_endpoints,
    ``QHD.StacksBridge.CoreEndpointEvaluation.coordinates,
    ``QHD.StacksBridge.OpenCech.RationalPair.coreEndpointEvaluation,
    ``QHD.StacksBridge.IntrinsicIntersection.intersection_subsingleton,
    ``QHD.StacksBridge.IntrinsicIntersection.crossing_card_le,
    ``QHD.StacksBridge.OpenCech.CartierTrace.pencil_pair_of_enoughScalars,
    ``QHD.StacksBridge.OpenCech.CartierTrace.exists_trace_cover_of_enoughScalars,
    ``QHD.StacksBridge.OpenCech.Pluri.avoid_of_enoughScalars,
    ``QHD.StacksBridge.OpenCech.Pluri.exists_generator_of_enoughScalars,
    ``QHD.StacksBridge.OpenCech.Pluri.global_generator_of_enoughScalars,
    ``QHD.StacksBridge.OpenCech.Pluri.exists_divisor_of_enoughScalars,
    ``QHD.StacksBridge.exists_resolution_charts_cartier_of_enoughScalars,
    ``QHD.StacksBridge.exists_resolution_charts_of_full_exceptional_divisor_of_enoughScalars,
    ``QHD.StacksBridge.exists_power_atlas_of_full_exceptional_divisor_of_enoughScalars,
    ``QHD.StacksBridge.LineFrameGeometry.parameters,
    ``QHD.StacksBridge.LineFrameGeometry.parameters_power,
    ``QHD.StacksBridge.LineFrameGeometry.goodCharacteristic_intrinsic_bound,
    ``QHD.StacksBridge.exists_line_frame_geometry_of_full_exceptional_divisor_goodCharacteristic,
    ``QHD.StacksBridge.abc_logarithmic_bound_goodCharacteristic,
    ``QHD.StacksBridge.abc_logarithmic_bound_of_charZero_via_goodCharacteristic
  ]
  let mut failures := 0
  for decl in targets do
    for dep in (← Lean.collectAxioms decl) do
      unless allowed.contains dep do
        failures := failures + 1
        logError m!"{decl} depends on the disallowed axiom {dep}"
  if failures == 0 then
    logInfo m!"Passed the axiom check for all {targets.size} declarations."
