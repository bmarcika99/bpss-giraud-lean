import QHD.StacksBridge.EmbeddingGenerators
import QHD.StacksBridge.NormalSymbolsFromCoordinates
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import QHD.StacksBridge.ProjectiveFixedTwist

/-! # Projective surfaces in the BPSS Giraud comparison -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open Stacks.Ample Stacks.ProjectiveFromSections
open Stacks.AmpleProjectiveImmersion Stacks.TwistPullbackPinned
open QHD.Deformation.RationalHomology

universe u

namespace QHD.StacksBridge.Noether

open SurfaceRR OpenCech OpenCech.CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 420000

variable {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
  (p : X ⟶ Spec (.of K)) [Smooth p]

/-- For a specified closed embedding, keep the pulled-back hyperplane
bundle and the original indexing of its coordinates in the conclusion. -/
theorem embedding_frames {n : ℕ}
    (j : X ⟶ projectiveSpaceOver n (Spec (.of K))) [IsClosedImmersion j]
    (hj : j ≫ (projectiveSpaceOver n (Spec (.of K)) ↘ Spec (.of K)) = p)
    (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞)) :
    letI := fieldAlgebra (RingHom.id K) p
    let L := (Scheme.Modules.pullback (integralProjection j)).obj (twistingSheafAtUniverse n)
    ∃ a : Fin (n + 1) → X.functionField,
      RationalLabels (pullbackCoordSection (integralProjection j)) a ∧
      CoordinateFrames p L (Submodule.span K (Set.range a)) ∧
      NormalSymbols p L (Submodule.span K (Set.range a)) := by
  letI : IsProper p := isProper_of_isProjectiveMorphism p ⟨n, j, inferInstance, hj⟩
  letI := fieldAlgebra (RingHom.id K) p
  have hp := fieldAlgebra_coefficients (RingHom.id K) p
  have hs := embedding_generators p j hj
  obtain ⟨a, ha⟩ := rational_labels (s := pullbackCoordSection (integralProjection j)) hs.1
  exact ⟨a, ha, coordinate_frames_of_generators hp hs ha,
    normal_symbols_of_generators hp hs ha (cotangent_rank p eqd hd)⟩

/-- Both comparisons use the same ample line bundle and the same
subspace of the function field with its K-algebra structure induced by p. -/
theorem projective_frames (proj : IsProjectiveMorphism p)
    (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞)) :
    letI := fieldAlgebra (RingHom.id K) p
    ∃ (L : X.Modules) (hL : IsInvertibleModule X L) (U : Submodule K X.functionField),
      letI := hL
      Stacks.Ample.IsAmple X L ∧ CoordinateFrames p L U ∧ NormalSymbols p L U := by
  letI := fieldAlgebra (RingHom.id K) p
  obtain ⟨n, j, hj, h⟩ := proj
  letI : IsClosedImmersion j := hj
  obtain ⟨a, _, hc, hn⟩ := embedding_frames p j h eqd hd
  exact ⟨(Scheme.Modules.pullback (integralProjection j)).obj (twistingSheafAtUniverse n),
    isInvertibleModule_pullback_twistingSheafAtUniverse (integralProjection j),
    Submodule.span K (Set.range a), embedding_ample j, hc, hn⟩

/-- The diagonal slope is invariant under isomorphism of line bundles. -/
theorem slope_iso [IsProper p] {A B C : X.Modules}
    (hA : Line A) (hB : Line B) (hC : Line C) (e : A ≅ B) :
    linearEuler p A + intersection p A C = linearEuler p B + intersection p B C := by
  have ca := line_coherent p hA
  have cb := line_coherent p hB
  have cc := line_coherent p hC
  have hχ := chi_iso p ca cb e
  have hAA := intersection_iso_left p ca cb ca e
  have hAB := intersection_comm p hB hA
  have hBB := intersection_iso_left p ca cb cb e
  have hC' := intersection_iso_left p ca cb cc e
  unfold linearEuler
  omega

/-- The slope scales by d on L^d, from the already proved Euler polynomial. -/
theorem slope_power [IsProper p] (L : X.Modules) [IsInvertibleModule X L]
    (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞)) (d : ℕ) :
    linearEuler p (tensorPowModule X L (d : ℤ)) +
      intersection p (tensorPowModule X L (d : ℤ)) (canonicalTwo p) =
      (d : ℤ) * (linearEuler p L + intersection p L (canonicalTwo p)) := by
  letI := cotangent_rank p eqd hd
  have hK : Line (canonicalTwo p) := det_line p.relativeDifferentials
  have hL : Line L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry X.presheaf X.ringCatIsSheaf L).mpr
      (inferInstance : IsInvertibleModule X L)
  let T := tensorPowModule X L (d : ℤ)
  have hT : Line T := power_line L d
  have hpol := line_polynomial p L eqd hd d
  rw [surface_chi p hd.le (structureModule X)] at hpol
  change 2 * chi p T = 2 * chi p (unit X) +
    (d : ℤ)^2 * intersection p L L + (d : ℤ) * linearEuler p L at hpol
  have hTT : intersection p T T = (d : ℤ) * intersection p L T :=
    power_intersection p L hd.le T hT d
  have hLT : intersection p L T = intersection p T L := intersection_comm p hL hT
  have hTL : intersection p T L = (d : ℤ) * intersection p L L :=
    power_intersection p L hd.le L hL d
  have hTK : intersection p T (canonicalTwo p) = (d : ℤ) * intersection p L (canonicalTwo p) :=
    power_intersection p L hd.le _ hK d
  change linearEuler p T + intersection p T (canonicalTwo p) = _
  calc
    _ = 2 * chi p T - 2 * chi p (unit X) - intersection p T T +
        intersection p T (canonicalTwo p) := by unfold linearEuler; ring
    _ = _ := by rw [hpol, hTT, hLT, hTL, hTK]; ring

variable [CharZero K]

/-- Both Noether's formula and the canonical defect, with no Serre-duality
import. Take a second polarization L^d ⊗ ω and use its actual diagonal
charts, then compare the two slopes. -/
theorem projective_noether_data (proj : IsProjectiveMorphism p)
    (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞)) :
    canonicalEulerDefect p = 0 ∧
      canonicalSquare p + hodgeEuler p = 12 * surfaceEuler p (structureModule X) := by
  letI : IsProper p := isProper_of_isProjectiveMorphism p proj
  letI := fieldAlgebra (RingHom.id K) p
  obtain ⟨L, hL, U, ample, hc, hn⟩ := projective_frames p proj eqd hd
  letI := hL
  have h1 := noether_of_charts p L eqd hd ample hc hn
  letI := cotangent_rank p eqd hd
  have hK : Line (canonicalTwo p) := det_line p.relativeDifferentials
  letI : IsInvertibleModule X (canonicalTwo p) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry X.presheaf X.ringCatIsSheaf
      (canonicalTwo p)).mp hK
  obtain ⟨d, _, n, j, hjclosed, hj, ⟨e⟩⟩ :=
    FixedPolarization.fixed_twist_embedding p L (canonicalTwo p) ample
  letI : IsClosedImmersion j := hjclosed
  obtain ⟨a, _, hc', hn'⟩ := embedding_frames p j hj eqd hd
  let M := (Scheme.Modules.pullback (integralProjection j)).obj (twistingSheafAtUniverse n)
  letI : IsInvertibleModule X M :=
    isInvertibleModule_pullback_twistingSheafAtUniverse (integralProjection j)
  have hM : Line M :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry X.presheaf X.ringCatIsSheaf M).mpr
      (inferInstance : IsInvertibleModule X M)
  have h2 := noether_of_charts p M eqd hd (embedding_ample j) hc' hn'
  let T := tensorPowModule X L (d : ℤ)
  have hT : Line T := power_line L d
  have hTzero : linearEuler p T + intersection p T (canonicalTwo p) = 0 := by
    change linearEuler p (tensorPowModule X L (d : ℤ)) +
      intersection p (tensorPowModule X L (d : ℤ)) (canonicalTwo p) = 0
    rw [slope_power p L eqd hd d, h1.1, mul_zero]
  have hTKzero : linearEuler p (tensor T (canonicalTwo p)) +
      intersection p (tensor T (canonicalTwo p)) (canonicalTwo p) = 0 :=
    (slope_iso p (tensor_line hT hK) hM hK e).trans h2.1
  have hcanonical := canonical_defect_of_slopes p eqd hd T hT hTzero hTKzero
  have hNoether := h1.2
  rw [hcanonical, mul_zero, add_zero] at hNoether
  exact ⟨hcanonical, hNoether⟩

/-- Noether's formula for a smooth integral projective surface.
The Euler number here is the alternating Hodge Euler characteristic. -/
theorem noether_of_projective (proj : IsProjectiveMorphism p)
    (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞)) :
    canonicalSquare p + hodgeEuler p = 12 * surfaceEuler p (structureModule X) :=
  (projective_noether_data p proj eqd hd).2

/-- The projective comparison now only uses the Hodge to topological
comparison to put the tangent Euler characteristic in the BPSS form. -/
theorem tangent_bpss_of_projective (proj : IsProjectiveMorphism p)
    (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (V : TopCat.{0}) (comparison : hodgeEuler p = euler4 V) :
    surfaceEuler p (tangentSheaf p) =
      14 * surfaceEuler p (structureModule X) - 2 * euler4 V := by
  letI : IsProper p := isProper_of_isProjectiveMorphism p proj
  have h := projective_noether_data p proj eqd hd
  exact tangent_bpss_of_noether p eqd hd V h.1 h.2 comparison

end QHD.StacksBridge.Noether
