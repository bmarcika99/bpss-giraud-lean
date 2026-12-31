import QHD.StacksBridge.AnalyticSurfaceSections
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! # Closed subsets of affine charts on the proper surface -/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.Ample

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 420000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

section Points

variable {Y : Scheme.{0}} (r : Y ⟶ complexSpec)

theorem complex_center_injective :
    Function.Injective (fun x : Point r (𝟙 complexSpec) => center x) := by
  intro x y he
  change center x = center y at he
  obtain ⟨U,hU,hx,_⟩ :=
    exists_isAffineOpen_mem_and_subset (show center x ∈ (⊤ : Y.Opens) from trivial)
  have hy : center y ∈ U := he ▸ hx
  apply affine_point_ext hU hx hy
  intro s
  let z := value x.hom hx s
  let c := (Scheme.ΓSpecIso (.of ℂ)).inv z
  let t := r.appLE ⊤ U le_top c
  have ht (w : Point r (𝟙 complexSpec)) (hw : center w ∈ U) :
      value w.hom hw t = z := (value_base w hw c).trans (constants_identity z)
  have ho : center x ∉ Y.basicOpen (s - t) := by
    intro h
    apply (value_basic x.hom hx (s - t)).mp h
    rw [map_sub,ht x hx]
    exact sub_self _
  rw [he] at ho
  have e : value y.hom hy (s - t) = 0 :=
    not_ne_iff.mp (fun h => ho ((value_basic y.hom hy (s - t)).mpr h))
  rw [map_sub,ht y hy,sub_eq_zero] at e
  exact e.symm

include r in
theorem finite_closed_in_affine [IsProper r] {U : Y.Opens} (hU : IsAffineOpen U)
    {D : Set Y} (hc : IsClosed D) (hs : D ⊆ (U : Set Y)) : D.Finite := by
  let I : Y.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal ⟨D,hc⟩
  let i := I.subschemeι
  have er : Set.range i = D := by
    change Set.range I.subschemeι = D
    rw [I.range_subschemeι]
    exact Scheme.IdealSheafData.coe_support_vanishingIdeal ⟨D,hc⟩
  have e : i ⁻¹ᵁ U = ⊤ := by
    apply top_unique
    intro w _
    apply hs
    rw [← er]
    exact ⟨w,rfl⟩
  have h := hU.preimage i
  rw [e] at h
  letI : IsAffine (⊤ : I.subscheme.Opens) := h
  letI : IsAffine I.subscheme := IsAffine.of_isIso I.subscheme.topIso.inv
  let g := i ≫ r
  letI : IsFinite g := IsFinite.iff_isProper_and_isAffineHom.mpr
    ⟨inferInstance,inferInstance⟩
  have hf : (Set.univ : Set I.subscheme).Finite :=
    (g.finite_preimage_singleton origin).subset (fun w _ => eq_origin (g w))
  rw [← er]
  simpa only [Set.image_univ] using hf.image i

theorem finite_centers_in_affine [IsProper r] {U : Y.Opens} (hU : IsAffineOpen U)
    {D : Set Y} (hc : IsClosed D) (hs : D ⊆ (U : Set Y)) :
    {x : Point r (𝟙 complexSpec) | center x ∈ D}.Finite :=
  (finite_closed_in_affine r hU hc hs).preimage (complex_center_injective r).injOn

end Points

section Surface

variable {K : Type} [Field K] [Algebra K ℂ] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
    [Smooth p] (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    [ConnectedSpace (complexManifoldSpace p)]

include eqd hd in
theorem complex_surface_dimension :
    topologicalKrullDim (complexScheme p) = ((2 : ℕ) : WithBot ℕ∞) := by
  letI := integral_of_connected_analytic_surface p eqd hd
  letI : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  letI := smoothOfRelativeDimension_of_equidimensional K p eqd 2 hd
  letI := complex_projection_relative_dimension p
  let r := complexProjection p
  have loc (y : complexScheme p) :
      localKrullDim (complexScheme p) y = ((2 : ℕ) : WithBot ℕ∞) := by
    rw [← topologicalKrullDimAt_eq_localKrullDim]
    have e : r ⁻¹' {r y} = Set.univ := by
      ext z
      exact ⟨fun _ => trivial,fun _ => Subsingleton.elim _ _⟩
    let a : r.fiber (r y) ≃ₜ complexScheme p :=
      (r.fiberHomeo (r y)).trans ((Homeomorph.setCongr e).trans (Homeomorph.Set.univ _))
    have ha : a (r.asFiber y) = y := by
      simp [a,Scheme.Hom.asFiber] <;> rfl
    have d := topologicalKrullDimAt_eq_of_homeomorph a (r.asFiber y)
    rw [ha] at d
    exact d.symm.trans (fiberDimensionAt_eq_of_smoothOfRelativeDimension r 2 y)
  rw [topologicalKrullDim_eq_iSup_localKrullDim, iSup_congr loc, iSup_const]

include eqd hd in
theorem complex_surface_sections (hp : IsProjectiveMorphism p) :
    ∃ (L : (complexScheme p).Modules) (hL : IsInvertibleModule (complexScheme p) L),
      letI := hL
      Stacks.Ample.IsAmple (complexScheme p) L ∧
      ∃ n : ℕ, 1 ≤ n ∧ Stacks.Ample.IsAmple (complexScheme p)
          (tensorPowModule (complexScheme p) L (n : ℤ)) ∧
        ∃ a b c : Γ(tensorPowModule (complexScheme p) L (n : ℤ), ⊤),
          AffineTriple (Stacks.AmpleTheory.powNonvanishingOpen (complexScheme p) L n a)
            (Stacks.AmpleTheory.powNonvanishingOpen (complexScheme p) L n b)
            (Stacks.AmpleTheory.powNonvanishingOpen (complexScheme p) L n c) := by
  let r := complexProjection p
  letI : IsProper r := isProper_of_isProjectiveMorphism _ (complex_projection_projective p hp)
  letI := integral_of_connected_analytic_surface p eqd hd
  letI : IsLocallyNoetherian complexSpec := AlgebraicGeometry.isLocallyNoetherian_Spec.mpr inferInstance
  letI : IsLocallyNoetherian (complexScheme p) := LocallyOfFiniteType.isLocallyNoetherian r
  letI : CompactSpace (complexScheme p) := QuasiCompact.compactSpace_of_compactSpace r
  letI : IsNoetherian (complexScheme p) := {}
  obtain ⟨L,hL,hA,_⟩ := projective_column_lower_embeddings p eqd hd hp
  letI : IsInvertibleModule (complexScheme p) L := hL
  exact ⟨L,hL,hA,three_affine_sections L (complex_surface_dimension p eqd hd) hA⟩

end Surface

end QHD.StacksBridge.Analytification
