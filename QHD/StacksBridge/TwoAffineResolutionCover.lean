import QHD.StacksBridge.ProperFiniteness
import StacksFrontier.Topology.Dimension.DimensionLEOne

/-!
# Two affine opens for a proper local surface resolution

A finite set of points of a projective scheme over an affine base lies in a
single affine open. We separate that geometric input from the argument below.
For a proper map to a local scheme, the closed fibre detects every nonempty
closed subset. If the fibre has dimension at most one, first cover its
finitely many generic points, then its finite closed complement.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace QHD.StacksBridge

set_option backward.isDefEq.respectTransparency false in
/-- An open containing the closed fibre of a proper morphism over a local
base is the whole scheme. -/
theorem eq_top_of_contains_closed_fibre {A : Type u} [CommRing A] [IsLocalRing A]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsProper f] (W : X.Opens)
    (hW : ∀ z : f.fiber (IsLocalRing.closedPoint A),
      f.fiberι (IsLocalRing.closedPoint A) z ∈ W) : W = ⊤ := by
  rw [eq_top_iff]
  intro x _
  by_contra hx
  have hC : IsClosed (f '' ((W : Set X)ᶜ)) := f.isClosedMap _ W.isOpen.isClosed_compl
  have hfx : f x ∈ f '' ((W : Set X)ᶜ) := ⟨x, hx, rfl⟩
  have hy : IsLocalRing.closedPoint A ∈ f '' ((W : Set X)ᶜ) :=
    (closure_minimal (Set.singleton_subset_iff.mpr hfx) hC)
      (specializes_iff_mem_closure.mp (IsLocalRing.specializes_closedPoint (f x)))
  obtain ⟨z, hz, hzy⟩ := hy
  have hzy' : z ∈ f ⁻¹' {IsLocalRing.closedPoint A} := Set.mem_singleton_iff.mpr hzy
  have hzrange : z ∈ Set.range (f.fiberι (IsLocalRing.closedPoint A)) :=
    (f.range_fiberι (IsLocalRing.closedPoint A)).symm ▸ hzy'
  obtain ⟨w, hw⟩ := hzrange
  have hz' : z ∈ W := hw ▸ hW w
  exact hz hz'

set_option backward.isDefEq.respectTransparency false in
/-- A proper scheme over a Noetherian local ring, with closed fibre of
dimension at most one, admits a two-affine cover whenever finite subsets of
that fibre admit common affine neighbourhoods upstairs. In particular this
applies to a projective resolution, as proved in ProjectiveResolutionCover. -/
theorem exists_two_affine_resolution_cover {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsProper f]
    (hdim : topologicalKrullDim (f.fiber (IsLocalRing.closedPoint A)) ≤ 1)
    (hfinite : ∀ E : Set X, E.Finite → E ⊆ f ⁻¹' {IsLocalRing.closedPoint A} →
      ∃ U : X.Opens, IsAffineOpen U ∧ E ⊆ (U : Set X)) :
    ∃ U V : X.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ := by
  classical
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := { }
  let y := IsLocalRing.closedPoint A
  let Y := f.fiber y
  let i : Y ⟶ X := f.fiberι y
  have hdimY : topologicalKrullDim Y ≤ 1 := hdim
  let e : (Y : Type u) ≃ₜ (f ⁻¹' {y} : Set X) := f.fiberHomeo y
  have : NoetherianSpace Y :=
    (noetherianSpace_iff_of_homeomorph e).mpr (NoetherianSpace.set _)
  have hgfin : (genericPoints (Y : Type u)).Finite :=
    genericPoints.finite NoetherianSpace.finite_irreducibleComponents
  have hirange : Set.range i = f ⁻¹' {y} := f.range_fiberι y
  have hsubset (S : Set Y) : i '' S ⊆ f ⁻¹' {y} := by
    rintro z ⟨w, hw, rfl⟩
    rw [← hirange]
    exact ⟨w, rfl⟩
  obtain ⟨U, hU, hgen⟩ := hfinite (i '' genericPoints (Y : Type u))
    (hgfin.image i) (hsubset _)
  let T : Set Y := (i ⁻¹' (U : Set X))ᶜ
  have hT : IsClosed T := (U.isOpen.preimage i.continuous).isClosed_compl
  have hTfin : T.Finite :=
    Stacks.Topology.Dimension.finite_of_not_irreducibleComponent_subset hdimY hT (by
      intro C hC hCT
      let eta := genericPoints.ofComponent (⟨C, hC⟩ : irreducibleComponents (Y : Type u))
      have heta : (eta : Y) ∈ C :=
        (genericPoints.isGenericPoint_ofComponent (⟨C, hC⟩ : irreducibleComponents (Y : Type u))).mem
      have hnot : (eta : Y) ∈ T := hCT heta
      change i (eta : Y) ∉ U at hnot
      exact hnot (hgen ⟨(eta : Y), eta.property, rfl⟩))
  obtain ⟨V, hV, hTV⟩ := hfinite (i '' T) (hTfin.image i) (hsubset _)
  refine ⟨U, V, hU, hV, eq_top_of_contains_closed_fibre f (U ⊔ V) ?_⟩
  intro z
  change i z ∈ U ∨ i z ∈ V
  by_cases hz : i z ∈ U
  · exact Or.inl hz
  · have hzT : z ∈ T := hz
    exact Or.inr (hTV ⟨z, hzT, rfl⟩)

end QHD.StacksBridge

#print axioms QHD.StacksBridge.eq_top_of_contains_closed_fibre
#print axioms QHD.StacksBridge.exists_two_affine_resolution_cover
