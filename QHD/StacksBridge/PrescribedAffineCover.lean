import QHD.StacksBridge.ProjectiveResolutionCover

/-! # Two affine neighbourhoods with prescribed finite common locus

The prescribed points are put into both affine opens. In particular this
construction does not require the intersections of the exceptional
components to be reduced, or the components to have principal equations.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace QHD.StacksBridge

set_option backward.isDefEq.respectTransparency false in
/-- The two-affine cover construction can retain any prescribed finite
subset of the closed fibre in *both* opens. -/
theorem exists_two_affine_resolution_cover_retaining {A : Type u} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    [IsProper f] (hdim : topologicalKrullDim (f.fiber (IsLocalRing.closedPoint A)) ≤ 1)
    (hfinite : ∀ E : Set X, E.Finite → E ⊆ f ⁻¹' {IsLocalRing.closedPoint A} →
      ∃ U : X.Opens, IsAffineOpen U ∧ E ⊆ (U : Set X))
    (S : Set X) (hS : S.Finite) (hSf : S ⊆ f ⁻¹' {IsLocalRing.closedPoint A}) :
    ∃ U V : X.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ ∧
      S ⊆ (U : Set X) ∧ S ⊆ (V : Set X) := by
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
  have hsubset (T : Set Y) : i '' T ⊆ f ⁻¹' {y} := by
    rintro z ⟨w, hw, rfl⟩
    rw [← hirange]
    exact ⟨w, rfl⟩
  let G := i '' genericPoints (Y : Type u)
  obtain ⟨U, hU, hGU⟩ := hfinite (G ∪ S) ((hgfin.image i).union hS)
    (Set.union_subset (hsubset _) hSf)
  have hgen : G ⊆ (U : Set X) := fun x hx => hGU (Or.inl hx)
  have hSU : S ⊆ (U : Set X) := fun x hx => hGU (Or.inr hx)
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
  obtain ⟨V, hV, hTV⟩ := hfinite (i '' T ∪ G ∪ S)
    (((hTfin.image i).union (hgfin.image i)).union hS)
    (Set.union_subset (Set.union_subset (hsubset _) (hsubset _)) hSf)
  refine ⟨U, V, hU, hV, eq_top_of_contains_closed_fibre f (U ⊔ V) ?_, hSU,
    fun x hx => hTV (Or.inr hx)⟩
  intro z
  change i z ∈ U ∨ i z ∈ V
  by_cases hz : i z ∈ U
  · exact Or.inl hz
  · have hzT : z ∈ T := hz
    exact Or.inr (hTV (Or.inl (Or.inl ⟨z, hzT, rfl⟩)))

/-- Projectivity supplies the finite-set affine-neighbourhood input. -/
theorem exists_two_affine_projective_resolution_cover_retaining {A : Type u}
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) [IsProper f] (hproj : HasProjectiveEmbedding A X)
    (hdim : topologicalKrullDim (f.fiber (IsLocalRing.closedPoint A)) ≤ 1)
    (S : Set X) (hS : S.Finite) (hSf : S ⊆ f ⁻¹' {IsLocalRing.closedPoint A}) :
    ∃ U V : X.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ ∧
      S ⊆ (U : Set X) ∧ S ⊆ (V : Set X) :=
  exists_two_affine_resolution_cover_retaining f hdim
    (fun E hE _ => exists_affine_open_of_projective_embedding hproj hE) S hS hSf

end QHD.StacksBridge

#print axioms QHD.StacksBridge.exists_two_affine_resolution_cover_retaining
#print axioms QHD.StacksBridge.exists_two_affine_projective_resolution_cover_retaining
