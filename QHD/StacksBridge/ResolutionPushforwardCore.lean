import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.GenericBaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.Modification
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GenericResidueFieldOfSpec
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Normal
import StacksFrontier.AlgebraicGeometry.Descent.VectorBundleCodimensionOne
import StacksFrontier.AlgebraicGeometry.Etale.GeometricallyIrreducibleFibres
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.StructureSheaf
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.RelativeGenericPoints
import StacksFrontier.AlgebraicGeometry.Properties.QuasiAffine
import StacksFrontier.AlgebraicGeometry.Fibres.SectionsFromFibre
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.ConnectedFibresOverField
import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.GeometricallyConnectedFibre
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.FlatBaseChange
import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk

/-! # Structure-sheaf pushforward without connected-fibre machinery

This is the first conclusion of Stacks Tag 0AY8, with the generic-fibre
identification for a birational morphism. The proof bodies are extracted from
these files of the pinned Stacks dependency:

* `Morphisms/Dominant/ModificationGlobalSections.lean`;
* `MoreMorphisms/SteinFactorization/NormalBase.lean`;
* `MoreMorphisms/SteinFactorization/ConnectedFibres.lean` (only flatness of
  the residue-field point when the residue map is an isomorphism).

The original combined modules also prove geometric connectedness of fibres.
Those results use idempotent extension and formal functions, neither of which
is needed for the structure-sheaf conclusion. In particular, we do not import
`ModificationGlobalSections`, `NormalBase`, `ConnectedFibres`, or
`IdempotentExtensionApproximation`.

The two exported declarations carry a `qhd_` prefix so this local extraction
can coexist with the original Stacks modules. The other helpers are private.
-/

noncomputable section

universe u

section GenericFibre

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

private theorem finite_irreducibleComponents_univ_of_irreducibleSpace (X : Scheme.{u})
    [IrreducibleSpace X] : Finite (irreducibleComponents X) := by
  have h : irreducibleComponents (X : Type u) = {(Set.univ : Set X)} :=
    irreducibleComponents_eq_singleton
  rw [h]
  infer_instance

/-- Precomposing the right leg of a pullback square with an isomorphism does not change whether
the projection to that leg is an isomorphism. -/
private theorem isIso_pullback_snd_of_eq_comp {X Y Z W : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (i : W ⟶ Y) [IsIso i] (k : W ⟶ Z) (hk : k = i ≫ g)
    (h : IsIso (pullback.snd f g)) : IsIso (pullback.snd f k) := by
  subst hk
  let e : pullback f (i ≫ g) ⟶ pullback f g :=
    pullback.lift (pullback.fst f (i ≫ g)) (pullback.snd f (i ≫ g) ≫ i)
      (by rw [pullback.condition, Category.assoc])
  let e' : pullback f g ⟶ pullback f (i ≫ g) :=
    pullback.lift (pullback.fst f g) (pullback.snd f g ≫ inv i)
      (by rw [Category.assoc, IsIso.inv_hom_id_assoc, pullback.condition])
  have h1 : e ≫ e' = 𝟙 _ := by
    apply pullback.hom_ext <;>
      simp only [e, e', Category.assoc, Category.id_comp, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_snd_assoc, IsIso.hom_inv_id, Category.comp_id]
  have h2 : e' ≫ e = 𝟙 _ := by
    apply pullback.hom_ext <;>
      simp only [e, e', Category.assoc, Category.id_comp, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_snd_assoc, IsIso.inv_hom_id, Category.comp_id]
  have he : IsIso e := ⟨e', h1, h2⟩
  have hsnd : pullback.snd f (i ≫ g) = e ≫ pullback.snd f g ≫ inv i := by
    simp only [e, pullback.lift_snd_assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [hsnd]
  infer_instance

/-- The fibre of a birational morphism from an irreducible scheme over the generic point of an
integral target is the spectrum of the residue field at that point. -/
theorem qhd_isIso_fiberToSpecResidueField_genericPoint_of_isBirational {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IrreducibleSpace X] [IsIntegral Y] (hf : IsBirational f) :
    IsIso (f.fiberToSpecResidueField (genericPoint Y)) := by
  have := finite_irreducibleComponents_univ_of_irreducibleSpace X
  have := finite_irreducibleComponents_univ_of_irreducibleSpace Y
  have hstalk : IsIso (pullback.snd f (Y.fromSpecStalk (genericPoint Y))) :=
    isIso_pullback_snd_fromSpecStalk_of_isBirational f hf (genericPoint Y)
      (by rw [genericPoints_eq_singleton]; rfl)
  have hres := AlgebraicGeometry.isIso_residue_genericPoint Y
  have hi : IsIso (Spec.map (Y.residue (genericPoint Y))) := by
    have := hres; infer_instance
  exact isIso_pullback_snd_of_eq_comp f (Y.fromSpecStalk (genericPoint Y))
    (Spec.map (Y.residue (genericPoint Y))) (Y.fromSpecResidueField (genericPoint Y))
    (Scheme.Hom.ext' rfl) hstalk

end AlgebraicGeometry

end GenericFibre

section StructureSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Stacks.SteinFactorization

open Stacks.AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- The scheme-theoretic fibre morphism is the second projection of the defining pullback
square. -/
private theorem fiberToSpecResidueField_eq_pullback_snd {A B : Scheme.{u}} (h : A ⟶ B) (b : B) :
    h.fiberToSpecResidueField b = pullback.snd h (B.fromSpecResidueField b) := rfl

/-- An isomorphism of schemes is an isomorphism on the structure sheaves. -/
private theorem isIso_c_of_isIso {A B : Scheme.{u}} (h : A ⟶ B) [IsIso h] : IsIso h.c :=
  PresheafedSpace.c_isIso_of_iso h.toPshHom

/-- The condition `h_*𝒪 = 𝒪` is stable under composition: the map of a composite is the
composite of one map with the pushforward of the other. -/
private theorem isIso_c_comp {A B C : Scheme.{u}} (g : A ⟶ B) (h : B ⟶ C)
    (hg : IsIso g.c) (hh : IsIso h.c) : IsIso (g ≫ h).c :=
  have := hg
  have := hh
  (asIso h.c ≪≫
    (TopCat.Presheaf.pushforward CommRingCat h.base).mapIso (asIso g.c)).isIso_hom

/-- Flatness of the residue-field point when the residue map is invertible. -/
private theorem flat_fromSpecResidueField_of_isIso_residue (x : X) [IsIso (X.residue x)] :
    Flat (X.fromSpecResidueField x) := by
  rw [Scheme.fromSpecResidueField]
  have h₁ : Flat (Spec.map (X.residue x)) := inferInstance
  have h₂ : Flat (X.fromSpecStalk x) := flat_fromSpecStalk X x
  exact MorphismProperty.comp_mem _ _ _ h₁ h₂

/-- The morphism `Spec κ(ξ) ⟶ S` from the generic point of an integral scheme is flat. -/
private theorem flat_fromSpecResidueField_genericPoint (S : Scheme.{u}) [IsIntegral S] :
    Flat (S.fromSpecResidueField (genericPoint S)) :=
  have : IsIso (S.residue (genericPoint S)) := AlgebraicGeometry.isIso_residue_genericPoint S
  flat_fromSpecResidueField_of_isIso_residue (genericPoint S)

/-- For a proper morphism `h : X ⟶ T` onto an affine scheme with `Γ(T, ⊤) ⟶ Γ(X, ⊤)` an
isomorphism, the second factor of the Stein factorization of `h` is an isomorphism: the relative
normalization of an affine scheme is affine, its global sections are those of `X` because `h` is
universally closed, and those are the global sections of `T` by hypothesis. -/
private theorem isIso_fromNormalization_of_isIso_appTop {T : Scheme.{u}} (h : X ⟶ T) [IsProper h]
    [IsAffine T] (hΓ : IsIso h.appTop) : IsIso h.fromNormalization := by
  have : IsIso h.toNormalization.appTop := by
    have h₀ := Scheme.Hom.isIso_toNormalization_app h (isAffineOpen_top T)
    change IsIso (h.toNormalization.app ⊤)
    rwa [Scheme.Hom.preimage_top] at h₀
  have : IsIso (h.fromNormalization.appTop ≫ h.toNormalization.appTop) := by
    rw [← Scheme.Hom.comp_appTop, Scheme.Hom.toNormalization_fromNormalization]
    exact hΓ
  have : IsIso h.fromNormalization.appTop :=
    IsIso.of_isIso_comp_right _ h.toNormalization.appTop
  exact AlgebraicGeometry.isIso_of_isAffine_of_isIso_appTop h.fromNormalization inferInstance

/-- For a proper morphism `f : X ⟶ S` onto an integral scheme with `H⁰(X_ξ, 𝒪) = κ(ξ)` at the
generic point `ξ`, the fibre of the second factor `π : S' ⟶ S` of the Stein factorization over
`ξ` is `Spec κ(ξ)`.

The morphism `Spec κ(ξ) ⟶ S` is flat, because the local ring of `S` at `ξ` is already a field, so
forming the Stein factorization commutes with base change along it
(`Stacks.SteinFactorization.isIso_normalizationPullback`); the fibre of `π` over `ξ` is therefore
the intermediate scheme of the factorization of `X_ξ ⟶ Spec κ(ξ)`, which is
`Spec H⁰(X_ξ, 𝒪) = Spec κ(ξ)`. -/
private theorem isIso_fiberToSpecResidueField_fromNormalization_genericPoint (f : X ⟶ S)
    [IsProper f] [IsIntegral S]
    (hΓ : IsIso (f.fiberToSpecResidueField (genericPoint S)).appTop) :
    IsIso (f.fromNormalization.fiberToSpecResidueField (genericPoint S)) := by
  rw [fiberToSpecResidueField_eq_pullback_snd] at hΓ ⊢
  have := flat_fromSpecResidueField_genericPoint S
  have hbase :
      IsIso (pullback.snd f (S.fromSpecResidueField (genericPoint S))).fromNormalization :=
    isIso_fromNormalization_of_isIso_appTop _ hΓ
  have : IsIso (f.normalizationPullback (S.fromSpecResidueField (genericPoint S))) :=
    isIso_normalizationPullback f (S.fromSpecResidueField (genericPoint S))
  have : IsIso (f.normalizationPullback (S.fromSpecResidueField (genericPoint S)) ≫
      pullback.snd f.fromNormalization (S.fromSpecResidueField (genericPoint S))) := by
    rw [Scheme.Hom.normalizationPullback_snd]
    exact hbase
  exact IsIso.of_isIso_comp_left
    (f.normalizationPullback (S.fromSpecResidueField (genericPoint S))) _

/-- **The heart of [Stacks, Tag 0AY8].**  Let `f : X ⟶ S` be a proper morphism from a reduced
scheme onto a normal integral scheme with generic point `ξ`.  If every generic point of an
irreducible component of `X` maps to `ξ` and `H⁰(X_ξ, 𝒪) = κ(ξ)`, then the second factor
`π : S' ⟶ S` of the Stein factorization of `f` is an isomorphism.

The intermediate scheme `S'` is reduced, its generic points all lie over `ξ`, and it has a single
point over `ξ`; so `S'` is integral with the same generic point data as `S`, hence `π` is
birational, and an integral birational morphism onto a normal integral scheme is an
isomorphism. -/
private theorem isIso_fromNormalization_of_isNormal (f : X ⟶ S) [IsProper f] [IsIntegral S]
    [AlgebraicGeometry.IsNormal S] [IsReduced X]
    (hgen : ∀ x : X, x ∈ genericPoints X → f x = genericPoint S)
    (hΓ : IsIso (f.fiberToSpecResidueField (genericPoint S)).appTop) :
    IsIso f.fromNormalization := by
  have hfib : IsIso (f.fromNormalization.fiberToSpecResidueField (genericPoint S)) :=
    isIso_fiberToSpecResidueField_fromNormalization_genericPoint f hΓ
  -- the fibre of `π` over `ξ` is a one-point scheme, since it is `Spec κ(ξ)`
  have : Subsingleton (f.fromNormalization.fiber (genericPoint S)) :=
    (Scheme.homeoOfIso
      (asIso (f.fromNormalization.fiberToSpecResidueField
        (genericPoint S)))).injective.subsingleton
  have hne : Nonempty f.normalization :=
    ⟨f.fromNormalization.fiberι (genericPoint S)
      ((asIso (f.fromNormalization.fiberToSpecResidueField (genericPoint S))).inv
        (IsLocalRing.closedPoint (S.residueField (genericPoint S))))⟩
  -- every generic point of `S'` lies over `ξ`
  have hmaps : ∀ z : f.normalization, z ∈ genericPoints f.normalization →
      f.fromNormalization z = genericPoint S := by
    intro z hz
    obtain ⟨y, T, hT, hyT, hy⟩ :=
      AlgebraicGeometry.exists_genericPoint_irreducibleComponent_mapping_to f
        (x := z) (Z := closure {z}) hz rfl
    have hyg : y ∈ genericPoints X := by
      change closure {y} ∈ irreducibleComponents X
      rw [hyT]
      exact hT
    rw [← hy, ← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization]
    exact hgen y hyg
  -- hence the generic points of `S'` form a single point
  have hsubpre : (f.fromNormalization ⁻¹' {genericPoint S}).Subsingleton := by
    intro a ha b hb
    have h₀ := Subsingleton.elim
      ((f.fromNormalization.fiberHomeo (genericPoint S)).symm ⟨a, ha⟩)
      ((f.fromNormalization.fiberHomeo (genericPoint S)).symm ⟨b, hb⟩)
    have h₁ := congrArg (f.fromNormalization.fiberHomeo (genericPoint S)) h₀
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at h₁
    exact congrArg Subtype.val h₁
  have hgpsub : (genericPoints f.normalization).Subsingleton :=
    hsubpre.anti fun z hz ↦ Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (hmaps z hz))
  obtain ⟨z₀, hz₀⟩ : (genericPoints f.normalization).Nonempty := by
    obtain ⟨w⟩ := hne
    exact ⟨_, (genericPoints.ofComponent (⟨irreducibleComponent w,
      irreducibleComponent_mem_irreducibleComponents w⟩ :
        irreducibleComponents f.normalization)).property⟩
  have hsingle : genericPoints f.normalization = {z₀} := hgpsub.eq_singleton_of_mem hz₀
  -- so `S'` is irreducible, and being reduced it is integral
  have : IrreducibleSpace f.normalization := by
    have hcl : closure ({z₀} : Set f.normalization) = Set.univ := by
      rw [← hsingle]
      exact genericPoints.closure
    rw [irreducibleSpace_def, Set.top_eq_univ, ← hcl]
    exact isIrreducible_singleton.closure
  have : IsIntegral f.normalization :=
    isIntegral_of_irreducibleSpace_of_isReduced f.normalization
  have hz₀eq : z₀ = genericPoint f.normalization := by
    have hsingle' := hsingle
    rw [genericPoints_eq_singleton] at hsingle'
    exact (Set.singleton_eq_singleton_iff.mp hsingle').symm
  have hpt : f.fromNormalization z₀ = genericPoint S := hmaps z₀ hz₀
  -- `π` is an isomorphism on local rings at the generic point: both residue maps are
  -- isomorphisms, and so is the induced map of residue fields because the fibre is `Spec κ(ξ)`
  have hstalk₀ : IsIso (f.fromNormalization.stalkMap z₀) := by
    have : IsIso (f.fromNormalization.fiberToSpecResidueField (f.fromNormalization z₀)) := by
      rw [hpt]; exact hfib
    have : IsIso (f.fromNormalization.residueFieldMap z₀) :=
      AlgebraicGeometry.isIso_residueFieldMap_of_isIso_fiberToSpecResidueField
        f.fromNormalization z₀
    have : IsIso (S.residue (f.fromNormalization z₀)) := by
      rw [hpt]; exact AlgebraicGeometry.isIso_residue_genericPoint S
    have : IsIso (f.normalization.residue z₀) := by
      rw [hz₀eq]; exact AlgebraicGeometry.isIso_residue_genericPoint f.normalization
    have hnat : IsIso (S.residue (f.fromNormalization z₀) ≫
        f.fromNormalization.residueFieldMap z₀) := inferInstance
    rw [Scheme.residue_residueFieldMap] at hnat
    have := hnat
    exact IsIso.of_isIso_comp_right _ (f.normalization.residue z₀)
  have hstalk : ∀ z : f.normalization, z ∈ genericPoints f.normalization →
      IsIso (f.fromNormalization.stalkMap z) := by
    intro z hz
    rw [hsingle, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hstalk₀
  -- and it matches up the generic points
  have hbij : Set.BijOn f.fromNormalization (genericPoints f.normalization)
      (genericPoints S) := by
    have hb : Set.BijOn f.fromNormalization {z₀} (f.fromNormalization '' {z₀}) :=
      (Set.injOn_singleton _ _).bijOn_image
    rw [Set.image_singleton, hpt] at hb
    rw [hsingle, genericPoints_eq_singleton]
    exact hb
  exact AlgebraicGeometry.isIso_of_isIntegralHom_of_isBirational_of_isNormal f.fromNormalization
    (AlgebraicGeometry.isBirational_of_bijOn_of_isIso_stalkMap _ hbij hstalk)

/-- Under the hypotheses of Tag 0AY8, with the hypothesis on the generic fibre phrased through
`Scheme.ΓSpecIso`, the second factor of the Stein factorization is an isomorphism. -/
private theorem isIso_fromNormalization_of_isNormal_of_isIso_inv_comp
    (f : X ⟶ S) [IsProper f] [IsIntegral S] [AlgebraicGeometry.IsNormal S] [IsReduced X]
    (hgen : ∀ x : X, x ∈ genericPoints X → f x = genericPoint S)
    (hΓ : IsIso ((Scheme.ΓSpecIso (S.residueField (genericPoint S))).inv ≫
      (f.fiberToSpecResidueField (genericPoint S)).appTop)) :
    IsIso f.fromNormalization :=
  isIso_fromNormalization_of_isNormal f hgen
    (IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (S.residueField (genericPoint S))).inv _)

/-- **Stacks Project, Tag 0AY8, first conclusion.**  Let `f : X ⟶ S` be a proper morphism from a
reduced scheme onto a normal integral scheme with generic point `ξ`.  If every generic point of
an irreducible component of `X` maps to `ξ` and `H⁰(X_ξ, 𝒪) = κ(ξ)`, then `f_*𝒪_X = 𝒪_S`.

The second factor of the Stein factorization is an isomorphism, and the first already satisfies
`f'_*𝒪_X = 𝒪_{S'}` by clause (3) of [Stacks, Tag 03H2]. -/
theorem qhd_isIso_c_of_isNormal (f : X ⟶ S) [IsProper f] [IsIntegral S]
    [AlgebraicGeometry.IsNormal S] [IsReduced X]
    (hgen : ∀ x : X, x ∈ genericPoints X → f x = genericPoint S)
    (hΓ : IsIso ((Scheme.ΓSpecIso (S.residueField (genericPoint S))).inv ≫
      (f.fiberToSpecResidueField (genericPoint S)).appTop)) :
    IsIso f.c := by
  have : IsIso f.fromNormalization :=
    isIso_fromNormalization_of_isNormal_of_isIso_inv_comp f hgen hΓ
  have h := isIso_c_comp f.toNormalization f.fromNormalization
    (isIso_c_toNormalization_of_isProper f) (isIso_c_of_isIso f.fromNormalization)
  rwa [Scheme.Hom.toNormalization_fromNormalization] at h

end Stacks.SteinFactorization

end StructureSheaf

end
