import QHD.StacksBridge.SurfaceLeray
import QHD.StacksBridge.LerayPointSupport
import QHD.StacksBridge.ResolutionPushforward
import QHD.StacksBridge.ClosedFibreVanishing

/-! # The Leray term is cohomology on the local resolution -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.FormalFunctions Stacks.Cohomology.FormalFunctions
open QHD.StacksBridge.OpenCech
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge.Leray

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000

variable {K : Type u} [Field K] {Y Z : Scheme.{u}}

theorem germ_bijective (R : Y.Modules) (x : Y) (hx : IsClosed ({x} : Set Y))
    (hs : PointSectionSupport R x) :
    Function.Bijective (R.presheaf.germ ⊤ x trivial) := by
  constructor
  · intro s t h
    obtain ⟨U,hu,i,j,he⟩ := R.presheaf.germ_eq (U := ⊤) (V := ⊤) x trivial trivial s t h
    have hij := Subsingleton.elim i j
    subst j
    exact pointSupported_restriction_injective R x hx hs i.le hu he
  · intro z
    obtain ⟨U,hu,s,hsz⟩ := R.presheaf.exists_germ_eq (x := x) z
    obtain ⟨t,ht⟩ := pointSupported_restriction_surjective R x hx hs (le_top : U ≤ ⊤) s
    refine ⟨t,?_⟩
    exact (R.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) x hu t).symm.trans
      ((congrArg (fun z => R.presheaf.germ U x hu z) ht).trans hsz)

variable (p : Y ⟶ Spec (.of K)) (ρ : Z ⟶ Y) [IsProper ρ]
    (x : Y) [Algebra K (Y.presheaf.stalk x)]

theorem local_cohomology (hx : IsClosed ({x} : Set Y))
    (away : ∀ y, y ≠ x → topologicalKrullDim (ρ.fiber y) ≤ ((0 : ℕ) : WithBot ℕ∞))
    (coeff : ∀ k, algebraMap K (Y.presheaf.stalk x) k =
      Y.presheaf.germ ⊤ x trivial (baseRingHom K p k))
    (F : Z.Modules) [F.IsQuasicoherent] (n : ℕ) (hn : 0 < n) :
    Nonempty (surfaceH p 0 (higherImage ρ n F) ≃ₗ[K]
      fieldH (algebraMap K (Y.presheaf.stalk x)) (stalkBaseChangeStructure ρ x) n
        (stalkBaseChangeModule ρ F x)) := by
  let R := higherImage ρ n F
  let g := R.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x)
  have hs := higherImage_supported ρ F x away n hn
  obtain ⟨e⟩ := resolution_higherDirectImage_stalk ρ F x n
  let m : globalSpace (RingHom.id K) p R →ₗ[K]
      fieldH (algebraMap K (Y.presheaf.stalk x)) (stalkBaseChangeStructure ρ x) n
        (stalkBaseChangeModule ρ F x) :=
    { toFun := fun s => e (R.presheaf.germ ⊤ x trivial s)
      map_add' := by
        intro s t
        change e (g.hom (s+t)) = e (g.hom s) + e (g.hom t)
        exact (congrArg (fun z => e z) (g.hom.map_add _ _)).trans (e.map_add _ _)
      map_smul' := by
        intro k s
        change e (R.presheaf.germ ⊤ x trivial (baseRingHom K p k • (show Γ(R,⊤) from s))) =
          algebraMap K (Y.presheaf.stalk x) k • e (R.presheaf.germ ⊤ x trivial s)
        rw [Stacks.ModuleStalkSpecialization.germ_smul R (U := ⊤) (x := x) trivial,← coeff,e.map_smul] }
  have hm : Function.Bijective m := e.bijective.comp (germ_bijective R x hx hs)
  exact ⟨(atZero (RingHom.id K) p R).trans (LinearEquiv.ofBijective m hm)⟩

variable [IsNoetherianRing (Y.presheaf.stalk x)]
    (hx : IsClosed ({x} : Set Y))
    (proj : HasProjectiveEmbedding (Y.presheaf.stalk x) (stalkBaseChange ρ x))
    (dim : topologicalKrullDim ((stalkBaseChangeStructure ρ x).fiber
      (IsLocalRing.closedPoint (Y.presheaf.stalk x))) ≤ 1)
    (away : ∀ y, y ≠ x → topologicalKrullDim (ρ.fiber y) ≤ ((0 : ℕ) : WithBot ℕ∞))
    (coeff : ∀ k, algebraMap K (Y.presheaf.stalk x) k =
      Y.presheaf.germ ⊤ x trivial (baseRingHom K p k))

/- Vanish in the local model. This uses the two-affine cover already
constructed by QHD and avoids the general proper fibre dimension theorem. -/
include hx proj dim away coeff in
theorem higher_sections_zero (F : Z.Modules) [F.IsQuasicoherent] (n : ℕ) (hn : 2 ≤ n) :
    IsZero (surfaceH p 0 (higherImage ρ n F)) := by
  obtain ⟨e⟩ := local_cohomology p ρ x hx away coeff F n (by omega)
  let A := Y.presheaf.stalk x
  let f := stalkBaseChangeStructure ρ x
  let G := stalkBaseChangeModule ρ F x
  letI : IsProper f := MorphismProperty.of_isPullback (P := @IsProper)
    (IsPullback.of_hasPullback ρ (Y.fromSpecStalk x)) inferInstance
  have hlocal : IsLocalRing (Y.presheaf.stalk x : Type u) :=
    Y.toLocallyRingedSpace.isLocalRing x
  have hz := @isZero_cohomology_two_le_of_projective
    (Y.presheaf.stalk x : Type u) inferInstance hlocal inferInstance
    _ f inferInstance proj dim G inferInstance n hn
  letI : (ModuleCat.restrictScalars (baseRingHom A f)).Additive := ⟨by intros; rfl⟩
  letI : (ModuleCat.restrictScalars (algebraMap K (Y.presheaf.stalk x))).Additive :=
    ⟨by intros; rfl⟩
  have ha : IsZero (cohomologyOverBase A f n G) :=
    Functor.map_isZero (ModuleCat.restrictScalars (baseRingHom A f)) hz
  have hk : IsZero (fieldH (algebraMap K (Y.presheaf.stalk x)) f n G) :=
    Functor.map_isZero (ModuleCat.restrictScalars (algebraMap K (Y.presheaf.stalk x))) ha
  exact hk.of_iso e.toModuleIso

include hx proj dim away coeff in
theorem local_edge {V : Y.Modules} {F : Z.Modules} [F.IsQuasicoherent]
    (e : (Scheme.Modules.pushforward ρ).obj F ≅ V)
    {G : (stalkBaseChange ρ x).Modules} (l : stalkBaseChangeModule ρ F x ≅ G) :
    Nonempty (LerayEdge p (ρ ≫ p) V F
      (fieldH (algebraMap K (Y.presheaf.stalk x)) (stalkBaseChangeStructure ρ x) 1 G)) := by
  obtain ⟨a⟩ := local_cohomology p ρ x hx away coeff F 1 one_pos
  let b := fieldEquiv (algebraMap K (Y.presheaf.stalk x)) (stalkBaseChangeStructure ρ x) 1 l
  have z02 := higher_sections_zero p ρ x hx proj dim away coeff F 2 le_rfl
  have z11 : IsZero (surfaceH p 1 (higherImage ρ 1 F)) := by
    letI : Subsingleton (surfaceH p 1 (higherImage ρ 1 F)) :=
      pointSupported_higher p _ x hx (higherImage_supported ρ F x away 1 one_pos) 1 one_pos
    rw [IsZero.iff_id_eq_zero]
    ext v
    exact Subsingleton.elim _ _
  exact ⟨surfaceEdgeWith p ρ e (a.trans b).toModuleIso z02 z11⟩

end QHD.StacksBridge.Leray
