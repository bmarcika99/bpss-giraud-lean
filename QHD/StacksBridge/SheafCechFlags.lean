import QHD.StacksBridge.AffineCechComparison

/-! # The canonical flags on a resolution

For a fixed affine pair these flags and their boundary are available
for every coherent sheaf and every twist. They use sections of the
actual ideal multiples, including at a nonreduced exceptional cycle.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Geometry

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    (ρ : K →+* A) (f : X ⟶ Spec (.of A))

def restrict (F : X.Modules) {U V : X.Opens} (h : U ≤ V) :
    fieldSections ρ f F V →ₗ[K] fieldSections ρ f F U where
  toFun := fun x => res F h x
  map_add' x y := map_add (res F h).hom x y
  map_smul' k x := res_smul F h (baseRingHom A f (ρ k)) x

variable (E : ι → X.IdealSheafData)

def sheafFlag (F : X.Modules) [F.IsQuasicoherent] (U : X.Opens) : CycleFlag ι K where
  space := fieldSections ρ f F U
  cut D := LinearMap.range (sectionMap ρ f U (cycleTwistι (integralCycleIdeal E D) F))
  start x := by
    change x ∈ LinearMap.range (sectionMap ρ f U (cycleTwistι (integralCycleIdeal E 0) F))
    rw [integralCycleIdeal_zero]
    letI : IsIso (cycleTwistι 1 F) := unit_twist_iso F
    change ∃ y, (cycleTwistι 1 F).app U y = x
    exact (AddCommGrpCat.epi_iff_surjective ((cycleTwistι 1 F).app U)).mp inferInstance x
  nested D i h := by
    change LinearMap.range (sectionMap ρ f U (cycleTwistι (integralCycleIdeal E (bump D i)) F)) ≤
      LinearMap.range (sectionMap ρ f U (cycleTwistι (integralCycleIdeal E D) F))
    unfold bump
    rw [integralCycleIdeal_bump E D h i]
    rintro x ⟨y,rfl⟩
    let J := integralCycleIdeal E D
    refine ⟨sectionMap ρ f U (cycleStepInclusion (E i) J F) y,?_⟩
    change (cycleTwistι J F).app U ((cycleStepInclusion (E i) J F).app U y) =
      (cycleTwistι (E i * J) F).app U y
    rw [← comp_apply,cycleStepInclusion_comp_ι]

def pairFlag (P Q : CycleFlag ι K) : CycleFlag ι K where
  space := ModuleCat.of K (P.space × Q.space)
  cut D := (P.cut D).prod (Q.cut D)
  start x := ⟨P.start x.1,Q.start x.2⟩
  nested D i h := fun _ hx => ⟨P.nested D i h hx.1,Q.nested D i h hx.2⟩

def cechMap (F : X.Modules) [F.IsQuasicoherent] (B : Cover X) :
    FlagMap (pairFlag (sheafFlag ρ f E F B.U) (sheafFlag ρ f E F B.V))
      (sheafFlag ρ f E F B.over) where
  map := ((restrict ρ f F B.l).comp
      (LinearMap.fst K (fieldSections ρ f F B.U) (fieldSections ρ f F B.V))) -
    ((restrict ρ f F B.r).comp
      (LinearMap.snd K (fieldSections ρ f F B.U) (fieldSections ρ f F B.V)))
  preserves D _ x hx := by
    let T := cycleTwist (integralCycleIdeal E D) F
    let j : T ⟶ F := cycleTwistι (integralCycleIdeal E D) F
    change (∃ a, sectionMap ρ f B.U j a = x.1) ∧ (∃ b, sectionMap ρ f B.V j b = x.2) at hx
    obtain ⟨a,ha⟩ := hx.1
    obtain ⟨b,hb⟩ := hx.2
    refine ⟨restrict ρ f T B.l a - restrict ρ f T B.r b,?_⟩
    change j.app B.U a = x.1 at ha
    change j.app B.V b = x.2 at hb
    change j.app B.over (res T B.l a - res T B.r b) =
      res F B.l x.1 - res F B.r x.2
    rw [map_sub,app_res,app_res,ha,hb]

variable (F : X.Modules) [F.IsCoherent] (W : ICycle ι) (B : Cover X)

abbrev canonicalMap :=
  letI : (twisted E F W).IsQuasicoherent := twisted_qc E F W
  cechMap ρ f E (twisted E F W) B

def canonicalModel : SectionModel ρ f E F W B (canonicalMap ρ f E F W B) where
  pair := LinearEquiv.refl K _
  overlap := LinearEquiv.refl K _
  difference _ := rfl
  image _ _ _ := Iff.rfl

def canonicalAmbient : AmbientCech ρ f E F W (canonicalMap ρ f E F W B) :=
  (canonicalModel ρ f E F W B).ambient

/-- A single affine pair works simultaneously for the three sheaves
and, more generally, for every coherent module. -/
theorem resolution_comparison [IsLocalRing A] [IsNoetherianRing A] [IsProper f]
    (r : ExceptionalFamily f E) :
    ∃ B : Cover X, ∀ (T : X.Modules) [T.IsCoherent] (D : ICycle ι),
      Nonempty (AmbientCech ρ f E T D (canonicalMap ρ f E T D B)) := by
  obtain ⟨U,V,hU,hV,h⟩ := exists_two_affine_projective_resolution_cover f r.proj r.closed
  let C : Cover X := ⟨U,V,hU,hV,h⟩
  exact ⟨C,fun T _ D => ⟨canonicalAmbient ρ f E T D C⟩⟩

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.canonicalAmbient
#print axioms QHD.StacksBridge.OpenCech.resolution_comparison
