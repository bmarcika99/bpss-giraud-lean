import QHD.StacksBridge.DerivedComparisonShift

/-! # Dimension shifting for the ringed-space comparison

Work between RΓ on the base and RΓ after Rf_* until the last step.
The comparison with the cohomology on the source of f is an isomorphism
on the entire target functor. In particular its naturality transports
vanishing of maps, including maps into acyclic twists.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry Opposite Stacks.Cohomology

universe u

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] Stacks.Cohomology.abelianModules
  Stacks.Cohomology.enoughInjectivesModules Stacks.Cohomology.additiveEvaluation
attribute [local instance] Functor.commShiftRightDerivedFunctorPlus
  Functor.natTransCommShiftRightDerivedFunctorPlusUnit
  Functor.isTriangulated_rightDerivedFunctorPlus

variable {A B : RingedSpace.{u,u}}

/-- Two modules and a map from the module downstairs into the direct image. -/
structure ComparisonPair (f : A ⟶ B) where
  lower : Modules B
  upper : Modules A
  arrow : lower ⟶ (pushforward f).obj upper

namespace ComparisonPair

variable {f : A ⟶ B} (X Y Z : ComparisonPair f)

/-- Short exact sequences on the two spaces. There is no exactness
condition on the direct image of the second sequence. -/
structure Extension where
  i : X.lower ⟶ Y.lower
  p : Y.lower ⟶ Z.lower
  j : X.upper ⟶ Y.upper
  r : Y.upper ⟶ Z.upper
  ip : i ≫ p = 0
  jr : j ≫ r = 0
  lower_exact : (ShortComplex.mk i p ip).ShortExact
  upper_exact : (ShortComplex.mk j r jr).ShortExact
  left : i ≫ Y.arrow = X.arrow ≫ (pushforward f).map j
  right : p ≫ Z.arrow = Y.arrow ≫ (pushforward f).map r

abbrev sections (B : RingedSpace.{u,u}) := Stacks.Cohomology.moduleGlobalSections B

abbrev homology (B : RingedSpace.{u,u}) (q : ℕ) :=
  DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} ((ringCatSheaf B).obj.obj (op ⊤))) (q : ℤ)

abbrev throughImage (f : A ⟶ B) (q : ℕ) :=
  DerivedCategory.Plus.singleFunctor (Modules A) 0 ⋙
    (pushforward f).rightDerivedFunctorPlus ⋙ (sections B).rightDerivedFunctorPlus ⋙ homology B q

def throughImageIso (f : A ⟶ B) (q : ℕ) :
    (sections A).rightDerived q ⋙ restrictGlobalScalars f ≅ throughImage f q :=
  ringedSectionsAlongIso f q ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor (Modules A) 0)
      (Functor.isoWhiskerRight (derivedGlobalSectionsComparison f) (homology B q))

def comparison (q : ℕ) :
    (spaceModuleCohomology B (q : ℤ)).obj X.lower ⟶ (throughImage f q).obj X.upper :=
  (homology B q).map ((sections B).rightDerivedFunctorPlus.map
    (toDerivedPushforward f X.arrow))

-- Carry out the composition calculations in generic categories, before
-- specializing to the definitionally equal derived-cohomology functors.
private theorem mapped_composite_isIso {D C E : Type*}
    [Category* D] [Category* C] [Category* E]
    (L : D ⥤ C) (H : C ⥤ E) {P Q R : D}
    (a : P ⟶ Q) (b : Q ⟶ R)
    (ha : IsIso (H.map (L.map a))) (hb : IsIso (H.map (L.map b))) :
    IsIso (H.map (L.map (a ≫ b))) := by
  rw [L.map_comp, H.map_comp]
  exact IsIso.comp_isIso' ha hb

private theorem mapped_iso_sandwich {C D : Type*} [Category* C] [Category* D]
    (H : C ⥤ D) {P Q R : C} {S T : D}
    (l : S ⟶ H.obj P) (a : P ⟶ Q) (b : Q ⟶ R) (r : H.obj R ⟶ T)
    (hl : IsIso l) (ha : IsIso (H.map a)) (hb : IsIso b) (hr : IsIso r) :
    IsIso (l ≫ H.map (a ≫ b) ≫ r) := by
  letI := hb
  rw [H.map_comp]
  exact IsIso.comp_isIso' hl (IsIso.comp_isIso'
    (IsIso.comp_isIso' ha (inferInstance : IsIso (H.map b))) hr)

theorem comparison_zero (h : Function.Bijective ((sections B).map X.arrow)) :
    Function.Bijective (X.comparison 0) := by
  let L := sections B
  letI : PreservesFiniteLimits L := inferInstanceAs
    (PreservesFiniteLimits (_root_.SheafOfModules.evaluation (ringCatSheaf B) (op ⊤)))
  letI : (pushforward f).IsRightAdjoint := (pullbackPushforwardAdjunction f).isRightAdjoint
  letI : PreservesFiniteLimits (pushforward f) := inferInstance
  haveI : IsIso (L.map X.arrow) := (ConcreteCategory.isIso_iff_bijective _).mpr h
  have hArrow : IsIso ((spaceModuleCohomology B ((0 : ℕ) : ℤ)).map X.arrow) := by
    let e : L ≅ spaceModuleCohomology B ((0 : ℕ) : ℤ) :=
      L.rightDerivedZeroIsoSelf.symm ≪≫ ringedSectionsIso B 0
    rw [← NatIso.naturality_1 e X.arrow]
    infer_instance
  have hUnit : IsIso ((homology B 0).map ((derivedModuleGlobalSections B).map
      ((singleRightDerivedUnit (pushforward f)).app X.upper))) :=
    (derived_unit_low_degrees (pushforward f) L X.upper).1
  have he := mapped_composite_isIso (derivedModuleGlobalSections B) (homology B 0)
    ((DerivedCategory.Plus.singleFunctor (Modules B) 0).map X.arrow)
    ((singleRightDerivedUnit (pushforward f)).app X.upper) hArrow hUnit
  exact (ConcreteCategory.isIso_iff_bijective (X.comparison 0)).mp he

theorem ringed_bijective (q : ℕ) (h : Function.Bijective (X.comparison q)) :
    Function.Bijective (ringedCohomologyMap f X.arrow q) := by
  have hcomp : IsIso (X.comparison q) := (ConcreteCategory.isIso_iff_bijective _).mpr h
  have hmid : IsIso ((homology B q).map ((derivedModuleGlobalSections B).map
      (toDerivedPushforward f X.arrow))) := hcomp
  have hleft := NatIso.hom_app_isIso (ringedSectionsIso B q) X.lower
  have hright := NatIso.inv_app_isIso (ringedSectionsAlongIso f q) X.upper
  have he := mapped_iso_sandwich (homology B q)
    ((ringedSectionsIso B q).hom.app X.lower)
    ((derivedModuleGlobalSections B).map (toDerivedPushforward f X.arrow))
    ((derivedGlobalSectionsComparison f).inv.app
      ((DerivedCategory.Plus.singleFunctor (Modules A) 0).obj X.upper))
    ((ringedSectionsAlongIso f q).inv.app X.upper)
    hleft hmid inferInstance hright
  exact (ConcreteCategory.isIso_iff_bijective (ringedCohomologyMap f X.arrow q)).mp he

variable {X Y Z}

namespace Extension

variable (S : Extension X Y Z)

/-- Only the two induced maps have to vanish. -/
def Kills (q : ℕ) : Prop :=
  ((sections B).rightDerived q).map S.i = 0 ∧ ((sections A).rightDerived q).map S.j = 0

theorem kills_of_acyclic (q : ℕ) (hl : IsZero (((sections B).rightDerived q).obj Y.lower))
    (hu : IsZero (((sections A).rightDerived q).obj Y.upper)) : S.Kills q :=
  ⟨hl.eq_of_tgt _ _, hu.eq_of_tgt _ _⟩

theorem kills_throughImage (q : ℕ) (h : S.Kills q) :
    (spaceModuleCohomology B (q : ℤ)).map S.i = 0 ∧ (throughImage f q).map S.j = 0 := by
  constructor
  · rw [← NatIso.naturality_1 (ringedSectionsIso B q) S.i, h.1, zero_comp, comp_zero]
  · have e : ((sections A).rightDerived q ⋙ restrictGlobalScalars f).map S.j = 0 := by
      change (restrictGlobalScalars f).map (((sections A).rightDerived q).map S.j) = 0
      rw [h.2]
      rfl
    rw [← NatIso.naturality_1 (throughImageIso f q) S.j, e, zero_comp, comp_zero]

def lowerTriangle : Triangle (DerivedCategory.Plus (Modules B)) :=
  Triangle.mk ((DerivedCategory.Plus.singleFunctor (Modules B) 0).map S.i)
    ((DerivedCategory.Plus.singleFunctor (Modules B) 0).map S.p)
    (Stacks.DerivedIndexing.singleδPlus S.lower_exact)

def upperTriangle : Triangle (DerivedCategory.Plus (Modules B)) :=
  (pushforward f).rightDerivedFunctorPlus.mapTriangle.obj
    (Triangle.mk ((DerivedCategory.Plus.singleFunctor (Modules A) 0).map S.j)
      ((DerivedCategory.Plus.singleFunctor (Modules A) 0).map S.r)
      (Stacks.DerivedIndexing.singleδPlus S.upper_exact))

theorem lower_distinguished : S.lowerTriangle ∈ distTriang _ :=
  Stacks.DerivedIndexing.singleTrianglePlus_distinguished S.lower_exact

theorem upper_distinguished : S.upperTriangle ∈ distTriang _ :=
  (pushforward f).rightDerivedFunctorPlus.map_distinguished _
    (Stacks.DerivedIndexing.singleTrianglePlus_distinguished S.upper_exact)

theorem left_square :
    S.lowerTriangle.mor₁ ≫ toDerivedPushforward f Y.arrow =
      toDerivedPushforward f X.arrow ≫ S.upperTriangle.mor₁ :=
  (toDerivedPushforward_comp_left f S.i Y.arrow).trans
    ((congrArg (fun a : X.lower ⟶ (pushforward f).obj Y.upper =>
      toDerivedPushforward f (F := Y.upper) a) S.left).trans
        (toDerivedPushforward_comp_right f X.arrow S.j).symm)

theorem right_square :
    S.lowerTriangle.mor₂ ≫ toDerivedPushforward f Z.arrow =
      toDerivedPushforward f Y.arrow ≫ S.upperTriangle.mor₂ :=
  (toDerivedPushforward_comp_left f S.p Z.arrow).trans
    ((congrArg (fun a : Y.lower ⟶ (pushforward f).obj Z.upper =>
      toDerivedPushforward f (F := Z.upper) a) S.right).trans
        (toDerivedPushforward_comp_right f Y.arrow S.r).symm)

def comparisonTriangle : S.lowerTriangle ⟶ S.upperTriangle where
  hom₁ := toDerivedPushforward f X.arrow
  hom₂ := toDerivedPushforward f Y.arrow
  hom₃ := toDerivedPushforward f Z.arrow
  comm₁ := S.left_square
  comm₂ := S.right_square
  comm₃ := by
    letI : S.lowerTriangle.obj₁.IsLE 0 := inferInstanceAs
      (((DerivedCategory.Plus.singleFunctor (Modules B) 0).obj X.lower).IsLE 0)
    letI : S.upperTriangle.obj₃.IsGE 0 :=
      Functor.isGE_rightDerivedFunctorPlus_obj (pushforward f)
        ((DerivedCategory.Plus.singleFunctor (Modules A) 0).obj Z.upper) 0
    exact complete_comparison S.lower_distinguished S.upper_distinguished _ _ _
      S.left_square S.right_square

theorem shift (q : ℕ) (h : S.Kills (q+1))
    (hy : Function.Surjective (Y.comparison q)) (hz : Function.Bijective (Z.comparison q)) :
    Function.Bijective (X.comparison (q+1)) := by
  let L := (sections B).rightDerivedFunctorPlus
  let I := DerivedCategory.Plus.ι (C := ModuleCat.{u} ((ringCatSheaf B).obj.obj (op ⊤)))
  obtain ⟨h₁,h₂⟩ := S.kills_throughImage (q+1) h
  exact shift_comparison_bijective
    (I.map_distinguished _ (L.map_distinguished _ S.lower_distinguished))
    (I.map_distinguished _ (L.map_distinguished _ S.upper_distinguished))
    (I.mapTriangle.map (L.mapTriangle.map S.comparisonTriangle))
    (q : ℤ) ((q+1 : ℕ) : ℤ) (by simp) h₁ h₂ hy hz

end Extension

end ComparisonPair

end QHD.StacksBridge.HodgeComparison
