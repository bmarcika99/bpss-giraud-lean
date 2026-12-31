import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Abelian.RightDerived

/-! # Scalar multiplication on ordinary derived sections

A natural endomorphism acting by a fixed scalar on all objects after
evaluation acts by that same scalar on every right derived functor.
Use the endomorphism on an injective resolution and then pass to cycles.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {R : Type u} [Ring R]

theorem homology_scalar {A : CochainComplex (ModuleCat.{u} R) ℕ}
    (f : A ⟶ A) (q : ℕ) (c : R) (h : ∀ a, f.f q a = c • a)
    (x : A.homology q) : HomologicalComplex.homologyMap f q x = c • x := by
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ q)).mp inferInstance x
  have hc : HomologicalComplex.cyclesMap f q y = c • y := by
    apply (ModuleCat.mono_iff_injective (A.iCycles q)).mp inferInstance
    exact (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
      (HomologicalComplex.cyclesMap_i f q)) y).trans
      ((h (A.iCycles q y)).trans (map_smul (A.iCycles q).hom c y).symm)
  exact (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
    (HomologicalComplex.homologyπ_naturality f q)) y).trans
    ((congrArg (fun w => A.homologyπ q w) hc).trans (map_smul (A.homologyπ q).hom c y))

theorem rightDerived_scalar {C : Type v} [Category.{w} C] [Abelian C]
    [HasInjectiveResolutions C] (F : C ⥤ ModuleCat.{u} R) [F.Additive]
    (t : 𝟭 C ⟶ 𝟭 C) (c : R) (h : ∀ Y (a : F.obj Y), F.map (t.app Y) a = c • a)
    (X : C) (q : ℕ) (x : (F.rightDerived q).obj X) :
    (F.rightDerived q).map (t.app X) x = c • x := by
  let I := injectiveResolution X
  let g : I.cocomplex ⟶ I.cocomplex :=
    { f := fun i => t.app (I.cocomplex.X i)
      comm' := fun i j _ => (t.naturality (I.cocomplex.d i j)).symm }
  have hw : I.ι.f 0 ≫ g.f 0 = t.app X ≫ I.ι.f 0 := t.naturality (I.ι.f 0)
  let e := I.isoRightDerivedObj F q
  have he := InjectiveResolution.isoRightDerivedObj_hom_naturality (t.app X) I I g hw F q
  have hg := homology_scalar ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map g) q c
    (h (I.cocomplex.X q)) (e.hom x)
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  exact (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp he) x).trans
    (hg.trans (map_smul e.hom.hom c x).symm)

end QHD.StacksBridge.HodgeComparison
