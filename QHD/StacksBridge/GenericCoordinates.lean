import QHD.StacksBridge.DivisorialGerms
import QHD.StacksBridge.SurfaceDifferentials

/-! # Exact generic coordinates from the rank of the cotangent sheaf

Base change of affine differentials to the fraction field preserves
rank two. The spanning set of all exact differentials contains a basis.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech.Pluri
open QHD.Numerical QHD.Geometry QHD.Log
open CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {V : Cover X} {U W : X.affineOpens} {F G L J : X.Modules}

theorem coordinates_of_rank {H : Type u} [Field H] [Algebra K H]
    (hd : Module.finrank H (KaehlerDifferential K H) = 2) :
    Nonempty (Coordinates K H) := by
  classical
  let d := KaehlerDifferential.D K H
  letI : FiniteDimensional H (KaehlerDifferential K H) :=
    Module.finite_of_finrank_pos (by rw [hd]; decide)
  have span : ⊤ ≤ Submodule.span H (Set.range d) :=
    (KaehlerDifferential.span_range_derivation K H).ge
  let b := Module.Basis.ofSpan span
  letI := FiniteDimensional.fintypeBasisIndex b
  let e := Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis b).symm.trans hd)
  let c := b.reindex e
  have pre (i : Fin 2) : ∃ t : H, d t = c i := by
    have hi : c i ∈ Set.range b := ⟨e.symm i,(b.reindex_apply e i).symm⟩
    exact Module.Basis.ofSpan_subset span hi
  obtain ⟨x,hx⟩ := pre 0
  obtain ⟨y,hy⟩ := pre 1
  let p : (Fin 2 → H) ≃ₗ[H] H × H := {
    toFun f := (f 0,f 1)
    invFun z := ![z.1,z.2]
    left_inv := by intro f; funext i; fin_cases i <;> rfl
    right_inv := by rintro ⟨a,b⟩; rfl
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  refine ⟨⟨x,y,c.equivFun.trans p,?_,?_⟩⟩
  · change (c.equivFun (d x) 0,c.equivFun (d x) 1) = _
    rw [hx]
    simp
  · change (c.equivFun (d y) 0,c.equivFun (d y) 1) = _
    rw [hy]
    simp

theorem coordinates_of_fraction {R H : Type u} [CommRing R] [IsDomain R]
    [Field H] [Algebra K R] [Algebra K H] [Module.Finite R (KaehlerDifferential K R)]
    [Module.Projective R (KaehlerDifferential K R)] (j : R →+* H)
    (fr : letI := j.toAlgebra; IsFractionRing R H)
    (base : ∀ k, j (algebraMap K R k) = algebraMap K H k)
    (rk : ∀ p : PrimeSpectrum R, Module.rankAtStalk (KaehlerDifferential K R) p = 2) :
    Nonempty (Coordinates K H) := by
  letI : Algebra R H := j.toAlgebra
  letI : IsFractionRing R H := fr
  letI : IsScalarTower K R H := IsScalarTower.of_algebraMap_eq fun k => (base k).symm
  letI : Algebra.FormallyEtale R H :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := H) (nonZeroDivisors R)
  let p : PrimeSpectrum H := ⟨⊥,inferInstance⟩
  apply coordinates_of_rank
  calc
    _ = Module.rankAtStalk (KaehlerDifferential K H) p :=
      (congrFun (Module.rankAtStalk_eq_finrank_of_free
        (R := H) (M := KaehlerDifferential K H)) p).symm
    _ = Module.rankAtStalk (KaehlerDifferential K R) (p.comap (algebraMap R H)) :=
      Module.rankAtStalk_isBaseChange (KaehlerDifferential.isBaseChange_of_formallyEtale K R H) p
    _ = 2 := rk _

theorem generic_coordinates [IsIntegral X] [Algebra K X.functionField]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver ρ f).relativeDifferentials 2]
    (h : Coefficients ρ f) (U : X.affineOpens) [Nonempty U.val] :
    Nonempty (Coordinates K X.functionField) := by
  letI : Algebra K Γ(X,U.val) := sectionAlgebra ρ f U.val
  have base : OverBase ρ f U.val := sectionAlgebra_overBase ρ f U.val
  obtain ⟨hf,hp⟩ := Tangent.finite_projective ρ f base U.property
  letI : Module.Finite Γ(X,U.val) (KaehlerDifferential K Γ(X,U.val)) := hf
  letI : Module.Projective Γ(X,U.val) (KaehlerDifferential K Γ(X,U.val)) := hp
  letI := Tangent.cotangent_qc (resolutionOver ρ f)
  obtain ⟨e,_⟩ := Tangent.affine_differentials ρ f base U.property
  refine coordinates_of_fraction (generic X U.val) (generic_fraction U.property)
    (constants h U.val) ?_
  intro p
  exact (congrFun (Module.rankAtStalk_eq_of_equiv e) p).trans
    (SheafOfModules.rankAtStalk_sections (resolutionOver ρ f).relativeDifferentials 2 U p)

end QHD.StacksBridge.OpenCech.Pluri
