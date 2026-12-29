import QHD.Algebra.AxisDifferentials
import QHD.StacksBridge.AffineDifferentials
import QHD.StacksBridge.DistinctComponents
import QHD.StacksBridge.ResolutionNormality
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Sheaf
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineLocalFree

/-! # Cotangent frames on resolution charts

Every point specializes to an exceptional line. Its two polynomial
charts give basic opens on which the coordinate differentials form a
basis. This construction precedes the use of rank two in the SNC proof.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology
open Stacks.Cohomology.FormalFunctions
open Stacks.AlgebraicGeometry.QuasicoherentBaseChange
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Log CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {X : Scheme.{u}}

/-- Turn a basis on an affine into a trivialization with the prescribed index type. -/
theorem free_on_affine_of_basis (F : X.Modules) [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (b : Module.Basis (Fin 2) Γ(X,U) Γ(F,U)) :
    Nonempty (F.restrict U.ι ≅ SheafOfModules.free.{u} (ULift.{u} (Fin 2))) := by
  classical
  letI : IsAffine (U : Scheme.{u}) := hU
  let ρ := ULift.{u} (Fin 2)
  let c : Module.Basis ρ Γ(X,U) Γ(F,U) := b.reindex Equiv.ulift.symm
  let e : ModuleCat.of Γ(X,U) Γ(F,U) ≅ ModuleCat.of Γ(X,U) (ρ →₀ Γ(X,U)) :=
    c.repr.toModuleIso
  let eFree : F.restrict hU.fromSpec ≅
      SheafOfModules.free (R := (Spec Γ(X,U)).ringCatSheaf) ρ :=
    (Stacks.Modules.tildeIsoRestrictFromSpec F hU).symm ≪≫
      (tilde.functor Γ(X,U)).mapIso e ≪≫ tildeFinsupp ρ
  have hcomp : hU.isoSpec.hom ≫ hU.fromSpec = U.ι := by
    rw [← hU.isoSpec_inv_ι,← Category.assoc,Iso.hom_inv_id,Category.id_comp]
  letI : IsOpenImmersion hU.isoSpec.hom := IsOpenImmersion.of_isIso _
  exact ⟨(Scheme.Modules.restrictFunctorCongr hcomp).symm.app _ ≪≫
    (Scheme.Modules.restrictFunctorComp hU.isoSpec.hom hU.fromSpec).app _ ≪≫
    (Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapIso eFree ≪≫
    (Stacks.Modules.freeRestrictIso hU.isoSpec.hom ρ).symm⟩

/-- Localize the two independent differentials where their span contains
the image of multiplication by the denominator. -/
theorem free_on_basic_of_frame (F : X.Modules) [F.IsQuasicoherent] (U : X.affineOpens)
    {N : Type u} [AddCommGroup N] [Module Γ(X,U.val) N]
    (e : N ≃ₗ[Γ(X,U.val)] Γ(F,U.val)) (g : Γ(X,U.val)) (v : Fin 2 → N)
    (li : LinearIndependent Γ(X,U.val) v)
    (scale : ∀ w, g • w ∈ Submodule.span Γ(X,U.val) (Set.range v)) :
    Nonempty (F.restrict (X.basicOpen g).ι ≅ SheafOfModules.free.{u} (ULift.{u} (Fin 2))) := by
  let W := X.affineBasicOpen (U := U) g
  let h : W.val ≤ U.val := X.basicOpen_le g
  letI := algebraOfLE X h
  letI := moduleOfLE F h
  letI := isScalarTowerOfLE F h
  letI : IsLocalization.Away g Γ(X,W.val) := U.property.isLocalization_basicOpen g
  letI : IsLocalizedModule (Submonoid.powers g) (restrictₗ F h) :=
    isLocalizedModule_restrictₗ F U.property g rfl h
  let i := (restrictₗ F h).comp e.toLinearMap
  letI : IsLocalizedModule (Submonoid.powers g) i :=
    IsLocalizedModule.of_linearEquiv_right (Submonoid.powers g) (restrictₗ F h) e
  obtain ⟨b⟩ := QHD.AxisDifferentials.basis_away (g := g) Γ(X,W.val) i v li scale
  exact free_on_affine_of_basis F W.property b

variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    {f : X ⟶ Spec (.of A)}

/-- Use the same scalar map as the comparison with relative differentials. -/
theorem section_essFiniteType [Algebra.EssFiniteType K A]
    (f : X ⟶ Spec (.of A)) [LocallyOfFiniteType f] (U : X.affineOpens) :
    letI : Algebra K Γ(X,U.val) := sectionAlgebra (algebraMap K A) f U.val
    Algebra.EssFiniteType K Γ(X,U.val) := by
  letI : Algebra K Γ(X,U.val) := sectionAlgebra (algebraMap K A) f U.val
  let ψ := (scalars X U.val).comp (baseRingHom A f)
  letI : Algebra A Γ(X,U.val) := ψ.toAlgebra
  letI : IsScalarTower K A Γ(X,U.val) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have ht : ψ.FiniteType :=
    (f.finiteType_appLE (isAffineOpen_top (Spec (.of A))) U.property le_top).comp
      (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (.of A)).inv.hom
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv).2)
  letI : Algebra.EssFiniteType A Γ(X,U.val) :=
    RingHom.essFiniteType_algebraMap.mp ht.essFiniteType
  exact Algebra.EssFiniteType.comp K A Γ(X,U.val)

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {Y : ι → EmbeddedLine (algebraMap K A) f} {E : ι → X.IdealSheafData} {V : Cover X}
    [IsIntegral X] [IsLocallyNoetherian X] [Algebra.EssFiniteType K A] [IsProper f]

theorem cotangent_near_line {i : ι} (L : EmbeddedLine (algebraMap K A) f)
    (hL : L.j.ker = E i) (U : X.affineOpens)
    (e : Γ(pLine K,L.j ⁻¹ᵁ U.val) ≃+* Polynomial K)
    (hc : ∀ c, e (LineCoordinates.scalar K (L.j ⁻¹ᵁ U.val) c) = Polynomial.C c)
    (l : ComponentEquation E i U) (hs : l.x ≠ 0)
    {x y : X} (sp : x ⤳ y) (hy : y ∈ U.val) (hi : y ∈ (E i).support) :
    ∃ W : X.Opens, x ∈ W ∧ Nonempty
      ((resolutionOver (algebraMap K A) f).relativeDifferentials.restrict W.ι ≅
        SheafOfModules.free.{u} (ULift.{u} (Fin 2))) := by
  let b : U.val := ⟨y,hy⟩
  letI : Nonempty U.val := ⟨b⟩
  letI : IsNoetherianRing Γ(X,U.val) := IsLocallyNoetherian.component_noetherian U
  letI : Algebra K Γ(X,U.val) := sectionAlgebra (algebraMap K A) f U.val
  letI : Algebra.EssFiniteType K Γ(X,U.val) := section_essFiniteType (K := K) f U
  have base : OverBase (algebraMap K A) f U.val :=
    sectionAlgebra_overBase (algebraMap K A) f U.val
  obtain ⟨t,ht⟩ := L.readOn_onto U e Polynomial.X
  let axis : AffineAxis K l.x :=
    { proj := L.polynomialMap U.val base e hc
      kernel z := (L.readOn_kernel hL U e z).trans (l.ideal z)
      z := t
      coord := ht }
  obtain ⟨g,v,hg,li,scale⟩ := axis.frame_near hs
  have hy' : y ∈ X.basicOpen g := by
    apply (U.property.mem_basicOpen_iff_notMem_primeIdealOf b g).mpr
    intro hm
    let q := (U.property.primeIdealOf b).asIdeal
    have hg' : g - 1 ∈ q := (support_iff (E i) U b).mp hi ((l.ideal _).mpr hg)
    apply (U.property.primeIdealOf b).isPrime.one_notMem
    simpa only [sub_sub_cancel] using q.sub_mem hm hg'
  refine ⟨X.basicOpen g,sp.mem_open (X.basicOpen g).isOpen hy',?_⟩
  let F := (resolutionOver (algebraMap K A) f).relativeDifferentials
  letI : F.IsQuasicoherent :=
    Scheme.Hom.isQuasicoherent_relativeDifferentials (resolutionOver (algebraMap K A) f)
  obtain ⟨cmp,_⟩ := Tangent.affine_differentials (algebraMap K A) f base U.property
  exact free_on_basic_of_frame F U cmp g v li scale

/-- Properness extends the exceptional-chart calculation to the entire resolution. -/
theorem TangentCharts.cotangent_rank_two [IsLocalRing A] [(structureModule X).IsCoherent]
    (G : TangentCharts Y E M V) (r : ExceptionalFamily f E) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver (algebraMap K A) f).relativeDifferentials 2 := by
  apply (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).mp
  intro x
  obtain ⟨y,i,sp,hi⟩ := specializes_to_component r x
  rcases covers_point V y with hu | hv
  · rcases cotangent_near_line (Y i) (G.divisors.ideal i) (firstOpen V)
      (G.opens.coordinates i).left (G.opens.coordinates i).left_C (G.onU i)
      (Crossings.equation_ne_zero (U := firstOpen V) G.divisors
        ⟨G.onU,G.opens.in_left⟩ i ((first_centers G).isPrime i))
      sp hu hi with ⟨W, hxW, hW⟩
    exact ⟨W, hxW, hW⟩
  · rcases cotangent_near_line (Y i) (G.divisors.ideal i) (secondOpen V)
      (G.opens.coordinates i).right (G.opens.coordinates i).right_C (G.onV i)
      (Crossings.equation_ne_zero (U := secondOpen V) G.divisors
        ⟨G.onV,G.opens.in_right⟩ i ((second_centers G).isPrime i))
      sp hv hi with ⟨W, hxW, hW⟩
    exact ⟨W, hxW, hW⟩

end QHD.StacksBridge.OpenCech
