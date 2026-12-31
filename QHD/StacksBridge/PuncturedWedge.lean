import QHD.Algebra.WedgeFactors
import QHD.StacksBridge.ExceptionalFamilyFromResolution
import QHD.StacksBridge.GenericCoordinates
import QHD.StacksBridge.InverseVolumes

/-! # The zero ideal of the pulled-back wedge on an affine chart

Use the isomorphism over the punctured spectrum to write each section
near a point off the exceptional locus as a fraction from the base.
Integrality gives the cleared equality on the entire affine.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge.OpenCech.Wedge
open QHD.Numerical QHD.Log QHD.WedgeFactors CodimOne
open QHD.Log.Volume

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {X Y : Scheme.{u}} {U W : X.Opens}

/-- A stalk over the open where a morphism restricts to an isomorphism. -/
theorem stalk_iso (f : X ⟶ Y) (V : Y.Opens) (e : IsIso (f ∣_ V))
    (x : X) (hx : f x ∈ V) : IsIso (f.stalkMap x) := by
  let L := f ⁻¹ᵁ V
  let z : L.toScheme := ⟨x,hx⟩
  letI : IsIso (f ∣_ V) := e
  have ho : IsOpenImmersion (L.ι ≫ f) := by
    change IsOpenImmersion ((f ⁻¹ᵁ V).ι ≫ f)
    rw [← morphismRestrict_ι]
    infer_instance
  letI : IsOpenImmersion (L.ι ≫ f) := ho
  have h : IsIso ((L.ι ≫ f).stalkMap z) := inferInstance
  rw [Scheme.Hom.stalkMap_comp] at h
  exact (isIso_comp_right_iff _ (L.ι.stalkMap z)).mp h

theorem affine_fraction [IsAffine Y] (y : Y) (t : Y.presheaf.stalk y) :
    ∃ a b : Γ(Y,⊤), IsUnit (Y.presheaf.germ ⊤ y trivial b) ∧
      t * Y.presheaf.germ ⊤ y trivial b = Y.presheaf.germ ⊤ y trivial a := by
  let z : (⊤ : Y.Opens) := ⟨y,trivial⟩
  let p := ((isAffineOpen_top Y).primeIdealOf z).asIdeal
  letI := Y.presheaf.algebra_section_stalk z
  letI := (isAffineOpen_top Y).isLocalization_stalk z
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj p.primeCompl (t : Y.presheaf.stalk z.val)
  refine ⟨a,b.val,?_,he⟩
  exact (Y.mem_basicOpen' b.val z).mp
    (((isAffineOpen_top Y).mem_basicOpen_iff_notMem_primeIdealOf z b.val).mpr b.property)

variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    {f : X ⟶ Spec (.of A)}

/-- The ring map on sections with its given coefficient algebra. -/
def baseSection (f : X ⟶ Spec (.of A)) (U : X.Opens) :
    letI := sectionAlgebra (algebraMap K A) f U
    A →ₐ[K] Γ(X,U) :=
  letI := sectionAlgebra (algebraMap K A) f U
  { toRingHom := (scalars X U).comp (baseRingHom A f)
    commutes' := fun _ => rfl }

theorem pull_res (f : X ⟶ Spec (.of A)) (l : W ≤ U) (x : A) :
    X.presheaf.map (homOfLE l).op (baseSection (K := K) f U x) = baseSection (K := K) f W x := by
  change X.presheaf.map (homOfLE l).op
    (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (baseRingHom A f x)) = _
  rw [← CommRingCat.comp_apply,← Functor.map_comp] <;> rfl

theorem pull_germ (f : X ⟶ Spec (.of A)) (z : U) (x : A) :
    X.presheaf.germ U z.val z.property (baseSection (K := K) f U x) =
      f.stalkMap z.val ((Spec (.of A)).presheaf.germ ⊤ (f z.val) trivial
        ((Scheme.ΓSpecIso (.of A)).inv x)) := by
  rw [Scheme.Hom.germ_stalkMap_apply]
  exact X.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) z.val z.property
    (baseRingHom A f x)

variable [IsIntegral X] [IsLocalRing A]

theorem fractions (iso : IsIso (f ∣_ puncturedSpectrum A)) (hu : IsAffineOpen U)
    (z : U) (hz : f z.val ≠ IsLocalRing.closedPoint A) :
    letI := sectionAlgebra (algebraMap K A) f U
    FractionsAt (baseSection (K := K) f U) (hu.primeIdealOf z).asIdeal := by
  letI := sectionAlgebra (algebraMap K A) f U
  intro r
  have mem : f z.val ∈ puncturedSpectrum A := by
    let q : PrimeSpectrum A := f z.val
    have hq : q ≠ IsLocalRing.closedPoint A := hz
    change q ∉ ({IsLocalRing.closedPoint A} : Set (PrimeSpectrum A))
    exact fun hm => hq (Set.mem_singleton_iff.mp hm)
  letI : IsIso (f.stalkMap z.val) := stalk_iso f (puncturedSpectrum A) iso z.val mem
  let σ := f.stalkMap z.val
  obtain ⟨t,ht⟩ := (ConcreteCategory.bijective_of_isIso σ).surjective
    (X.presheaf.germ U z.val z.property r)
  obtain ⟨a,b,hb,e⟩ := affine_fraction (Y := Spec (.of A)) (f z.val) t
  have onto := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv).surjective
  obtain ⟨a,rfl⟩ := onto a
  obtain ⟨b,rfl⟩ := onto b
  refine ⟨a,b,?_,?_⟩
  · rw [← hu.mem_basicOpen_iff_notMem_primeIdealOf,X.mem_basicOpen',pull_germ]
    exact hb.map σ.hom
  · apply germ_injective_of_isIntegral X z.val z.property
    refine ((X.presheaf.germ U z.val z.property).hom.map_mul _ _).trans ?_
    change X.presheaf.germ U z.val z.property r *
      X.presheaf.germ U z.val z.property (baseSection (K := K) f U b) =
      X.presheaf.germ U z.val z.property (baseSection (K := K) f U a)
    rw [pull_germ,pull_germ,← ht]
    exact (σ.hom.map_mul _ _).symm.trans (congrArg σ.hom e)

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {E : ι → X.IdealSheafData}
    {M : Intersection ι} {C : ι → EmbeddedLine (algebraMap K A) f}
    {V : Cover X} {P : X.affineOpens}

theorem fractions_away (r : ExceptionalFamily f E) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (G : ∀ i, ComponentEquation E i P) (p : Ideal Γ(X,P.val)) (hp : p.IsPrime)
    (off : (∏ i, (G i).x) ∉ p) :
    letI := sectionAlgebra (algebraMap K A) f P.val
    FractionsAt (baseSection (K := K) f P.val) p := by
  letI := sectionAlgebra (algebraMap K A) f P.val
  obtain ⟨z,hz⟩ := point_of_prime P.property ⟨p,hp⟩
  have ep : (P.property.primeIdealOf z).asIdeal = p := congrArg PrimeSpectrum.asIdeal hz
  rw [← ep]
  apply fractions iso P.property z
  intro h
  have hs : z.val ∈ ((∏ i, E i).support : Set X) := by rw [r.support]; exact h
  rw [support_product_eq_iUnion E] at hs
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hs
  apply off
  rw [← ep]
  exact ((support_iff (E i) P z).mp hi) (((G i).ideal _).mpr
    (Finset.dvd_prod_of_mem (fun j => (G j).x) (Finset.mem_univ i)))

variable {J : X.Modules}

abbrev line (K : Type u) [Field K] [Algebra K A] (f : X ⟶ Spec (.of A)) :=
  canonicalTwo (resolutionOver (algebraMap K A) f)

/-- Contraction by the pulled-back wedge, on any open. -/
def contraction (a : InvertibleLine (line K f))
    (e : Reduced.tensor J (line K f) ≅ structureModule X) (x y : A) (U : X.Opens) :
    Γ(J,U) →ₗ[Γ(X,U)] Γ(X,U) where
  toFun s := Pluri.evaluate a e U s (baseSection (K := K) f U x) (baseSection (K := K) f U y)
  map_add' s t := by unfold Pluri.evaluate; rw [map_add,LinearMap.add_apply] <;> rfl
  map_smul' c s := by unfold Pluri.evaluate; rw [map_smul,LinearMap.smul_apply] <;> rfl

theorem contraction_res (a : InvertibleLine (line K f))
    (e : Reduced.tensor J (line K f) ≅ structureModule X) (x y : A)
    (l : W ≤ U) (s : Γ(J,U)) :
    contraction a e x y W (res J l s) =
      X.presheaf.map (homOfLE l).op (contraction a e x y U s) := by
  have h := LinePairing.pair_res a e l s
    (CanonicalWedge.test (resolutionOver (algebraMap K A) f) U
      (baseSection (K := K) f U x) (baseSection (K := K) f U y))
  rw [CanonicalWedge.test_res, pull_res, pull_res] at h
  exact h

variable [CharZero K] [IsProper f] [IsLocallyNoetherian X] [(structureModule X).IsCoherent]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver (algebraMap K A) f).relativeDifferentials 2]

/-- Every affine containing the common chart with its component centres
has a cycle describing the actual image of the contraction. -/
theorem chart_image {D : TangentCharts C E M V} (snc : D.transverse)
    (r : ExceptionalFamily f E) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (a : InvertibleLine (line K f)) (e : Reduced.tensor J (line K f) ≅ structureModule X)
    {x y : A} (gen : Submodule.span A
      ({KaehlerDifferential.D K A x,KaehlerDifferential.D K A y} :
        Set (KaehlerDifferential K A)) = ⊤)
    [Nonempty P.val] (cent : Centers E (center D) P)
    (l : V.over ≤ P.val) (G : ∀ i, ComponentEquation E i P) :
    Function.Injective (contraction a e x y P.val) ∧
      ∃ T : ICycle ι, 0 ≤ T ∧ ∀ z, (∃ s, contraction a e x y P.val s = z) ↔
        z ∈ (integralCycleIdeal E T).ideal P := by
  let ρ := algebraMap K A
  letI : Algebra K X.functionField := fieldAlgebra ρ f
  have h := fieldAlgebra_coefficients ρ f
  obtain ⟨c⟩ := Pluri.generic_coordinates h P
  let R := Γ(X,P.val)
  letI : Algebra K R := sectionAlgebra ρ f P.val
  have base : OverBase ρ f P.val := sectionAlgebra_overBase ρ f P.val
  obtain ⟨hf,hp⟩ := Tangent.finite_projective ρ f base P.property
  letI : Module.Finite R (KaehlerDifferential K R) := hf
  letI : Module.Projective R (KaehlerDifferential K R) := hp
  letI := Pluri.qc a
  letI := Pluri.qc (Pluri.unit_inv X)
  letI := Tangent.cotangent_qc (resolutionOver ρ f)
  obtain ⟨w,hw⟩ := CanonicalWedge.affine ρ f base P.property
  let m := LinePairing.affine a e P.property
  let b : Γ(J,P.val) ≃ₗ[R] Bivectors K R :=
    m.trans (LinearEquiv.arrowCongr w.symm (LinearEquiv.refl R R))
  let φ := baseSection (K := K) f P.val
  let q := QHD.Log.Pluri.atForm (differentials K (φ x) (φ y))
  have eval (s : Γ(J,P.val)) : q (b s) = contraction a e x y P.val s := by
    change LinePairing.pair a e P.val s (w (differentials K (φ x) (φ y))) = _
    rw [hw] <;> rfl
  have nz (i : ι) : (G i).x ≠ 0 := by
    obtain ⟨_,_,u,_,_,hu⟩ := equation_ratios D h l G i i
    intro hz
    apply parameter_ne D snc i
    rw [hu,hz,map_zero,mul_zero]
  have prime (i : ι) (s t : R) (hd : (G i).x ∣ s * t) : (G i).x ∣ s ∨ (G i).x ∣ t :=
    ((cent.isPrime i).mem_or_mem (((G i).ideal _).mpr hd)).imp
      ((G i).ideal s).mp ((G i).ideal t).mp
  have sc : ∀ k, generic X P.val (algebraMap K R k) = algebraMap K X.functionField k :=
    constants h P.val
  obtain ⟨inj,T,ht,he⟩ := affine_factors (j := generic X P.val)
    (generic_fraction P.property) sc c φ gen (fun i => (G i).x) nz prime
    (fractions_away (K := K) r iso G)
  refine ⟨fun s t eq => b.injective (inj ((eval s).trans (eq.trans (eval t).symm))),
    T,ht,?_⟩
  intro z
  rw [Pluri.principal G T ht,Ideal.mem_span_singleton]
  change _ ↔ equationProduct (fun i => (G i).x) T ∣ z
  rw [← he z]
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨b s,eval s⟩
  · rintro ⟨t,et⟩
    exact ⟨b.symm t,(eval (b.symm t)).symm.trans ((congrArg q (b.apply_symm_apply t)).trans et)⟩

end QHD.StacksBridge.OpenCech.Wedge
