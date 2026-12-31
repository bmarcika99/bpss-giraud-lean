import QHD.StacksBridge.RelativeTangentDefectSupport
import QHD.Deformation.LocalDefect

/-! # Denominators on sections of a point-supported sheaf -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open QHD.StacksBridge.OpenCech QHD.Deformation
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

variable {X Y : Scheme.{u}}

theorem bijective_of_intertwining {M N : Type*} (e : M → N) (he : Function.Bijective e)
    (f : M → M) (g : N → N) (comm : ∀ z, e (f z) = g (e z)) (hg : Function.Bijective g) :
    Function.Bijective f := by
  constructor
  · intro a b h
    apply he.1
    apply hg.1
    rw [← comm,← comm,h]
  · intro b
    obtain ⟨y,hy⟩ := hg.2 (e b)
    obtain ⟨x,hx⟩ := he.2 y
    exact ⟨x,he.1 ((comm x).trans ((congrArg g hx).trans hy))⟩

/-- This also works for a nonreduced scheme structure at the support. -/
theorem pointSupported_denominator (F : Y.Modules) (x : Y) (hx : IsClosed ({x} : Set Y))
    (hs : PointSectionSupport F x) {V : Y.Opens} (r : Γ(Y,V)) (hr : x ∈ Y.basicOpen r) :
    Function.Bijective (fun z : Γ(F,V) => r • z) := by
  let h := Y.basicOpen_le r
  let u := Y.presheaf.map (homOfLE h).op r
  have hu : IsUnit u := Y.toRingedSpace.isUnit_res_basicOpen r
  refine bijective_of_intertwining (res F h)
    ⟨pointSupported_restriction_injective F x hx hs h hr,
      pointSupported_restriction_surjective F x hx hs h⟩ _ _ ?_
    (Localize.unit_action (M := Γ(F,Y.basicOpen r)) hu)
  intro z
  change res F h (r • z) = u • res F h z
  unfold res
  rw [Scheme.Modules.map_smul] <;> rfl

/-- The two multiplicative sets are defined by the actual points of
the geometric fibre square. -/
theorem primeCompl_special (i : Y ⟶ X) [IsClosedImmersion i]
    {U : X.Opens} (hU : IsAffineOpen U) (x : Y) (hx : i x ∈ U) (r : Γ(X,U)) :
    r ∈ (hU.primeIdealOf ⟨i x,hx⟩).asIdeal.primeCompl ↔
      i.app U r ∈ ((hU.preimage i).primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl := by
  change r ∉ (hU.primeIdealOf ⟨i x,hx⟩).asIdeal ↔
    i.app U r ∉ ((hU.preimage i).primeIdealOf ⟨x,hx⟩).asIdeal
  rw [← hU.mem_basicOpen_iff_notMem_primeIdealOf,
    ← (hU.preimage i).mem_basicOpen_iff_notMem_primeIdealOf,← Scheme.preimage_basicOpen]
  rfl

variable {K A B : Type u} [Field K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B]

/-- The scalar restriction here is precisely the one used in surfaceH. -/
def defect_fieldSections (p : Y ⟶ Spec (.of K)) (F : Y.Modules) (V : Y.Opens)
    [Algebra K Γ(Y,V)] (base : OverBase (RingHom.id K) p V)
    {T : Type u} [CommRing T] [Algebra K T] {q : T →ₐ[K] Γ(Y,V)} {t : T}
    {onto : Function.Surjective q} (a : defectModule onto t ≃ₗ[Γ(Y,V)] Γ(F,V)) :
    defectModule onto t ≃ₗ[K] fieldSections (RingHom.id K) p F V where
  toFun := a
  invFun := a.symm
  left_inv := a.symm_apply_apply
  right_inv := a.apply_symm_apply
  map_add' := a.map_add
  map_smul' k z := by
    change a (k • z) = scalars Y V
      (Stacks.Cohomology.FormalFunctions.baseRingHom K p ((RingHom.id K) k)) • a z
    rw [base,← a.map_smul,IsScalarTower.algebraMap_smul]

/-- Both maps are normalized on the same representatives. In particular
the equivalence is induced by restriction followed by localization. -/
theorem pointSupported_liftingQuotient (i : Y ⟶ X) [IsClosedImmersion i]
    (p : Y ⟶ Spec (.of K)) (F : Y.Modules)
    (x : Y) (hx : IsClosed ({x} : Set Y)) (hs : PointSectionSupport F x)
    {U : X.Opens} (hU : IsAffineOpen U) (hu : i x ∈ U)
    [Algebra K Γ(X,U)] [Algebra K Γ(Y,i ⁻¹ᵁ U)]
    [Algebra Γ(X,U) B] [Algebra Γ(Y,i ⁻¹ᵁ U) A]
    [IsScalarTower K Γ(X,U) B] [IsScalarTower K Γ(Y,i ⁻¹ᵁ U) A]
    [IsLocalization.AtPrime B (hU.primeIdealOf ⟨i x,hu⟩).asIdeal]
    [IsLocalization.AtPrime A ((hU.preimage i).primeIdealOf ⟨x,hu⟩).asIdeal]
    [Module.FinitePresentation Γ(X,U) (KaehlerDifferential K Γ(X,U))]
    [Module.FinitePresentation Γ(Y,i ⁻¹ᵁ U) (KaehlerDifferential K Γ(Y,i ⁻¹ᵁ U))]
    (base : OverBase (RingHom.id K) p (i ⁻¹ᵁ U))
    (q : Γ(X,U) →ₐ[K] Γ(Y,i ⁻¹ᵁ U)) (hq : ∀ b, q b = i.app U b)
    {t : Γ(X,U)} (P : SpecialFibre q t) (π : B →ₐ[K] A)
    (sq : ∀ b, π (algebraMap Γ(X,U) B b) = algebraMap Γ(Y,i ⁻¹ᵁ U) A (i.app U b))
    (r : surfaceH p 0 F ≃ₗ[K] fieldSections (RingHom.id K) p F (i ⁻¹ᵁ U))
    (a : defectModule P.onto t ≃ₗ[Γ(Y,i ⁻¹ᵁ U)] Γ(F,i ⁻¹ᵁ U)) :
    SpecialFibre π (algebraMap Γ(X,U) B t) ∧
    ∃ e : surfaceH p 0 F ≃ₗ[K] liftingQuotient π (algebraMap Γ(X,U) B t),
      ∀ d, e (r.symm
        (defect_fieldSections p F (i ⁻¹ᵁ U) base a ((verticalSubmodule P.onto t).mkQ d))) =
        (verticalImage π (algebraMap Γ(X,U) B t)).mkQ
          (Localize.extend K A ((hU.preimage i).primeIdealOf ⟨x,hu⟩).asIdeal.primeCompl d) := by
  let S := ((hU.preimage i).primeIdealOf ⟨x,hu⟩).asIdeal.primeCompl
  let M := (hU.primeIdealOf ⟨i x,hu⟩).asIdeal.primeCompl
  have pre (b) : b ∈ M ↔ q b ∈ S := by rw [hq]; exact primeCompl_special i hU x hu b
  have comm (b) : π (algebraMap Γ(X,U) B b) = algebraMap Γ(Y,i ⁻¹ᵁ U) A (q b) := by
    rw [hq,sq]
  have den (s : S) : Function.Bijective (fun z : defectModule P.onto t => s.val • z) := by
    have hr := ((hU.preimage i).mem_basicOpen_iff_notMem_primeIdealOf ⟨x,hu⟩ s.val).mpr s.property
    exact bijective_of_intertwining a a.bijective _ _ (fun z => a.map_smul s.val z)
      (pointSupported_denominator F x hx hs s.val hr)
  obtain ⟨e,he⟩ := Localize.defect_equiv S M P comm pre den
  let b := defect_fieldSections p F (i ⁻¹ᵁ U) base a
  refine ⟨Localize.specialFibre S M P comm pre,(r.trans b.symm).trans e,?_⟩
  intro d
  change e (b.symm (r (r.symm (b ((verticalSubmodule P.onto t).mkQ d))))) = _
  rw [r.apply_symm_apply,b.symm_apply_apply,he]

end QHD.StacksBridge
