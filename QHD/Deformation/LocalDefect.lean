import QHD.Deformation.LocalizeLiftings

/-! # The lifting quotient at the marked prime

The ring maps may be any models of the two local rings. The comparison on
quotients is pinned down on representatives. Invertibility of denominators
on the source quotient will follow from support of the canonical cokernel.
-/

noncomputable section

universe u

namespace QHD.Deformation.Localize

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

theorem unit_action {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {r : R} (h : IsUnit r) : Function.Bijective (fun z : M => r • z) :=
  h.smul_bijective

variable {K C A T B : Type u} [Field K] [CommRing C] [CommRing A] [CommRing T] [CommRing B]
    [Algebra K C] [Algebra K A] [Algebra C A] [IsScalarTower K C A]
    [Algebra K T] [Algebra K B] [Algebra T B] [IsScalarTower K T B]
    (S : Submonoid C) [IsLocalization S A] (U : Submonoid T) [IsLocalization U B]
    {q : T →ₐ[K] C} {π : B →ₐ[K] A} {t : T}
    (P : SpecialFibre q t)
    (sq : ∀ b, π (algebraMap T B b) = algebraMap C A (q b))

include P sq in
theorem specialFibre (pre : ∀ b, b ∈ U ↔ q b ∈ S) :
    SpecialFibre π (algebraMap T B t) := by
  have lift (s : S) : ∃ v : U, q v.val = s.val := by
    obtain ⟨v,hv⟩ := P.onto s.val
    exact ⟨⟨v,(pre v).mpr (hv.symm ▸ s.property)⟩,hv⟩
  refine ⟨?_,?_,?_⟩
  · intro a
    obtain ⟨⟨c,s⟩,hs⟩ := IsLocalization.surj S a
    change a * algebraMap C A s.val = algebraMap C A c at hs
    obtain ⟨b,hb⟩ := P.onto c
    obtain ⟨v,hv⟩ := lift s
    refine ⟨IsLocalization.mk' B b v,(IsLocalization.map_units A s).mul_left_inj.mp ?_⟩
    rw [hs,← hv,← hb,← sq,← sq,← map_mul,IsLocalization.mk'_spec]
  · intro z
    constructor
    · intro hz
      obtain ⟨⟨r,u⟩,hr⟩ := IsLocalization.surj U z
      change z * algebraMap T B u.val = algebraMap T B r at hr
      have h : algebraMap C A (q r) = 0 := by
        rw [← sq,← hr,map_mul,hz,zero_mul]
      obtain ⟨s,hs⟩ := (IsLocalization.map_eq_zero_iff S A _).mp h
      obtain ⟨v,hv⟩ := lift s
      obtain ⟨c,hc⟩ := (P.kernel (v.val*r)).mp (by rw [map_mul,hv,hs])
      refine ⟨IsLocalization.mk' B c (u*v),(IsLocalization.map_units B (u*v)).mul_left_inj.mp ?_⟩
      rw [mul_assoc,IsLocalization.mk'_spec,← map_mul,← hc,map_mul]
      change z * algebraMap T B (u.val * v.val) = _
      rw [map_mul,← mul_assoc,hr,mul_comm]
    · rintro ⟨c,rfl⟩
      rw [map_mul,sq,P.closed,map_zero,zero_mul]
  · intro x y he
    change algebraMap T B t * x = algebraMap T B t * y at he
    obtain ⟨⟨r,u⟩,hr⟩ := IsLocalization.surj U (x-y)
    change (x-y) * algebraMap T B u.val = algebraMap T B r at hr
    have h : algebraMap T B (t*r) = 0 := by
      rw [map_mul,← hr,← mul_assoc,mul_sub,he,sub_self,zero_mul]
    obtain ⟨v,hv⟩ := (IsLocalization.map_eq_zero_iff U B _).mp h
    have hvr : v.val * r = 0 := by
      apply P.regular
      change t * (v.val * r) = t * 0
      rw [mul_left_comm,hv,mul_zero]
    apply sub_eq_zero.mp
    apply (IsLocalization.map_units B u).mul_left_inj.mp
    rw [hr,zero_mul]
    exact (IsLocalization.map_eq_zero_iff U B _).mpr ⟨v,hvr⟩

include P sq in
theorem defect_equiv [Module.FinitePresentation C (KaehlerDifferential K C)]
    [Module.FinitePresentation T (KaehlerDifferential K T)]
    (pre : ∀ b, b ∈ U ↔ q b ∈ S)
    (den : ∀ s : S, Function.Bijective (fun z : defectModule P.onto t => s.val • z)) :
    ∃ e : defectModule P.onto t ≃ₗ[K] liftingQuotient π (algebraMap T B t),
      ∀ d, e ((verticalSubmodule P.onto t).mkQ d) =
        (verticalImage π (algebraMap T B t)).mkQ (extend K A S d) := by
  let L := specialFibre S U P sq pre
  let N := verticalSubmodule P.onto t
  let M := verticalSubmodule L.onto (algebraMap T B t)
  let g := (verticalImage π (algebraMap T B t)).mkQ.comp (extend K A S)
  have kills : verticalImage q t ≤ LinearMap.ker g := by
    intro d hd
    apply LinearMap.mem_ker.mpr
    change (verticalImage π (algebraMap T B t)).mkQ (extend K A S d) = 0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact lift_forward S U P L sq hd
  let f := (verticalImage q t).liftQ g kills
  let m : defectModule P.onto t →ₗ[K] defectModule L.onto (algebraMap T B t) :=
    (defectEquiv L.onto _).symm.toLinearMap.comp (f.comp (defectEquiv P.onto t).toLinearMap)
  have hm (d) : m (N.mkQ d) = M.mkQ (extend K A S d) := rfl
  have ms (c : C) (z : defectModule P.onto t) :
      m (c • z) = algebraMap C A c • m z := by
    obtain ⟨d,rfl⟩ := N.mkQ_surjective z
    rw [← map_smul,hm,hm,extend_smul,map_smul]
  have hi : Function.Injective m := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro z hz
    obtain ⟨d,rfl⟩ := N.mkQ_surjective z
    have h := LinearMap.mem_ker.mp hz
    rw [hm,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at h
    obtain ⟨s,hs⟩ := lift_backward S U P L sq (fun u => (pre u.val).mp u.property) d h
    apply (Submodule.mem_bot K).mpr
    apply (den s).1
    change s.val • N.mkQ d = s.val • (0 : defectModule P.onto t)
    rw [smul_zero,← map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hs
  have ho : Function.Surjective m := by
    intro z
    obtain ⟨d,rfl⟩ := M.mkQ_surjective z
    obtain ⟨e,s,he⟩ := clear_derivation S d
    obtain ⟨w,hw⟩ := (den s).2 (N.mkQ e)
    change s.val • w = N.mkQ e at hw
    refine ⟨w,(unit_action (M := defectModule L.onto _) (IsLocalization.map_units A s)).1 ?_⟩
    change algebraMap C A s.val • m w = algebraMap C A s.val • M.mkQ d
    rw [← ms,hw,hm,he,map_smul]
  exact ⟨(LinearEquiv.ofBijective m ⟨hi,ho⟩).trans (defectEquiv L.onto _),fun _ => rfl⟩

end QHD.Deformation.Localize
