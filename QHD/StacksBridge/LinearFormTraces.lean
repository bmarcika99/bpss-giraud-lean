import QHD.StacksBridge.TraceInterpolation
import StacksFrontier.AlgebraicGeometry.PicardUFD.ProjectiveSpace

/-! # Exact traces of powers of linear forms

A positive power of a linear form generates the twist precisely on
the corresponding projective basic open. Both directions are needed
to identify the inverse image of the ambient generating locus.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.ProjectiveCohomology Stacks.AlgebraicGeometry.ProjTrivialization
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge
open QHD.Numerical OpenCech

attribute [local instance] MvPolynomial.gradedAlgebra ProjectiveSpectrum.isPrime
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}

abbrev formOpen (a : polyGrading K 1 1) : (pLine K).Opens :=
  Proj.basicOpen (polyGrading K 1) a.val

namespace EmbeddedLine

variable (L : EmbeddedLine ρ f) (a : polyGrading K 1 1) (q : ℕ)

def powerSection : Γ(L.push (q : ℤ),⊤) := by
  have hq : a.val ^ q ∈ polyGrading K 1 q := by
    simpa only [mul_one] using pow_toNat_mem (polyGrading K 1) a.property q
  exact (show moduleSections (polyGrading K 1) (twistGrading (polyGrading K 1) (q : ℤ))
      (L.patch ⊤) from
    ⟨fun _ => LocalizedModule.mk (a.val ^ q) 1,
      fun v => ⟨L.patch ⊤,v.property,𝟙 _,0,a.val ^ q,1,by
        change a.val ^ q ∈ integerGrading (polyGrading K 1) (((0 : ℕ) : ℤ) + (q : ℤ))
        rw [Nat.cast_zero,zero_add]
        exact mem_integerGrading_natCast (polyGrading K 1) hq,
        SetLike.one_mem_graded (polyGrading K 1),fun p => p.val.isPrime.one_notMem,
        fun _ => rfl⟩⟩)

abbrev powerOn (U : X.affineOpens) : Γ(L.push (q : ℤ),U.val) :=
  res (L.push (q : ℤ)) le_top (L.powerSection a q)

theorem power_basis (U : X.affineOpens) (h : L.patch U.val ≤ formOpen a) :
    (∀ y : Γ(L.push (q : ℤ),U.val), ∃ c : Γ(X,U.val), y = c • L.powerOn a q U) ∧
    ∀ c : Γ(X,U.val), c • L.powerOn a q U = 0 → c ∈ L.j.ker.ideal U := by
  letI : IsClosedImmersion L.j := L.closed
  let s : moduleSections (polyGrading K 1) (twistGrading (polyGrading K 1) (q : ℤ))
      (L.patch U.val) := L.powerOn a q U
  have hs : s.val = trivializingFun (polyGrading K 1) (q : ℤ) h := by
    funext x
    change (Localization.mk (a.val ^ q) 1 : LocalValue x.val) = _
    unfold trivializingFun
    apply Localization.mk_eq_mk_iff.mpr
    apply Localization.r_of_eq
    simp [show (-(q : ℤ)).toNat = 0 by omega]
  have bij := Stacks.PicardUFD.bijective_smul_trivializingFun
    (polyGrading K 1) a.property (q : ℤ) h s hs
  constructor
  · intro y
    obtain ⟨b,hb⟩ := bij.2 y
    obtain ⟨c,hc⟩ := L.j.app_surjective U.val U.property b
    subst b
    exact ⟨c,hb.symm⟩
  · intro c hc
    rw [L.j.ker_apply,RingHom.mem_ker]
    refine Subtype.ext (funext fun p => HomogeneousLocalization.val_injective _ ?_)
    have hu : IsUnit (L.value (q : ℤ) U.val (L.powerOn a q U) p) := by
      change IsUnit (Localization.mk (a.val ^ q) 1 : LocalValue p.val)
      rw [Localization.mk_one_eq_algebraMap]
      exact IsLocalization.map_units _ (⟨a.val ^ q,
        p.val.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (h p.property) q⟩ :
          p.val.asHomogeneousIdeal.toIdeal.primeCompl)
    have hz : L.value (q : ℤ) U.val (c • L.powerOn a q U) p = 0 := by
      rw [hc]
      rfl
    rw [L.value_smul] at hz
    have heval : L.evaluation c p = 0 :=
      hu.mul_left_inj.mp (hz.trans (zero_mul _).symm)
    exact heval.trans (HomogeneousLocalization.val_zero (𝒜 := polyGrading K 1)
      (x := p.val.asHomogeneousIdeal.toIdeal.primeCompl)).symm

theorem power_detects (hq : 0 < q) (U : X.affineOpens)
    (gen : ∀ y : Γ(L.push (q : ℤ),U.val), ∃ c : Γ(X,U.val), y = c • L.powerOn a q U) :
    L.patch U.val ≤ formOpen a := by
  intro p hp
  let x : L.patch U.val := ⟨p,hp⟩
  have hc : (⨆ k : Fin 2, LineCoordinates.chart K k) = ⊤ :=
    Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top K 1
  have ht : p ∈ (⨆ k : Fin 2, LineCoordinates.chart K k) := hc.ge (Set.mem_univ _)
  obtain ⟨k,hk⟩ := Opens.mem_iSup.mp ht
  let b : polyGrading K 1 1 :=
    ⟨MvPolynomial.X k,Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one K 1 k⟩
  have hu : IsUnit (L.value (q : ℤ) U.val (L.powerOn b q U) x) := by
    change IsUnit (Localization.mk (b.val ^ q) 1 : LocalValue p)
    rw [Localization.mk_one_eq_algebraMap]
    exact IsLocalization.map_units _ (⟨b.val ^ q,
      x.val.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem hk q⟩ :
        x.val.asHomogeneousIdeal.toIdeal.primeCompl)
  obtain ⟨c,he⟩ := gen (L.powerOn b q U)
  rw [he,L.value_smul] at hu
  have ha := isUnit_of_mul_isUnit_right hu
  change IsUnit (Localization.mk (a.val ^ q) 1 : LocalValue p) at ha
  rw [Localization.mk_one_eq_algebraMap,map_pow,isUnit_pow_iff hq.ne'] at ha
  exact (IsLocalization.AtPrime.isUnit_to_map_iff (LocalValue p)
    x.val.asHomogeneousIdeal.toIdeal a.val).mp ha

theorem patch_inside {p : pLine K} (hp : p ∈ formOpen a) :
    ∃ U : X.affineOpens, L.j p ∈ U.val ∧ L.patch U.val ≤ formOpen a := by
  letI : IsClosedImmersion L.j := L.closed
  let C := L.j '' ((formOpen a : Set (pLine K))ᶜ)
  have hc : IsClosed C := L.j.isClosedMap _ (formOpen a).isOpen.isClosed_compl
  let T : X.Opens := ⟨Cᶜ,hc.isOpen_compl⟩
  have hx : L.j p ∈ T := by
    rintro ⟨q,hq,e⟩
    exact hq ((L.j.isClosedEmbedding.injective e).symm ▸ hp)
  obtain ⟨W,hw,hpw,l⟩ := exists_isAffineOpen_mem_and_subset hx
  refine ⟨⟨W,hw⟩,hpw,?_⟩
  intro q hq
  by_contra hn
  exact (l hq) ⟨q,hn,rfl⟩

end EmbeddedLine

namespace OpenCech.CartierTrace

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {B : ICycle ι} {i : ι}

/-- A restriction direction whose local generation detects the whole
specified open on the parametrized line. -/
theorem power_trace [(structureModule X).IsCoherent] (D : CartierConfiguration Y E M)
    (hb : 0 ≤ B) (hd : 0 < -M.irow B i) (a : polyGrading K 1 1) :
    ∃ s : Trace ρ f E B i,
      (∀ p : pLine K, p ∈ formOpen a → BasisNear E B i s ((Y i).j p)) ∧
      ∀ U : X.affineOpens, (∀ y : Γ(onComponent E (structureModule X) B i,U.val),
        ∃ c : Γ(X,U.val), y = c • onPatch s U) → (Y i).patch U.val ≤ formOpen a := by
  let L := Y i
  let F := onComponent E (structureModule X) B i
  let q := (-M.irow B i).toNat
  have hq : (q : ℤ) = -M.irow B i := Int.toNat_of_nonneg hd.le
  have pos : 0 < q := by omega
  have iso : Nonempty (F ≅ L.push (q : ℤ)) := by
    rw [hq]
    simpa only [Pi.zero_apply,zero_sub] using D.ideal_twists B i hb
  obtain ⟨e⟩ := iso
  let t : globalSpace ρ f F := (sectionsIso e ⊤).symm (L.powerSection a q)
  let s : Trace ρ f E B i := (atZero ρ f F).symm t
  have he (U : X.affineOpens) : sectionsIso e U.val (onPatch s U) = L.powerOn a q U := by
    have hz : atZero ρ f F s = t := (atZero ρ f F).apply_symm_apply t
    have ht : sectionsIso e ⊤ t = L.powerSection a q :=
      (sectionsIso e ⊤).apply_symm_apply _
    exact (congrArg (fun w : globalSpace ρ f F => sectionsIso e U.val (res F le_top w))
      hz).trans ((sectionsIso_res e le_top t).trans
        (congrArg (fun w : Γ(L.push (q : ℤ),⊤) => res (L.push (q : ℤ))
          (le_top : U.val ≤ ⊤) w) ht))
  refine ⟨s,?_,?_⟩
  · intro p hp
    obtain ⟨U,hpU,hl⟩ := L.patch_inside a hp
    obtain ⟨gen,ann⟩ := L.power_basis a q U hl
    refine ⟨U,hpU,?_,?_⟩
    · intro y
      obtain ⟨c,hc⟩ := gen (sectionsIso e U.val y)
      refine ⟨c,(sectionsIso e U.val).injective ?_⟩
      rw [map_smul,he,hc]
    · intro c hc
      rw [← D.ideal i]
      apply ann
      have h := congrArg (sectionsIso e U.val) hc
      rw [map_smul,he,map_zero] at h
      exact h
  · intro U gen
    apply L.power_detects a q pos U
    intro y
    obtain ⟨w,rfl⟩ := (sectionsIso e U.val).surjective y
    obtain ⟨c,hc⟩ := gen w
    exact ⟨c,by rw [hc,map_smul,he]⟩

end OpenCech.CartierTrace
end QHD.StacksBridge
