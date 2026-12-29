import QHD.StacksBridge.LinearFormTraces
import QHD.StacksBridge.ResolutionNormality

/-! # The generating locus of a global section

At points on a component it suffices to generate the quotient modulo
its ideal. The determinant trick produces a basic open on which the
given section generates the ambient ideal. The section stays fixed.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open Stacks.ProjectiveCohomology Stacks.Cohomology.FormalFunctions
open Stacks.Algebraization
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge.OpenCech.CartierTrace
open QHD.Numerical QHD.Geometry Forest IntrinsicIntersection

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {B : ICycle ι} {U : X.affineOpens} {i : ι} {F : X.Modules}

def GeneratesOn (F : X.Modules) (z : Γ(F,⊤)) (U : X.affineOpens) : Prop :=
  ∀ y : Γ(F,U.val), ∃ c : Γ(X,U.val), y = c • res F le_top z

def generatingOpen (F : X.Modules) (z : Γ(F,⊤)) : X.Opens :=
  ⨆ U : X.affineOpens, ⨆ _ : GeneratesOn F z U, U.val

theorem mem_generatingOpen (z : Γ(F,⊤)) (x : X) :
    x ∈ generatingOpen F z ↔ ∃ U : X.affineOpens, x ∈ U.val ∧ GeneratesOn F z U := by
  constructor
  · intro hx
    obtain ⟨U,hu⟩ := Opens.mem_iSup.mp hx
    obtain ⟨h,hxU⟩ := Opens.mem_iSup.mp hu
    exact ⟨U,hxU,h⟩
  · rintro ⟨U,hx,h⟩
    exact Opens.mem_iSup.mpr ⟨U,Opens.mem_iSup.mpr ⟨h,hx⟩⟩

abbrev LineIdeal (E : ι → X.IdealSheafData) (B : ICycle ι) :=
  twisted E (structureModule X) B

private theorem after_restrict (z : Γ(LineIdeal E B,⊤)) (a : Γ(X,U.val))
    (hm : ∀ t : Γ(LineIdeal E B,U.val), a • t ∈
      Submodule.span Γ(X,U.val) {res (LineIdeal E B) le_top z})
    {W : X.affineOpens} (l : W.val ≤ U.val)
    (hu : IsUnit ((X.presheaf.map (homOfLE l).op).hom a)) :
    GeneratesOn (LineIdeal E B) z W := by
  let φ : Γ(X,U.val) →+* Γ(X,W.val) := (X.presheaf.map (homOfLE l).op).hom
  have unit : IsUnit (φ a) := hu
  let I := integralCycleIdeal E B
  let L := LineIdeal E B
  let u := res L (le_top : U.val ≤ ⊤) z
  let w := res L (le_top : W.val ≤ ⊤) z
  let x := inRing E B U u
  have hw : inRing E B W w = φ x := by
    have e := app_res (cycleTwistι I (structureModule X)) l u
    unfold u at e
    rw [res_res] at e
    exact e
  have sub : I.ideal W ≤ Ideal.span {φ x} := by
    rw [← I.map_ideal' (U := W) (V := U) (homOfLE l).op]
    change Ideal.map φ (I.ideal U) ≤ _
    apply Ideal.map_le_iff_le_comap.mpr
    intro t ht
    change φ t ∈ Ideal.span {φ x}
    apply (Ideal.unit_mul_mem_iff_mem _ unit).mp
    rw [← map_mul,Ideal.mem_span_singleton]
    apply map_dvd
    have ht' : t ∈ I.ideal U := ht
    rw [← idealModule_obj_affine] at ht'
    let v : Γ(LineIdeal E B,U.val) := ⟨t,ht'⟩
    have hv : inRing E B U v = t := rfl
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (hm v)
    have h := congrArg (inRing E B U) hb
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
    change b * x = a * inRing E B U v at h
    change inRing E B U v = t at hv
    rw [hv] at h
    exact ⟨b,h.symm.trans (mul_comm _ _)⟩
  intro y
  have hy : inRing E B W y ∈ I.ideal W := by
    rw [← idealModule_obj_affine]
    exact y.property
  have h := sub hy
  rw [← hw] at h
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp h
  refine ⟨b,?_⟩
  have inj : Function.Injective (inRing E B W) :=
    inj_app (cycleTwistι I (structureModule X)) W.val
  apply inj
  rw [map_smul]
  exact hb.trans (mul_comm _ _)

theorem generates_smaller (z : Γ(LineIdeal E B,⊤)) (gen : GeneratesOn (LineIdeal E B) z U)
    {W : X.affineOpens} (l : W.val ≤ U.val) : GeneratesOn (LineIdeal E B) z W := by
  refine after_restrict (U := U) (W := W) z 1 ?_ l (by rw [map_one]; exact isUnit_one)
  intro t
  obtain ⟨b,hb⟩ := gen t
  rw [one_smul]
  exact Submodule.mem_span_singleton.mpr ⟨b,hb.symm⟩

private theorem after_inverting (z : Γ(LineIdeal E B,⊤)) (a : Γ(X,U.val))
    (hm : ∀ t : Γ(LineIdeal E B,U.val), a • t ∈
      Submodule.span Γ(X,U.val) {res (LineIdeal E B) le_top z}) :
    GeneratesOn (LineIdeal E B) z (X.affineBasicOpen (U := U) a) := by
  let W := X.affineBasicOpen (U := U) a
  let l : W.val ≤ U.val := X.basicOpen_le a
  let φ : Γ(X,U.val) →+* Γ(X,W.val) := (X.presheaf.map (homOfLE l).op).hom
  letI : Algebra Γ(X,U.val) Γ(X,W.val) := φ.toAlgebra
  letI : IsLocalization.Away a Γ(X,W.val) := U.property.isLocalization_basicOpen a
  exact after_restrict (U := U) z a hm (W := W) l
    (IsLocalization.Away.algebraMap_isUnit (S := Γ(X,W.val)) a)

variable [(structureModule X).IsCoherent]

theorem generate_near [IsLocallyNoetherian X] (z : Γ(LineIdeal E B,⊤))
    {x : X} (hx : x ∈ U.val) (hi : x ∈ (E i).support)
    (gen : ∀ y : Γ(onComponent E (structureModule X) B i,U.val), ∃ b : Γ(X,U.val),
      y = b • branch E (structureModule X) B U i (res (LineIdeal E B) le_top z)) :
    x ∈ generatingOpen (LineIdeal E B) z := by
  let L := LineIdeal E B
  let R := Γ(X,U.val)
  let T := Γ(L,U.val)
  let I := (E i).ideal U
  let s := res L (le_top : U.val ≤ ⊤) z
  let q := branch E (structureModule X) B U i
  let P := Submodule.span R {s}
  letI : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian U
  letI : IsNoetherian R T := isNoetherian_of_injective (inRing E B U)
    (inj_app (cycleTwistι (integralCycleIdeal E B) (structureModule X)) U.val)
  have hle : (⊤ : Submodule R T) ≤ P ⊔ I • (⊤ : Submodule R T) := by
    intro t _
    obtain ⟨b,hb⟩ := gen (q t)
    refine Submodule.mem_sup.mpr ⟨b • s,Submodule.mem_span_singleton.mpr ⟨b,rfl⟩,
      t - b • s,?_,by abel⟩
    change t - b • s ∈ (E i).ideal U • (⊤ : Submodule R T)
    rw [← Forest.branch_kernel E (structureModule X) B U i]
    apply LinearMap.mem_ker.mpr
    change q (t - b • s) = 0
    change q t = b • q s at hb
    rw [map_sub,map_smul,hb,sub_self]
  obtain ⟨a,ha,hm⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := I) (N := P) (N' := ⊤) (P := ⊤)
    (IsNoetherian.noetherian (⊤ : Submodule R T)) le_rfl hle
  apply (mem_generatingOpen z x).mpr
  refine ⟨X.affineBasicOpen (U := U) a,?_,after_inverting (U := U) z a
    (fun t => hm (Submodule.smul_mem_pointwise_smul t a ⊤ Submodule.mem_top))⟩
  let p := U.property.primeIdealOf ⟨x,hx⟩
  apply (U.property.mem_basicOpen_iff_notMem_primeIdealOf ⟨x,hx⟩ a).mpr
  intro h
  have hs : a - 1 ∈ p.asIdeal := (CodimOne.support_iff (E i) U ⟨x,hx⟩).mp hi ha
  exact p.isPrime.one_notMem (by simpa only [sub_sub_cancel] using p.asIdeal.sub_mem h hs)

theorem generate_quotient (z : Γ(LineIdeal E B,⊤)) (gen : GeneratesOn (LineIdeal E B) z U)
    (y : Γ(onComponent E (structureModule X) B i,U.val)) :
    ∃ c : Γ(X,U.val), y = c • branch E (structureModule X) B U i
      (res (LineIdeal E B) le_top z) := by
  obtain ⟨w,rfl⟩ := πD_onto E (structureModule X) B (basisCycle i) U y
  obtain ⟨c,hc⟩ := gen w
  exact ⟨c,by rw [hc,Scheme.Modules.Hom.app_smul] <;> rfl⟩

/-- Scalar changes are by units even when the structure map has a kernel. -/
theorem generate_scaled (s : Trace ρ f E B i) (z : fieldH ρ f 0 (LineIdeal E B))
    {c : K} (hc : c ≠ 0)
    (h : restriction ρ f E (structureModule X) B (basisCycle i) z = c • s)
    (U : X.affineOpens) (y : Γ(onComponent E (structureModule X) B i,U.val)) :
    (∃ b : Γ(X,U.val), y = b • onPatch s U) ↔
      ∃ b : Γ(X,U.val), y = b • branch E (structureModule X) B U i
        (res (LineIdeal E B) le_top (atZero ρ f (LineIdeal E B) z)) := by
  let σ : K →+* Γ(X,U.val) := (scalars X U.val).comp ((baseRingHom A f).comp ρ)
  let q := branch E (structureModule X) B U i
  let w := res (LineIdeal E B) (le_top : U.val ≤ ⊤) (atZero ρ f (LineIdeal E B) z)
  have e : q w = σ c • onPatch s U := by
    have a := atOpen_map ρ f U.val (πD E (structureModule X) B (basisCycle i)) z
    change atOpen ρ f _ U.val (restriction ρ f E (structureModule X) B (basisCycle i) z) = q w at a
    rw [h,map_smul] at a
    exact a.symm
  change _ ↔ ∃ b : Γ(X,U.val), y = b • q w
  rw [e]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b * σ (c⁻¹),?_⟩
    rw [mul_smul,← mul_smul (σ (c⁻¹)),← map_mul,inv_mul_cancel₀ hc,map_one,one_smul,hb]
  · rintro ⟨b,hb⟩
    exact ⟨b * σ c,by rw [mul_smul,hb]⟩

/-- The linear forms can be chosen independently, subject only to
nonvanishing at the common points. -/
theorem prescribed_traces [IsLocallyNoetherian X] [IsLocalRing A]
    [IsNoetherianRing A] [IsProper f] [Nonempty ι]
    (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) (conn : M.CutConnected) (rat : M.RationalNumerical)
    (hb : 0 ≤ B) (hd : ∀ i, 0 < -M.irow B i)
    (ht : ∀ i, M.irow (B + uniformCycle ι 1) i ≤ 0)
    (a : ι → polyGrading K 1 1)
    (good : ∀ i (p : pLine K), (Y i).j p ∈ crossingLocus E → p ∈ formOpen (a i)) :
    ∃ z : Γ(LineIdeal E B,⊤), ∀ i, (Y i).j ⁻¹ᵁ generatingOpen (LineIdeal E B) z =
      formOpen (a i) := by
  choose s hs detect using fun i => power_trace D hb (hd i) (a i)
  have h (i j : ι) (e : M.Adjacent i j) (x : X) (hi : x ∈ (E i).support)
      (hj : x ∈ (E j).support) : BasisNear E B i (s i) x := by
    have hx : x ∈ crossingLocus E := ⟨i,j,e.1,hi,hj⟩
    change x ∈ ((E i).support : Set X) at hi
    rw [D.support_range i] at hi
    obtain ⟨p,rfl⟩ := hi
    exact hs i p (good i p hx)
  obtain ⟨w,c,hc,hw⟩ := interpolate r D neg conn rat hb
    (fun i => by have := hd i; omega) ht s h
  let z : Γ(LineIdeal E B,⊤) := atZero ρ f (LineIdeal E B) w
  refine ⟨z,fun i => ?_⟩
  ext p
  change (Y i).j p ∈ generatingOpen (LineIdeal E B) z ↔ _
  constructor
  · intro hp
    obtain ⟨U,hu,gen⟩ := (mem_generatingOpen z _).mp hp
    exact detect i U (fun y => (generate_scaled (s i) w (hc i) (hw i) U y).mpr
      (generate_quotient z gen y)) hu
  · intro hp
    obtain ⟨U,hu,gen,_⟩ := hs i p hp
    have hi : (Y i).j p ∈ ((E i).support : Set X) := by
      rw [D.support_range i]
      exact ⟨p,rfl⟩
    exact generate_near z hu hi (fun y =>
      (generate_scaled (s i) w (hc i) (hw i) U y).mp (gen y))

end QHD.StacksBridge.OpenCech.CartierTrace
