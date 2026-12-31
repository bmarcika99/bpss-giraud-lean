import QHD.Deformation.LocalizedCoordinates
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import StacksFrontier.RingTheory.Kaehler.JacobiZariski

/-! # Smoothness over a polynomial parameter implies the coordinate cover

The only non-elementary input on the left of the cotangent sequence
is Stacks 04B2. The relative differential module is free of rank two
at a smooth point; the two generators can be chosen among the exact
differentials of elements of the original ring, before localization.
-/

noncomputable section

open scoped TensorProduct

namespace QHD.Deformation

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

section LocalLinearAlgebra

variable {C I : Type*} [CommRing C] [IsLocalRing C]

private theorem unit_in_spanning_family (d : I → C × C)
    (hs : Submodule.span C (Set.range d) = ⊤)
    (l : (C × C) →ₗ[C] C) (x : C × C) (hx : IsUnit (l x)) :
    ∃ i, IsUnit (l (d i)) := by
  by_contra! h
  have hle : Submodule.span C (Set.range d) ≤
      (show Submodule C C from IsLocalRing.maximalIdeal C).comap l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (IsLocalRing.mem_maximalIdeal _).mpr (h i)
  have hm : l x ∈ IsLocalRing.maximalIdeal C := hle (by rw [hs]; trivial)
  exact (IsLocalRing.mem_maximalIdeal _).mp hm hx

private theorem unit_minor (d : I → C × C)
    (hs : Submodule.span C (Set.range d) = ⊤) :
    ∃ i j, IsUnit ((d i).1 * (d j).2 - (d i).2 * (d j).1) := by
  obtain ⟨i,hi⟩ := unit_in_spanning_family d hs (LinearMap.fst C C C) (1,0) (by simp)
  let l := (d i).1 • LinearMap.snd C C C - (d i).2 • LinearMap.fst C C C
  have hl : IsUnit (l (0,1)) := by simpa [l,smul_eq_mul] using hi
  obtain ⟨j,hj⟩ := unit_in_spanning_family d hs l (0,1) hl
  exact ⟨i,j,by simpa [l,smul_eq_mul] using hj⟩

private def pairCombination (a b : C × C) : (C × C) →ₗ[C] (C × C) where
  toFun x := x.1 • a + x.2 • b
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' c x := by
    change (c*x.1) • a + (c*x.2) • b = c • (x.1 • a + x.2 • b)
    simp only [mul_smul,smul_add]

private theorem pairCombination_bijective (a b : C × C)
    (h : IsUnit (a.1*b.2-a.2*b.1)) : Function.Bijective (pairCombination a b) := by
  obtain ⟨u,hu⟩ := h
  let r : C := ↑u⁻¹
  have hr : r * (a.1*b.2-a.2*b.1) = 1 := by rw [← hu]; simp [r]
  let g : C × C → C × C := fun x =>
    (r*(b.2*x.1-b.1*x.2),r*(a.1*x.2-a.2*x.1))
  have left : Function.LeftInverse g (pairCombination a b) := by
    intro x
    apply Prod.ext
    · change r * (b.2*(x.1*a.1+x.2*b.1)-b.1*(x.1*a.2+x.2*b.2)) = x.1
      calc
        _ = (r*(a.1*b.2-a.2*b.1))*x.1 := by ring
        _ = _ := by rw [hr,one_mul]
    · change r * (a.1*(x.1*a.2+x.2*b.2)-a.2*(x.1*a.1+x.2*b.1)) = x.2
      calc
        _ = (r*(a.1*b.2-a.2*b.1))*x.2 := by ring
        _ = _ := by rw [hr,one_mul]
  have right : Function.RightInverse g (pairCombination a b) := by
    intro x
    apply Prod.ext
    · change r*(b.2*x.1-b.1*x.2)*a.1+r*(a.1*x.2-a.2*x.1)*b.1 = x.1
      calc
        _ = (r*(a.1*b.2-a.2*b.1))*x.1 := by ring
        _ = _ := by rw [hr,one_mul]
    · change r*(b.2*x.1-b.1*x.2)*a.2+r*(a.1*x.2-a.2*x.1)*b.2 = x.2
      calc
        _ = (r*(a.1*b.2-a.2*b.1))*x.2 := by ring
        _ = _ := by rw [hr,one_mul]
  exact ⟨left.injective,right.surjective⟩

end LocalLinearAlgebra

section CotangentSequence

variable {K C : Type*} [Field K] [CommRing C]
    [Algebra K C] [Algebra (Polynomial K) C] [IsScalarTower K (Polynomial K) C]

local notation "R" => Polynomial K
local notation "tC" => algebraMap R C Polynomial.X
local notation "dtC" => KaehlerDifferential.D K C tC

/-- The parameter generates the kernel of the cotangent map, and its
multiplication map is injective, not merely nonzero. This also applies
to non-domain smooth rings. -/
theorem parameter_cotangent_exact [Algebra.FormallySmooth R C] :
    (∀ c : C, c • dtC = 0 → c = 0) ∧
    (∀ w : KaehlerDifferential K C,
      KaehlerDifferential.map K R C C w = 0 ↔ ∃ c : C, w = c • dtC) := by
  let e : C ⊗[R] KaehlerDifferential K R ≃ₗ[R] C :=
    (TensorProduct.congr (LinearEquiv.refl R C) (KaehlerDifferential.polynomialEquiv K)).trans
      (TensorProduct.rid R C)
  have he (c : C) : e (c ⊗ₜ[R] KaehlerDifferential.D K R Polynomial.X) = c := by
    simp [e]
  let j := KaehlerDifferential.mapBaseChange K R C
  have hj : Function.Injective j := KaehlerDifferential.mapBaseChange_injective K R C
  have hparam (c : C) : j (c ⊗ₜ[R] KaehlerDifferential.D K R Polynomial.X) = c • dtC := by
    simp [j,KaehlerDifferential.map_D]
  constructor
  · intro c hc
    have hz : (c ⊗ₜ[R] KaehlerDifferential.D K R Polynomial.X) = 0 := by
      apply hj
      rw [hparam,hc,map_zero]
    rw [← he c,hz,map_zero]
  · intro w
    constructor
    · intro hw
      obtain ⟨z,hz⟩ := (KaehlerDifferential.exact_mapBaseChange_map K R C w).mp hw
      have hz' : e z ⊗ₜ[R] KaehlerDifferential.D K R Polynomial.X = z :=
        e.injective (he (e z))
      exact ⟨e z,by rw [← hparam,hz',hz]⟩
    · rintro ⟨c,rfl⟩
      rw [← hparam]
      exact (KaehlerDifferential.exact_mapBaseChange_map K R C _).mpr ⟨_,rfl⟩

/-- Lifts of any two relative basis elements, together with the parameter
differential, are a basis of the absolute cotangent module. -/
theorem chart_of_relative_basis [Algebra.FormallySmooth R C] {u v : C}
    (h : Function.Bijective (fun x : C × C =>
      x.1 • KaehlerDifferential.D R C u + x.2 • KaehlerDifferential.D R C v)) :
    Function.Bijective (chartMap K tC u v) := by
  obtain ⟨hreg,hker⟩ := parameter_cotangent_exact (K := K) (C := C)
  let q := KaehlerDifferential.map K R C C
  let f := chartMap K tC u v
  have hdt : q dtC = 0 := (hker dtC).mpr ⟨1,by simp⟩
  have hq (x : C × C × C) : q (f x) =
      x.1 • KaehlerDifferential.D R C u + x.2.1 • KaehlerDifferential.D R C v := by
    change q (x.1 • KaehlerDifferential.D K C u + x.2.1 • KaehlerDifferential.D K C v +
      x.2.2 • dtC) = _
    rw [map_add,map_add,map_smul,map_smul,map_smul,hdt,smul_zero,add_zero]
    simp [q,KaehlerDifferential.map_D]
  constructor
  · intro x y he
    have hxy : (x.1,x.2.1) = (y.1,y.2.1) := h.1 (by
      change x.1 • KaehlerDifferential.D R C u + x.2.1 • KaehlerDifferential.D R C v =
        y.1 • KaehlerDifferential.D R C u + y.2.1 • KaehlerDifferential.D R C v
      change f x = f y at he
      exact (hq x).symm.trans ((congrArg (fun w : KaehlerDifferential K C => q w) he).trans (hq y)))
    have h1 : x.1 = y.1 := congrArg (fun z : C × C => z.1) hxy
    have h2 : x.2.1 = y.2.1 := congrArg (fun z : C × C => z.2) hxy
    have h3 : x.2.2 = y.2.2 := by
      apply sub_eq_zero.mp
      apply hreg
      have eq : x.2.2 • dtC = y.2.2 • dtC := by
        change x.1 • KaehlerDifferential.D K C u + x.2.1 • KaehlerDifferential.D K C v +
          x.2.2 • dtC = y.1 • KaehlerDifferential.D K C u + y.2.1 • KaehlerDifferential.D K C v +
          y.2.2 • dtC at he
        rw [h1,h2] at he
        exact add_left_cancel he
      rw [sub_smul,eq,sub_self]
    exact Prod.ext h1 (Prod.ext h2 h3)
  · intro w
    obtain ⟨x,hx⟩ := h.2 (q w)
    have hz : q (w - f (x.1,x.2,0)) = 0 := by
      rw [map_sub,hq]
      exact sub_eq_zero.mpr hx.symm
    obtain ⟨c,hc⟩ := (hker _).mp hz
    refine ⟨(x.1,x.2,c),?_⟩
    change x.1 • KaehlerDifferential.D K C u + x.2 • KaehlerDifferential.D K C v + c • dtC = w
    rw [← hc]
    simp [f,chartMap] <;> abel

end CotangentSequence

section Localization

variable {K B : Type*} [Field K] [CommRing B] [Algebra K B]
    [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]

local notation "R" => Polynomial K
local notation "tB" => algebraMap R B Polynomial.X

/-- This is the ordinary local algebra condition on the smooth part of
a relative surface, expressed without choosing coordinates. Finiteness
of the localized relative differential module is derived below. -/
def SmoothParameter (K : Type*) [Field K] (B : Type*) [CommRing B] [Algebra K B]
    [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B] : Prop :=
  ∀ (p : Ideal B) [p.IsPrime], algebraMap (Polynomial K) B Polynomial.X ∉ p →
    Algebra.FormallySmooth (Polynomial K) (Localization.AtPrime p) ∧
    Module.finrank (Localization.AtPrime p)
      (KaehlerDifferential (Polynomial K) (Localization.AtPrime p)) = 2

/-- A spanning family of differentials remains a spanning family after
localizing the algebra. -/
private theorem localized_exact_span {R₀ B C : Type*} [CommRing R₀] [CommRing B] [CommRing C]
    [Algebra R₀ B] [Algebra B C] [Algebra R₀ C] [IsScalarTower R₀ B C]
    [Algebra.FormallyEtale B C] :
    Submodule.span C (Set.range (fun b : B => KaehlerDifferential.D R₀ C (algebraMap B C b))) = ⊤ := by
  let q := KaehlerDifferential.map R₀ R₀ B C
  let S := Submodule.span C (Set.range (fun b : B => KaehlerDifferential.D R₀ C (algebraMap B C b)))
  have hq : ∀ x, q x ∈ S := by
    have hle : Submodule.span B (Set.range (KaehlerDifferential.D R₀ B)) ≤
        (S.restrictScalars B).comap q := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b,rfl⟩
      change q (KaehlerDifferential.D R₀ B b) ∈ S
      rw [show q (KaehlerDifferential.D R₀ B b) = KaehlerDifferential.D R₀ C (algebraMap B C b) from
        KaehlerDifferential.map_D R₀ R₀ B C b]
      exact Submodule.subset_span ⟨b,rfl⟩
    intro x
    apply hle
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  apply eq_top_iff.mpr
  intro x _
  refine (KaehlerDifferential.isBaseChange_of_formallyEtale R₀ B C).inductionOn x
    (motive := fun y => y ∈ S) hq ?_ ?_
  · intro c y hy
    exact S.smul_mem c hy
  · intro y z hy hz
    exact S.add_mem hy hz

private def pairEquiv (C : Type*) [CommRing C] : (Fin 2 → C) ≃ₗ[C] C × C where
  toFun f := (f 0,f 1)
  invFun x := ![x.1,x.2]
  left_inv := by intro f; funext i; fin_cases i <;> rfl
  right_inv := by rintro ⟨a,b⟩; rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- No coordinate-basis hypothesis remains. In particular only formal
smoothness and the relative rank are tested on the parameter complement. -/
theorem SmoothParameter.localCoordinates [IsNoetherianRing B] [Algebra.EssFiniteType K B]
    (h : SmoothParameter K B) : LocalCoordinates K tB := by
  intro p hp ht
  let C := Localization.AtPrime p
  letI : Algebra.FormallyEtale B C := Algebra.FormallyEtale.of_isLocalization (Rₘ := C) p.primeCompl
  obtain ⟨hf,hr⟩ := h p ht
  letI : Algebra.FormallySmooth R C := hf
  let eAbs := (KaehlerDifferential.isBaseChange_of_formallyEtale K B C).equiv
  letI : Module.Finite C (KaehlerDifferential K C) :=
    Module.Finite.of_surjective eAbs.toLinearMap eAbs.surjective
  letI : Module.Finite C (KaehlerDifferential R C) := Module.Finite.of_surjective
    (KaehlerDifferential.map K R C C) (KaehlerDifferential.map_surjective K R C)
  letI : Module.Free C (KaehlerDifferential R C) := Module.free_of_flat_of_isLocalRing
  let b := (Module.finBasis C (KaehlerDifferential R C)).reindex (finCongr hr)
  let e := b.equivFun.trans (pairEquiv C)
  let d : B → C × C := fun x => e (KaehlerDifferential.D R C (algebraMap B C x))
  have hs : Submodule.span C (Set.range d) = ⊤ := by
    let S := Submodule.span C (Set.range d)
    have hle : Submodule.span C (Set.range (fun x : B =>
        KaehlerDifferential.D R C (algebraMap B C x))) ≤ S.comap e.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      exact Submodule.subset_span ⟨x,rfl⟩
    rw [localized_exact_span (R₀ := R) (B := B) (C := C)] at hle
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨z,rfl⟩ := e.surjective x
    exact hle (by trivial)
  obtain ⟨u,v,huv⟩ := unit_minor d hs
  have hrel : Function.Bijective (fun x : C × C =>
      x.1 • KaehlerDifferential.D R C (algebraMap B C u) +
      x.2 • KaehlerDifferential.D R C (algebraMap B C v)) := by
    have heq : (fun x : C × C => e (x.1 • KaehlerDifferential.D R C (algebraMap B C u) +
        x.2 • KaehlerDifferential.D R C (algebraMap B C v))) = pairCombination (d u) (d v) := by
      funext x
      simp [d,pairCombination]
    have hb := pairCombination_bijective (d u) (d v) huv
    constructor
    · intro x y hxy
      apply hb.1
      simpa only [← heq] using congrArg e hxy
    · intro x
      obtain ⟨y,hy⟩ := hb.2 (e x)
      exact ⟨y,e.injective (by simpa only [← heq] using hy)⟩
  have hc := chart_of_relative_basis (K := K) (C := C) hrel
  let j := Algebra.linearMap B C
  let j3 := j.prodMap (j.prodMap j)
  let q := KaehlerDifferential.map K K B C
  letI : IsLocalizedModule p.primeCompl j :=
    (isLocalizedModule_iff_isBaseChange p.primeCompl C j).mpr (IsBaseChange.linearMap B C)
  letI : IsLocalizedModule p.primeCompl j3 := by dsimp [j3]; infer_instance
  letI : IsLocalizedModule p.primeCompl q :=
    (isLocalizedModule_iff_isBaseChange p.primeCompl C q).mpr
      (KaehlerDifferential.isBaseChange_of_formallyEtale K B C)
  let f := chartMap K tB u v
  let fC := chartMap K (algebraMap R C Polynomial.X) (algebraMap B C u) (algebraMap B C v)
  have hfC : IsLocalizedModule.map p.primeCompl j3 q f = fC.restrictScalars B := by
    apply IsLocalizedModule.linearMap_ext p.primeCompl j3 q
    rw [IsLocalizedModule.map_comp]
    apply LinearMap.ext
    intro x
    change q (x.1 • KaehlerDifferential.D K B u + x.2.1 • KaehlerDifferential.D K B v +
      x.2.2 • KaehlerDifferential.D K B tB) =
      (algebraMap B C x.1) • KaehlerDifferential.D K C (algebraMap B C u) +
      (algebraMap B C x.2.1) • KaehlerDifferential.D K C (algebraMap B C v) +
      (algebraMap B C x.2.2) • KaehlerDifferential.D K C (algebraMap R C Polynomial.X)
    simp only [map_add,map_smul,q,KaehlerDifferential.map_D,IsScalarTower.algebraMap_apply R B C,
      IsScalarTower.algebraMap_smul C]
  have hloc : Function.Bijective (IsLocalizedModule.map p.primeCompl j3 q f) := by
    rw [hfC]
    exact hc
  let e1 := IsLocalizedModule.iso p.primeCompl j3
  let e2 := IsLocalizedModule.iso p.primeCompl q
  have comm := IsLocalizedModule.map_iso_commute p.primeCompl j3 q f
  refine ⟨u,v,?_⟩
  let m := IsLocalizedModule.map p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl (B × B × B))
    (LocalizedModule.mkLinearMap p.primeCompl (KaehlerDifferential K B)) f
  have he (x : LocalizedModule p.primeCompl (B × B × B)) :
      IsLocalizedModule.map p.primeCompl j3 q f (e1 x) = e2 (m x) := LinearMap.congr_fun comm x
  constructor
  · intro x y eq
    apply e1.injective
    apply hloc.1
    rw [he,he,eq]
  · intro y
    obtain ⟨z,hz⟩ := hloc.2 (e2 y)
    obtain ⟨x,rfl⟩ := e1.surjective z
    exact ⟨x,e2.injective ((he x).symm.trans hz)⟩

theorem SmoothParameter.cover [IsNoetherianRing B] [Algebra.EssFiniteType K B]
    (h : SmoothParameter K B) : SmoothCover K tB := h.localCoordinates.cover_of_essFiniteType

end Localization

end QHD.Deformation

#print axioms QHD.Deformation.parameter_cotangent_exact
#print axioms QHD.Deformation.chart_of_relative_basis
#print axioms QHD.Deformation.SmoothParameter.localCoordinates
#print axioms QHD.Deformation.SmoothParameter.cover
