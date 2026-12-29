import QHD.Log.AffineNormal
import QHD.Log.EquationJet
import QHD.Algebra.TangentialVanishing

/-! # The polynomial quotient by a branch equation

The coordinate z need only lift X modulo x. The action on a lifted
polynomial is independent of the lift for a logarithmic derivation.
For an arbitrary derivation we retain the error in the normal direction
and use the SNC minor to prove simplicity at a crossing.
-/

noncomputable section

namespace QHD.Log
open Polynomial QHD.Numerical

variable {ι K R T N : Type*} [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup T] [Module R T] [AddCommGroup N] [Module R N]

structure AffineAxis (K : Type*) [Field K] {R : Type*} [CommRing R] [Algebra K R]
    (x : R) where
  proj : R →ₐ[K] Polynomial K
  kernel : ∀ t, proj t = 0 ↔ x ∣ t
  z : R
  coord : proj z = X

namespace AffineAxis

variable {x : R} (L : AffineAxis K x)

theorem equation : L.proj x = 0 := (L.kernel x).mpr (dvd_refl _)

def point (a : K) : R →+* K := (evalRingHom a).comp L.proj.toRingHom

theorem point_apply (a : K) (r : R) : L.point a r = (L.proj r).eval a := rfl

theorem maximal (a : K) : (RingHom.ker (L.point a)).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective (L.point a)
  intro t
  refine ⟨algebraMap K R t,?_⟩
  rw [point_apply,show L.proj (algebraMap K R t) = C t from L.proj.commutes t,eval_C]

private theorem lift (p : Polynomial K) :
    ∃ r : R, L.proj r = p ∧ ∀ δ : Derivation K R R,
      L.proj (δ r) = L.proj (δ L.z) * p.derivative := by
  refine p.induction_on' ?_ ?_
  · intro p q hp hq
    obtain ⟨r,hr,er⟩ := hp
    obtain ⟨s,hs,es⟩ := hq
    refine ⟨r+s,by rw [map_add,hr,hs],?_⟩
    intro δ
    simp only [map_add,er,es,mul_add]
  · intro n c
    rw [← C_mul_X_pow_eq_monomial]
    induction n with
    | zero =>
      rw [pow_zero,mul_one]
      refine ⟨algebraMap K R c,L.proj.commutes c,?_⟩
      intro δ
      rw [Derivation.map_algebraMap,map_zero,derivative_C,mul_zero]
    | succ n ih =>
      obtain ⟨r,hr,er⟩ := ih
      rw [pow_succ,← mul_assoc]
      refine ⟨r*L.z,by rw [map_mul,hr,L.coord],?_⟩
      intro δ
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,
        er,hr,L.coord]
      simp only [derivative_mul, derivative_X]
      ring

theorem onto : Function.Surjective L.proj := by
  intro p
  obtain ⟨r,hr,_⟩ := L.lift p
  exact ⟨r,hr⟩

theorem chain_error (r : R) :
    ∃ c : Polynomial K, ∀ δ : Derivation K R R,
      L.proj (δ r) = L.proj (δ L.z) * (L.proj r).derivative + c * L.proj (δ x) := by
  obtain ⟨s,hs,ds⟩ := L.lift (L.proj r)
  obtain ⟨t,ht⟩ := (L.kernel (r-s)).mp (by rw [map_sub,hs,sub_self])
  refine ⟨L.proj t,?_⟩
  intro δ
  have h := congrArg (fun y => L.proj (δ y)) ht
  simp only [map_sub,Derivation.leibniz,smul_eq_mul,map_add,map_mul,L.equation,
    zero_mul,zero_add,ds] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

theorem chain (δ : Derivation K R R) (h : x ∣ δ x) (r : R) :
    L.proj (δ r) = L.proj (δ L.z) * (L.proj r).derivative := by
  obtain ⟨c,hc⟩ := L.chain_error r
  rw [hc,(L.kernel _).mpr h,mul_zero,add_zero]

theorem simple {D : AffineNormal ι K R T N} {i j : ι}
    (U : AffineAxis K (D.x i)) (snc : D.Transverse) (ne : j ≠ i)
    {a : K} (ha : U.point a (D.x j) = 0) :
    (U.proj (D.x j)).derivative.eval a ≠ 0 := by
  intro hz
  have hi : U.point a (D.x i) = 0 := by rw [point_apply,U.equation,eval_zero]
  obtain ⟨v,w,h⟩ := snc.crossing _ (U.maximal a) i j ne hi ha
  obtain ⟨c,hc⟩ := U.chain_error (D.x j)
  have column (b : T) : U.point a (D.jacobian b j) =
      c.eval a * U.point a (D.jacobian b i) := by
    change (U.proj (D.fields b (D.x j))).eval a =
      c.eval a * (U.proj (D.fields b (D.x i))).eval a
    rw [hc (D.fields b),eval_add,eval_mul,eval_mul,hz,mul_zero,zero_add]
  apply h
  rw [RingHom.mem_ker,map_sub,map_mul,map_mul,column w,column v]
  ring

/-- Only the value of the unused factors at the point affects the jet. -/
theorem jets (δ : Derivation K R R) {y b d : R}
    (hx : δ x = x*b) (hy : δ y = y*d) (a c : K) :
    EquationJet a c (c * L.point a d) (L.proj (δ L.z)) 0 (L.proj y) ∧
    EquationJet a c (c * L.point a b) (L.proj (δ L.z)) (L.proj b) 1 := by
  have h := L.chain δ ⟨b,hx⟩ y
  rw [hy,map_mul] at h
  constructor
  · refine ⟨C c * L.proj d,0,by rw [eval_mul,eval_C,point_apply],?_⟩
    rw [← h]
    ring
  · refine ⟨C c * L.proj b,0,by rw [eval_mul,eval_C,point_apply],?_⟩
    rw [derivative_one]
    ring

end AffineAxis

variable [Fintype ι] [DecidableEq ι]

def equationProduct (x : ι → R) (W : ICycle ι) : R := ∏ k, x k ^ (W k).toNat

def outsideProduct (x : ι → R) (W : ICycle ι) (i j : ι) : R :=
  ∏ k, (if k = i ∨ k = j then 1 else x k) ^ (W k).toNat

theorem equationProduct_split (x : ι → R) (W : ICycle ι) (i j : ι) :
    equationProduct x W = (∏ k, (if k = i ∨ k = j then x k else 1) ^ (W k).toNat) *
      outsideProduct x W i j := by
  unfold equationProduct outsideProduct
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases e : k = i ∨ k = j <;> simp [e]

/-- Incidence is equality of the two evaluations on functions. -/
structure AxisMarks (M : Intersection ι) (D : AffineNormal ι K R T N)
    (L : ∀ i, AffineAxis K (D.x i)) where
  mark : ι → ι → K
  same : ∀ i j, M.Adjacent i j → (L i).point (mark i j) = (L j).point (mark j i)

namespace AxisMarks

variable {M : Intersection ι} {D : AffineNormal ι K R T N}
    {L : ∀ i, AffineAxis K (D.x i)} (m : AxisMarks M D L)

abbrev pt (i j : ι) := (L i).point (m.mark i j)

theorem first (i j : ι) : m.pt i j (D.x i) = 0 := by
  rw [pt,AffineAxis.point_apply,(L i).equation,eval_zero]

theorem second (i j : ι) (e : M.Adjacent i j) : m.pt i j (D.x j) = 0 := by
  rw [pt,m.same i j e]
  exact m.first j i

theorem only_two (snc : D.Transverse) {i j : ι} (e : M.Adjacent i j) (k : ι)
    (h : m.pt i j (D.x k) = 0) : k = i ∨ k = j :=
  snc.atMostTwo _ ((L i).maximal (m.mark i j)) i j e.1.symm
    (m.first i j) (m.second i j e) k h

theorem distinct (snc : D.Transverse) (i : ι) :
    Set.InjOn (m.mark i) (↑(M.neighbors i) : Set ι) := by
  intro j hj k hk he
  have e := (M.mem_neighbors i j).mp hj
  have f := (M.mem_neighbors i k).mp hk
  have h : m.pt i j (D.x k) = 0 := by rw [pt,he]; exact m.second i k f
  exact ((m.only_two snc e k h).resolve_left f.1.symm).symm

theorem outside_ne (snc : D.Transverse) (W : ICycle ι) (i j : ι) (e : M.Adjacent i j) :
    m.pt i j (outsideProduct D.x W i j) ≠ 0 := by
  unfold outsideProduct
  rw [map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
  rw [map_pow]
  apply pow_ne_zero
  split
  · rw [map_one]; exact one_ne_zero
  · rename_i h
    exact fun hz => h (m.only_two snc e k hz)

def scale (snc : D.Transverse) (W : ICycle ι) (i j : ι) : Kˣ := by
  classical
  exact if e : M.Adjacent i j then Units.mk0 _ (m.outside_ne snc W i j e) else 1

theorem scale_eq (snc : D.Transverse) (W : ICycle ι) (i j : ι) (e : M.Adjacent i j) :
    (m.scale snc W i j : K) = m.pt i j (outsideProduct D.x W i j) := by
  classical
  simp only [scale,dif_pos e,Units.val_mk0]

end AxisMarks
end QHD.Log

#print axioms QHD.Log.AffineAxis.chain
#print axioms QHD.Log.AffineAxis.simple
#print axioms QHD.Log.AffineAxis.jets
#print axioms QHD.Log.AxisMarks.distinct
#print axioms QHD.Log.AxisMarks.outside_ne
