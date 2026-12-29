import QHD.Log.DivisorialLocalizations
import QHD.Log.CanonicalOrder

/-! # Rational values of duals and tensor quotients

A trivialization at the generic point is an injective semilinear
map into the common fraction field. Evaluation identifies the value
of a homomorphism without any local choice of generator.
-/

noncomputable section

universe u v w

namespace QHD.Log.Pluri
open QHD.Numerical QHD.Log.Divisorial

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000

variable {K R : Type u} [Field K] [CommRing R] {H : Type w} [Field H] [Algebra K H]
    {j : R →+* H} {p : Ideal R} {S : Subalgebra K H}

structure SameOrder (S : Subalgebra K H) (a b : H) : Prop where
  left : a ≠ 0
  right : b ≠ 0
  forward : a / b ∈ S
  back : b / a ∈ S

namespace SameOrder

variable {a b c d : H}

theorem refl (S : Subalgebra K H) (h : a ≠ 0) : SameOrder S a a :=
  ⟨h,h,by rw [div_self h]; exact S.one_mem,by rw [div_self h]; exact S.one_mem⟩

theorem symm (e : SameOrder S a b) : SameOrder S b a :=
  ⟨e.right,e.left,e.back,e.forward⟩

theorem trans (e : SameOrder S a b) (f : SameOrder S b c) : SameOrder S a c := by
  refine ⟨e.left,f.right,?_,?_⟩
  · have h : a / c = a / b * (b / c) := by
      rw [← mul_div_assoc,div_mul_cancel₀ _ e.right]
    rw [h]
    exact S.mul_mem e.forward f.forward
  · have h : c / a = c / b * (b / a) := by
      rw [← mul_div_assoc,div_mul_cancel₀ _ e.right]
    rw [h]
    exact S.mul_mem f.back e.back

theorem mul (e : SameOrder S a b) (f : SameOrder S c d) : SameOrder S (a*c) (b*d) := by
  refine ⟨mul_ne_zero e.left f.left,mul_ne_zero e.right f.right,?_,?_⟩
  · rw [← div_mul_div_comm]
    exact S.mul_mem e.forward f.forward
  · rw [← div_mul_div_comm]
    exact S.mul_mem e.back f.back

theorem inv (e : SameOrder S a b) : SameOrder S a⁻¹ b⁻¹ := by
  refine ⟨inv_ne_zero e.left,inv_ne_zero e.right,?_,?_⟩
  · simpa only [div_eq_mul_inv,inv_inv,mul_comm] using e.back
  · simpa only [div_eq_mul_inv,inv_inv,mul_comm] using e.forward

theorem pow (e : SameOrder S a b) (n : ℕ) : SameOrder S (a^n) (b^n) :=
  ⟨pow_ne_zero _ e.left,pow_ne_zero _ e.right,by rw [← div_pow]; exact S.pow_mem e.forward _,
    by rw [← div_pow]; exact S.pow_mem e.back _⟩

theorem prod {ι : Type v} {f g : ι → H} (s : Finset ι)
    (h : ∀ i, SameOrder S (f i) (g i)) :
    SameOrder S (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.prod_empty]
    exact refl S one_ne_zero
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i).mul ih

theorem unit (ha : a ≠ 0) (h : a ∈ S) (hi : a⁻¹ ∈ S) : SameOrder S a 1 :=
  ⟨ha,one_ne_zero,by rwa [div_one],by rwa [one_div]⟩

theorem span (e : SameOrder S a b) : Submodule.span S {a} = Submodule.span S {b} := by
  have le {x y : H} (h : SameOrder S x y) : Submodule.span S {x} ≤ Submodule.span S {y} := by
    apply Submodule.span_le.mpr
    rintro z hz
    have hz' : z = x := Set.mem_singleton_iff.mp hz
    subst z
    exact Submodule.mem_span_singleton.mpr ⟨⟨_,h.forward⟩,div_mul_cancel₀ x h.right⟩
  exact le_antisymm (le e) (le e.symm)

end SameOrder

variable {P Q L : Type u} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [AddCommGroup L] [Module R L]

structure Value (j : R →+* H) (P : Type u) [AddCommGroup P] [Module R P] where
  val : P →+ H
  scale : ∀ a x, val (a • x) = j a * val x
  inj : Function.Injective val

namespace Value
variable (A : Value j P) (B : Value j Q) {C : Value j L}

def Local (p : Ideal R) (S : Subalgebra K H) (z : H) : Prop :=
  ∃ (x : P) (l : P →ₗ[R] R), l x ∉ p ∧ SameOrder S (A.val x) z

theorem cross [IsDomain R] (fr : letI := j.toAlgebra; IsFractionRing R H)
    (g : P → H) (hg : ∀ r x, g (r • x) = j r * g x) (x y : P) (hx : A.val x ≠ 0) :
    g y * A.val x = g x * A.val y := by
  letI : Algebra R H := j.toAlgebra
  letI : IsFractionRing R H := fr
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective R (A.val y / A.val x)
  change j a / j b = A.val y / A.val x at e
  have nb : j b ≠ 0 := (map_ne_zero_iff j (IsFractionRing.injective R H)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  have f := (div_eq_div_iff nb hx).mp e
  have eq : a • x = b • y := by
    apply A.inj
    rw [A.scale,A.scale,f,mul_comm]
  have u := congrArg g eq
  rw [hg,hg] at u
  apply mul_left_cancel₀ nb
  calc
    _ = (j a * g x) * A.val x := by rw [u,mul_assoc]
    _ = g x * (j a * A.val x) := by ring
    _ = _ := by rw [f]; ring

/-- Two local sections detected by linear functionals outside the
prime generate the same fractional line there. -/
theorem generator [IsDomain R] (fr : letI := j.toAlgebra; IsFractionRing R H)
    (loc : AtPrime j p S) {z : H} (hz : A.Local p S z)
    (s : P) (l : P →ₗ[R] R) (hl : l s ∉ p) : SameOrder S (A.val s) z := by
  obtain ⟨u,m,hm,e⟩ := hz
  have eq (b : P →ₗ[R] R) : j (b s) * A.val u = j (b u) * A.val s :=
    A.cross fr (fun t => j (b t))
      (fun r t => by rw [map_smul,smul_eq_mul,map_mul]) u s e.left
  obtain ⟨nl,il⟩ := (loc.units _).mpr hl
  obtain ⟨nm,im⟩ := (loc.units _).mpr hm
  have ns : A.val s ≠ 0 := by
    intro h
    apply mul_ne_zero nl e.left
    rw [eq l,h,mul_zero]
  refine SameOrder.trans ⟨ns,e.left,?_,?_⟩ e
  · have h : A.val s / A.val u = j (m s) / j (m u) := by
      rw [div_eq_div_iff e.left nm,mul_comm (A.val s)]
      exact (eq m).symm
    rw [h,div_eq_mul_inv]
    exact S.mul_mem (loc.regular _) im
  · have h : A.val u / A.val s = j (l u) / j (l s) := by
      rw [div_eq_div_iff ns nl,mul_comm (A.val u)]
      exact eq l
    rw [h,div_eq_mul_inv]
    exact S.mul_mem (loc.regular _) il

theorem quotient [IsDomain R] (fr : letI := j.toAlgebra; IsFractionRing R H)
    (e : L ≃ₗ[R] (P →ₗ[R] Q)) (nz : ∃ x, A.val x ≠ 0) :
    ∃ C : Value j L, ∀ t x, B.val (e t x) = C.val t * A.val x := by
  obtain ⟨a,ha⟩ := nz
  let v : L →+ H := {
    toFun t := B.val (e t a) / A.val a
    map_zero' := by simp
    map_add' := by intro x y; rw [map_add,LinearMap.add_apply,map_add,add_div] }
  have eq (t : L) (x : P) : B.val (e t x) = v t * A.val x := by
    have h := A.cross fr (fun z => B.val (e t z))
      (fun r z => by rw [map_smul,B.scale]) a x ha
    change B.val (e t x) = B.val (e t a) / A.val a * A.val x
    rw [div_mul_eq_mul_div,eq_div_iff ha]
    exact h
  refine ⟨⟨v,?_,?_⟩,eq⟩
  · intro r t
    change B.val (e (r • t) a) / A.val a = j r * (B.val (e t a) / A.val a)
    rw [map_smul,LinearMap.smul_apply,B.scale,mul_div_assoc]
  · intro s t h
    apply e.injective
    ext x
    apply B.inj
    rw [eq,eq,h]

theorem quotient_local (loc : AtPrime j p S) [p.IsPrime]
    (e : L ≃ₗ[R] (P →ₗ[R] Q)) (eq : ∀ t x, B.val (e t x) = C.val t * A.val x)
    {a b : H} (ha : A.Local p S a) (hb : B.Local p S b) :
    C.Local p S (b / a) := by
  obtain ⟨x,l,hl,hx⟩ := ha
  obtain ⟨y,m,hm,hy⟩ := hb
  let g : P →ₗ[R] Q := l.smulRight y
  let d : L →ₗ[R] R := {
    toFun t := m (e t x)
    map_add' := by intro s t; rw [map_add,LinearMap.add_apply,map_add]
    map_smul' := by intro r t; rw [map_smul,LinearMap.smul_apply,map_smul] <;> rfl }
  refine ⟨e.symm g,d,?_,?_⟩
  · change m (e (e.symm g) x) ∉ p
    rw [e.apply_symm_apply]
    change m (l x • y) ∉ p
    rw [map_smul,smul_eq_mul]
    exact (inferInstance : p.IsPrime).mul_notMem hl hm
  · have h := eq (e.symm g) x
    rw [e.apply_symm_apply] at h
    change B.val (l x • y) = _ at h
    rw [B.scale] at h
    have hu := (loc.units _).mpr hl
    have he := ((SameOrder.unit hu.1 (loc.regular _) hu.2).mul hy).mul hx.inv
    rw [one_mul,h,mul_assoc,mul_inv_cancel₀ hx.left,mul_one] at he
    rw [div_eq_mul_inv]
    exact he

end Value

end QHD.Log.Pluri
