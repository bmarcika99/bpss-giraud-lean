import QHD.Log.LaurentQuotient

/-! # Transition of the two operators

The computation uses only the change of equations and the two
restrictions of a single field. The derivative of the unit occurs in
the conormal coordinate. No derivative of the twisting multiplier
occurs, since it scales the operator.
-/

noncomputable section

namespace QHD.Log
open LaurentPolynomial

variable {K H R : Type*} [Field K] [Field H] [Algebra K H] [CommRing R]
    {P : Plane K H} {U : Chart P} {j : R →+* H} {q : LaurentQuotient U j}
    {v w : H × H} {x x' z z' b b' s u : H}

theorem Chart.Agrees.change_equation (h : U.Agrees v w s) (hd : U.top 0 1 = 1) (ad : U.Adapted)
    (param : ∃ t r : H, t ∈ U.R ∧ r ∈ U.R ∧ t*r = 1 ∧ x = U.x*t)
    (hu : u ∈ U.R) (e : x' = x*u)
    (hx : P.action v x = x*b) (hx' : P.action w x' = x'*b') :
    U.vanishes (P.action v u + b*u - (s*b')*u) := by
  obtain ⟨t,r,ht,hr,he,eq⟩ := param
  have hn : x ≠ 0 := by rw [eq]; exact mul_ne_zero U.hx (left_ne_zero_of_mul_eq_one he)
  let a := P.action w x / x
  have ha : P.action w x = x*a := by unfold a; field_simp
  have hb : U.vanishes (b-s*a) := by
    apply h.logarithmic hd ad ht hr he
    rw [← eq,hx,ha]; ring
  have h' : P.action w u + a*u = u*b' := by
    apply mul_left_cancel₀ hn
    rw [e,Derivation.leibniz,smul_eq_mul,smul_eq_mul,ha] at hx'
    linear_combination hx'
  apply Chart.vanishes_of_eq ((h.action hd hu).add (hb.mul hu))
  linear_combination s * h'

theorem LaurentQuotient.overlap (hd : U.top 0 1 = 1) (ad : U.Adapted)
    (h : U.Agrees v w s) (hv : U.regular 0 v)
    (reg : ∀ t, ∃ y, j y = P.action v (j t))
    (param : ∃ t r : H, t ∈ U.R ∧ r ∈ U.R ∧ t*r = 1 ∧ x = U.x*t)
    (hu : u ∈ U.R) (e : x' = x*u) (hz : z' ∈ U.R)
    (hx : P.action v x = x*b) (hx' : P.action w x' = x'*b')
    {A B A' B' : Polynomial K} {l f : ℤ} {c d : K} (hc : c ≠ 0)
    (eq : q.Represents u (C c * T (-f))) (tw : q.Represents s (C d * T l))
    (coord : q.Represents z (T 1)) (inv : q.Represents z' (T (-1)))
    (ha : q.Represents (P.action v z) A.toLaurent)
    (hb : q.Represents b B.toLaurent)
    (ha' : q.Represents (P.action w z') (invert A'.toLaurent))
    (hb' : q.Represents b' (invert B'.toLaurent)) :
    ConormalOverlap l f A B := by
  obtain ⟨D,act⟩ := q.descend (P.action v) reg
    (fun _ hv' => Chart.action_vanishes hd ad hv hv')
  have zero : U.vanishes (P.action v z - P.action v z) :=
    ⟨0,U.R.zero_mem,by rw [sub_self,mul_zero]⟩
  exact overlap_of_units D hc ((act coord).equal ha zero)
    ((act inv).equal (tw.mul ha') (h.action hd hz))
    (((act eq).add (hb.mul eq)).equal ((tw.mul hb').mul eq)
      (h.change_equation hd ad param hu e hx hx'))

end QHD.Log

#print axioms QHD.Log.Chart.Agrees.change_equation
#print axioms QHD.Log.LaurentQuotient.overlap
