import QHD.StacksBridge.ExceptionalCenters

/-! # Separation of the component primes before the Jacobian calculation

The dual normal generator rules out a zero equation. Containment of
two principal component primes then gives equality. The points defining
the primes are common to both charts, so the two ideal sheaves would
coincide, contrary to the diagonal and off-diagonal degrees.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge.OpenCech.Crossings
open QHD.Numerical QHD.Log
open CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {V : Cover X} {U W : X.affineOpens} {F : X.Modules}

variable {i j : ι}

private theorem principal_primes {R : Type*} [CommRing R] [IsDomain R]
    (I J : Ideal R) (hi : I.IsPrime) (hj : J.IsPrime) (x y : R)
    (ix : ∀ t, t ∈ I ↔ x ∣ t) (jy : ∀ t, t ∈ J ↔ y ∣ t)
    (ny : y ≠ 0) (hy : y ∈ I) : I = J := by
  obtain ⟨a, ha⟩ := (ix _).mp hy
  have hx : x ∈ J := by
    have h : x * a ∈ J := by rw [← ha]; exact (jy _).mpr (dvd_refl _)
    rcases hj.mem_or_mem h with h | h
    · exact h
    obtain ⟨u, hu⟩ := (jy _).mp h
    have e : y * 1 = y * (x * u) := by
      calc
        _ = y := mul_one _
        _ = x * a := ha
        _ = y * (x * u) := by rw [hu]; ring
    exact False.elim (hi.one_notMem ((ix _).mpr ⟨u, mul_left_cancel₀ ny e⟩))
  apply le_antisymm
  · intro t ht
    exact (jy t).mpr (dvd_trans ((jy x).mp hx) ((ix t).mp ht))
  · intro t ht
    exact (ix t).mpr (dvd_trans ((ix y).mp hy) ((jy t).mp ht))

private theorem equal_on_chart {c : ι → X} (B : Centers E c U) (h : c i = c j) :
    (E i).ideal U = (E j).ideal U := by
  rw [← B.prime i, ← B.prime j]
  have e : (⟨c i,B.mem i⟩ : U.val) = ⟨c j,B.mem j⟩ := Subtype.ext h
  rw [e]

open Stacks.Divisors in
private theorem class_congr {I J : X.IdealSheafData} (a : IsEffectiveCartierDivisor I)
    (b : IsEffectiveCartierDivisor J) (e : I = J) :
    @Stacks.Divisors.picardClass X I a = @Stacks.Divisors.picardClass X J b := by
  subst J
  rfl

variable [IsProper f]

theorem centers_distinct (D : TangentCharts Y E M V) (neg : ∀ k, M.entry k k ≤ -2)
    (ne : i ≠ j) : center D i ≠ center D j := by
  intro h
  let T : Bool → X.affineOpens
    | false => firstOpen V
    | true => secondOpen V
  have hc : ⨆ b, (T b).val = ⊤ := by
    apply top_unique
    rw [← V.covers]
    exact sup_le (le_iSup (fun b => (T b).val) false) (le_iSup (fun b => (T b).val) true)
  have he : E i = E j := by
    apply Scheme.IdealSheafData.ext_of_iSup_eq_top T hc
    intro b
    cases b
    · exact equal_on_chart (first_centers D) h
    · exact equal_on_chart (second_centers D) h
  have eq : divisorClasses E D.divisors.cartier i = divisorClasses E D.divisors.cartier j :=
    class_congr (D.divisors.cartier i) (D.divisors.cartier j) he
  have hm := congrArg (Y i).degree eq
  rw [D.divisors.matrix, D.divisors.matrix] at hm
  have ha := neg i
  have hb := M.offdiag i j ne
  omega

variable [(structureModule X).IsCoherent]

theorem equation_ne_zero (C : CartierConfiguration Y E M) (G : NormalChart Y E U)
    (j : ι) (hp : ((E j).ideal U).IsPrime) : (G.eqn j).x ≠ 0 := by
  intro h
  have he : (0 : Γ(X,U.val)) • G.gen C j = G.gen C j :=
    G.gen_change C G (i := j) (b := 0) (by rw [zero_mul, h])
  rw [zero_smul] at he
  apply hp.one_notMem
  apply ((G.eqn j).ideal 1).mpr
  apply (G.gen_kernel C j 1).mp
  rw [one_smul, ← he]

theorem separated [IsIntegral X] (D : TangentCharts Y E M V)
    (neg : ∀ k, M.entry k k ≤ -2) (B : Centers E (center D) U)
    (G : NormalChart Y E U) (ne : i ≠ j) :
    (G.eqn j).x ∉ (E i).ideal U := by
  intro hm
  letI : Nonempty U.val := ⟨⟨center D i, B.mem i⟩⟩
  have h := principal_primes _ _ (B.isPrime i) (B.isPrime j)
    (G.eqn i).x (G.eqn j).x (G.eqn i).ideal (G.eqn j).ideal
    (equation_ne_zero D.divisors G j (B.isPrime j)) hm
  let a : U.val := ⟨center D i, B.mem i⟩
  let b : U.val := ⟨center D j, B.mem j⟩
  have he : U.property.primeIdealOf a = U.property.primeIdealOf b :=
    PrimeSpectrum.ext ((B.prime i).trans (h.trans (B.prime j).symm))
  apply centers_distinct D neg ne
  exact (U.property.fromSpec_primeIdealOf a).symm.trans
    ((congrArg (fun p => U.property.fromSpec p) he).trans (U.property.fromSpec_primeIdealOf b))

end QHD.StacksBridge.OpenCech.Crossings

#print axioms QHD.StacksBridge.OpenCech.Crossings.centers_distinct
#print axioms QHD.StacksBridge.OpenCech.Crossings.equation_ne_zero
#print axioms QHD.StacksBridge.OpenCech.Crossings.separated
