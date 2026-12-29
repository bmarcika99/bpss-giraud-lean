import QHD.StacksBridge.DivisorialGerms
import QHD.StacksBridge.TangentCharts

/-! # The common generic points of the exceptional curves

On the intersection the kernel of restriction to a line is prime
because the target is a Laurent polynomial ring. Both polynomial
charts inject into the Laurent chart. The prime at the resulting
point is therefore the component ideal on each larger affine as well.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech.CodimOne
open QHD.Numerical QHD.Log QHD.Log.Divisorial

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 300000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {V : Cover X} {U W : X.affineOpens}

abbrev firstOpen (V : Cover X) : X.affineOpens := ⟨V.U,V.affineU⟩
abbrev secondOpen (V : Cover X) : X.affineOpens := ⟨V.V,V.affineV⟩
abbrev commonOpen (f : X ⟶ Spec (.of A)) [IsProper f] (V : Cover X) : X.affineOpens :=
  ⟨V.over,V.affine_intersection f⟩

structure Centers (E : ι → X.IdealSheafData) (c : ι → X) (U : X.affineOpens) : Prop where
  mem : ∀ i, c i ∈ U.val
  prime : ∀ i, (U.property.primeIdealOf ⟨c i,mem i⟩).asIdeal = (E i).ideal U

namespace Centers

variable {c : ι → X} (C : Centers E c U)

include C in
theorem isPrime (i : ι) : ((E i).ideal U).IsPrime := by
  rw [← C.prime i]
  exact PrimeSpectrum.isPrime _

include C in
theorem visible (i : ι) : ∃ x : X, x ∈ U.val ∧ x ∈ (E i).support :=
  ⟨c i,C.mem i,(support_iff (E i) U ⟨c i,C.mem i⟩).mpr (C.prime i).ge⟩

include C in
theorem enlarge (h : U.val ≤ W.val)
    (test : ∀ i z, X.presheaf.map (homOfLE h).op z ∈ (E i).ideal U ↔ z ∈ (E i).ideal W) :
    Centers E c W := by
  refine ⟨fun i => h (C.mem i),?_⟩
  intro i
  ext z
  rw [← test i z,← C.prime i]
  apply not_iff_not.mp
  rw [← W.property.mem_basicOpen_iff_notMem_primeIdealOf,
    ← U.property.mem_basicOpen_iff_notMem_primeIdealOf,X.basicOpen_res]
  exact ⟨fun hz => ⟨C.mem i,hz⟩,fun hz => hz.2⟩

end Centers

variable [IsProper f] (D : TangentCharts Y E M V)

include D in
theorem common_prime (i : ι) : ((E i).ideal (commonOpen f V)).IsPrime := by
  let e := (D.opens.coordinates i).both
  have test := (Y i).readOn_kernel (D.divisors.ideal i) (commonOpen f V) e
  constructor
  · intro h
    have hz := (test 1).mpr ((Ideal.eq_top_iff_one _).mp h)
    rw [map_one] at hz
    exact one_ne_zero hz
  · intro a b hab
    have h := (test _).mpr hab
    rw [map_mul,mul_eq_zero] at h
    exact h.imp (test a).mp (test b).mp

def centerPoint (i : ι) : V.over :=
  Classical.choose (point_of_prime (V.affine_intersection f)
    ⟨(E i).ideal (commonOpen f V),common_prime D i⟩)

def center (i : ι) : X := (centerPoint D i).val

theorem common_centers : Centers E (center D) (commonOpen f V) where
  mem i := (centerPoint D i).property
  prime i := congrArg PrimeSpectrum.asIdeal (Classical.choose_spec
    (point_of_prime (V.affine_intersection f)
      ⟨(E i).ideal (commonOpen f V),common_prime D i⟩))

theorem first_centers : Centers E (center D) (firstOpen V) := by
  apply (common_centers D).enlarge V.l
  intro i z
  let c := D.opens.coordinates i
  have t := (Y i).readOn_kernel (D.divisors.ideal i) (commonOpen f V) c.both
  have l := (Y i).readOn_kernel (D.divisors.ideal i) (firstOpen V) c.left
  refine (t _).symm.trans (Iff.trans ?_ (l z))
  change (Y i).readOn V.over c.both (X.presheaf.map (homOfLE V.l).op z) = 0 ↔
    (Y i).readOn V.U c.left z = 0
  rw [(Y i).read_left (U := V.U) (V := V.V) c z,Polynomial.toLaurent_eq_zero]

theorem second_centers : Centers E (center D) (secondOpen V) := by
  apply (common_centers D).enlarge V.r
  intro i z
  let c := D.opens.coordinates i
  have t := (Y i).readOn_kernel (D.divisors.ideal i) (commonOpen f V) c.both
  have r := (Y i).readOn_kernel (D.divisors.ideal i) (secondOpen V) c.right
  refine (t _).symm.trans (Iff.trans ?_ (r z))
  change (Y i).readOn V.over c.both (X.presheaf.map (homOfLE V.r).op z) = 0 ↔
    (Y i).readOn V.V c.right z = 0
  rw [(Y i).read_right (U := V.U) (V := V.V) c z,
    map_eq_zero_iff (LaurentPolynomial.invert (R := K))
      (LaurentPolynomial.invert (R := K)).injective,
    Polynomial.toLaurent_eq_zero]

end QHD.StacksBridge.OpenCech.CodimOne
