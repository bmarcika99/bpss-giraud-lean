import QHD.StacksBridge.GenericCoordinates
import QHD.StacksBridge.PowerIteration
import QHD.StacksBridge.FibreGenerator

/-! # Existence and divisor of a rational pluricanonical form

The coefficient is read once on the intersection. Naturality compares
it with the global generator on both affines. At the generic point of
a component all other factors of the cycle equation are units. Away
from the exceptional support the whole equation is a unit.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech.Pluri
open QHD.Numerical QHD.Geometry QHD.Log
open CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {V : Cover X} {U W : X.affineOpens} {F G L J : X.Modules}

open QHD.Log.Pluri QHD.Log.Divisorial
variable [IsProper f] [IsIntegral X] [IsLocallyNoetherian X] [(structureModule X).IsCoherent]
    {D : TangentCharts Y E M V}
variable [NeZero (2 : K)] [Algebra K X.functionField]
variable [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
    (resolutionOver ρ f).relativeDifferentials 2]

open scoped Pointwise

theorem exceptional_factor (snc : D.transverse) (h : Coefficients ρ f)
    (T : ICycle ι) (i : ι) :
    let P := Piece.first D i
    SameOrder (ring h (center D i)) (P.j (generator P.eqn T))
      (parameter D i ^ (T i).toNat) := by
  let P := Piece.first D i
  letI : Nonempty V.U := ⟨⟨center D i,(first_centers D).mem i⟩⟩
  let S := ring h (center D i)
  have eg : P.j (generator P.eqn T) = ∏ k, parameter D k ^ (T k).toNat := by
    unfold generator equationProduct
    rw [map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_pow] <;> rfl
  change SameOrder S (P.j (generator P.eqn T)) _
  rw [eg]
  have u (k : ι) : SameOrder S (parameter D k ^ (T k).toNat)
      (if k = i then parameter D i ^ (T i).toNat else 1) := by
    by_cases hk : k = i
    · subst k
      rw [if_pos rfl]
      exact SameOrder.refl _ (pow_ne_zero _ (parameter_ne D snc i))
    rw [if_neg hk,parameter_eq]
    have l := at_center D h (first_centers D) i
    obtain ⟨a,b⟩ := (l.units (D.onU k).x).mpr (other_equation D snc hk)
    simpa only [one_pow] using (SameOrder.unit a (l.regular _) b).pow (T k).toNat
  simpa using SameOrder.prod Finset.univ u

theorem ordinary_factor (h : Coefficients ρ f) (T : ICycle ι)
    (P : Piece E V) (x : P.face.val) (hx : ∀ i, x.val ∉ (E i).support) :
    SameOrder (ring h x.val) (P.j (generator P.eqn T)) 1 := by
  letI := P.ne
  have l := atPoint h P.face.property x
  have u (i : ι) : SameOrder (ring h x.val) (P.j ((P.eqn i).x ^ (T i).toNat)) 1 := by
    have ne : (P.eqn i).x ∉ (P.face.property.primeIdealOf x).asIdeal := by
      intro hi
      apply hx i
      apply (support_iff (E i) P.face x).mpr
      intro t ht
      obtain ⟨r,rfl⟩ := ((P.eqn i).ideal t).mp ht
      exact Ideal.mul_mem_right r _ hi
    obtain ⟨a,b⟩ := (l.units _).mpr ne
    rw [map_pow]
    simpa only [one_pow] using (SameOrder.unit a (l.regular _) b).pow (T i).toNat
  unfold generator equationProduct
  rw [map_prod]
  simpa only [Finset.prod_const_one] using
    SameOrder.prod (g := fun _ => (1 : X.functionField)) Finset.univ u

theorem read_order (h : Coefficients ρ f) (d : PowerData K X.functionField M)
    {x : X} {z g : X.functionField} (y : X.functionField) (k : ℤ)
    (hz : CanonicalAt h d.coordinates x z)
    (hs : SameOrder (ring h x) d.value (z ^ M.logPower d.extra / g))
    (hg : SameOrder (ring h x) g⁻¹ (y ^ k)) : AtOrder d (ring h x) y k := by
  rw [div_eq_mul_inv] at hs
  have v := hs.trans ((SameOrder.refl _ (pow_ne_zero (M.logPower d.extra) hz.1)).mul hg)
  unfold AtOrder
  rw [hz.2,Submodule.span_pow,Set.singleton_pow,Submodule.span_mul_span,
    Set.singleton_mul_singleton]
  exact v.span

variable [IsLocalRing A] [IsNoetherianRing A]

theorem exists_power_of_enoughScalars
    (hK : QHD.GoodCharacteristic.EnoughScalars K (Fintype.card ι))
    (snc : D.transverse) (r : ExceptionalFamily f E)
    (rat : Subsingleton (fieldH ρ f 1 (structureModule X))) (i₀ : ι)
    (hd : ∀ i, M.entry i i ≤ -2) (h : Coefficients ρ f)
    (c : Coordinates K X.functionField) (extra : ℕ)
    (hp : (M.logPower extra : X.functionField) ≠ 0) :
    ∃ d : PowerData K X.functionField M, PowerDivisor D h d ∧
      d.coordinates = c ∧ d.extra = extra := by
  let T := correction M extra
  obtain ⟨L,a,B,hL,b⟩ := corrected_line_of_power_ne_zero snc hd h c extra hp
  obtain ⟨s,hs⟩ := global_generator_of_enoughScalars hK snc r (numerical snc r rat) a hL h B (by
    intro P x
    obtain ⟨z,_,e⟩ := b P x
    exact ⟨_,e⟩)
  let W := Piece.both D i₀
  let v := (B.v W).val (res L le_top s)
  have value (P : Piece E V) (x : P.face.val) :
      ∃ z, CanonicalAt h c x.val z ∧
        SameOrder (ring h x.val) v (z ^ M.logPower extra / P.j (generator P.eqn T)) := by
    obtain ⟨z,hz,ez⟩ := b P x
    have eq := B.natural P W P.le (res L le_top s)
    rw [res_res] at eq
    refine ⟨z,hz,?_⟩
    unfold v
    rw [eq]
    exact hs P x _ ez
  have nz : v ≠ 0 := by
    obtain ⟨_,_,e⟩ := value (Piece.first D i₀) ⟨center D i₀,(first_centers D).mem i₀⟩
    exact e.left
  let d : PowerData K X.functionField M := ⟨c,extra,v,nz,hp⟩
  refine ⟨d,⟨?_,?_⟩,rfl,rfl⟩
  · intro i
    obtain ⟨z,hz,ez⟩ := value (Piece.first D i) ⟨center D i,(first_centers D).mem i⟩
    refine read_order h d (parameter D i) _ hz ez ?_
    have hi : 0 ≤ T i := correction_effective hd extra i
    have he : M.logOrder d.extra i - (M.logPower d.extra : ℤ) = -((T i).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hi]
      change _ = -((M.logPower d.extra : ℤ) - M.logOrder d.extra i)
      rw [neg_sub]
    rw [he,zpow_neg,zpow_natCast]
    exact (exceptional_factor snc h T i).inv
  · intro x
    have ord (P : Piece E V) (hx : x.val ∈ P.face.val) : AtOrder d (ring h x.val) 1 0 := by
      obtain ⟨z,hz,ez⟩ := value P ⟨x.val,hx⟩
      refine read_order h d 1 0 hz ez ?_
      simpa only [inv_one,one_zpow] using (ordinary_factor h T P ⟨x.val,hx⟩ x.property.2).inv
    rcases covers_point V x.val with hu|hv
    · exact ord (Piece.first D i₀) hu
    · exact ord (Piece.second D i₀) hv

/-- Neither coordinates nor the rational section are geometric inputs.
The exponent can be any of the positive denominator-clearing powers. -/
theorem exists_divisor_of_enoughScalars
    (hK : QHD.GoodCharacteristic.EnoughScalars K (Fintype.card ι))
    (snc : D.transverse) (r : ExceptionalFamily f E)
    (rat : Subsingleton (fieldH ρ f 1 (structureModule X))) (i₀ : ι)
    (hd : ∀ i, M.entry i i ≤ -2) (h : Coefficients ρ f) (extra : ℕ)
    (hp : (M.logPower extra : X.functionField) ≠ 0) :
    ∃ d : PowerData K X.functionField M, PowerDivisor D h d ∧ d.extra = extra := by
  letI : Nonempty (firstOpen V).val := ⟨⟨center D i₀,(first_centers D).mem i₀⟩⟩
  obtain ⟨c⟩ := generic_coordinates h (firstOpen V)
  obtain ⟨d,e,_,he⟩ := exists_power_of_enoughScalars hK snc r rat i₀ hd h c extra hp
  exact ⟨d,e,he⟩

theorem exists_power_of_power_ne_zero [Infinite K] (snc : D.transverse) (r : ExceptionalFamily f E)
    (rat : Subsingleton (fieldH ρ f 1 (structureModule X))) (i₀ : ι)
    (hd : ∀ i, M.entry i i ≤ -2) (h : Coefficients ρ f)
    (c : Coordinates K X.functionField) (extra : ℕ)
    (hp : (M.logPower extra : X.functionField) ≠ 0) :
    ∃ d : PowerData K X.functionField M, PowerDivisor D h d ∧
      d.coordinates = c ∧ d.extra = extra :=
  exists_power_of_enoughScalars (QHD.GoodCharacteristic.enoughScalars_of_infinite _)
    snc r rat i₀ hd h c extra hp

theorem exists_divisor_of_power_ne_zero [Infinite K] (snc : D.transverse) (r : ExceptionalFamily f E)
    (rat : Subsingleton (fieldH ρ f 1 (structureModule X))) (i₀ : ι)
    (hd : ∀ i, M.entry i i ≤ -2) (h : Coefficients ρ f) (extra : ℕ)
    (hp : (M.logPower extra : X.functionField) ≠ 0) :
    ∃ d : PowerData K X.functionField M, PowerDivisor D h d ∧ d.extra = extra :=
  exists_divisor_of_enoughScalars (QHD.GoodCharacteristic.enoughScalars_of_infinite _)
    snc r rat i₀ hd h extra hp


/-- Compatibility wrappers for the original characteristic-zero proof. -/
theorem exists_power [CharZero K] (snc : D.transverse) (r : ExceptionalFamily f E)
    (rat : Subsingleton (fieldH ρ f 1 (structureModule X))) (i₀ : ι)
    (hd : ∀ i, M.entry i i ≤ -2) (h : Coefficients ρ f)
    (c : Coordinates K X.functionField) (extra : ℕ) :
    ∃ d : PowerData K X.functionField M, PowerDivisor D h d ∧
      d.coordinates = c ∧ d.extra = extra :=
  exists_power_of_power_ne_zero snc r rat i₀ hd h c extra
    (power_ne_zero_of_charZero (K := K) (M := M) extra)

theorem exists_divisor [CharZero K] (snc : D.transverse) (r : ExceptionalFamily f E)
    (rat : Subsingleton (fieldH ρ f 1 (structureModule X))) (i₀ : ι)
    (hd : ∀ i, M.entry i i ≤ -2) (h : Coefficients ρ f) (extra : ℕ) :
    ∃ d : PowerData K X.functionField M, PowerDivisor D h d ∧ d.extra = extra :=
  exists_divisor_of_power_ne_zero snc r rat i₀ hd h extra
    (power_ne_zero_of_charZero (K := K) (M := M) extra)

end QHD.StacksBridge.OpenCech.Pluri
