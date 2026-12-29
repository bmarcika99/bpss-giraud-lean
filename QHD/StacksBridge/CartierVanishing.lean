import QHD.StacksBridge.IntrinsicIntersectionSequence
import QHD.StacksBridge.DegreeZeroLifting

/-! # Rationality and lifting before choosing affine line charts

The twist of the structure sheaf is the ideal itself. Its Picard class
is available for every effective cycle, so no local equation or
transversality argument is needed to compute its component restrictions.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Cohomology.FormalFunctions Stacks.AlgebraicGeometry.CoherenceCriteria
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry OpenCech

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {B T : ICycle ι}

namespace CartierConfiguration

variable (D : CartierConfiguration Y E M) [(structureModule X).IsCoherent]

include D in
theorem ideal_twists : ComponentTwists Y E M (structureModule X) 0 := by
  intro B i hb
  obtain ⟨b,hb'⟩ := Pluri.ideal_class D B hb
  have e := (Y i).component_iso (E := E) (i := i) (F := structureModule X)
    (W := B) (D.ideal i) (Iso.refl _) b
  rw [hb',map_neg,D.degree_cycleClass] at e
  simpa only [Pi.zero_apply,zero_sub] using e

include D in
theorem ideal_layers : LayersFinite ρ f E (structureModule X) :=
  layers_finite_of_components ρ f E _ (components_finite_of_p1 ρ f E D.ideal_twists.restrictions)

variable [IsLocalRing A] [IsNoetherianRing A] [IsProper f] (r : ExceptionalFamily f E)

include r D in
/-- Surjectivity onto the actual finite-cycle quotient, even for
nonreduced T. Only the sum B + T needs to be anti-nef. -/
theorem lift_cycle (rat : M.RationalNumerical) (hb : 0 ≤ B) (ht : 0 ≤ T)
    (hn : ∀ i, M.irow (B + T) i ≤ 0) :
    Function.Surjective (restriction ρ f E (structureModule X) B T) := by
  let O := structureModule X
  have v := dimensions_valid ρ f E O r D.ideal_layers
  have l := dimensions_line ρ f E r D.ideal_twists.restrictions
  have h := CycleDimensions.vanishing_of_nef v l rat (add_nonneg hb ht) hn
  letI : FiniteDimensional K (fieldH ρ f 0 (onCycle E O B T)) :=
    (block_finite ρ f E O D.ideal_layers hb ht).1
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have e := CycleDimensions.full_image v hb ht h
  change (Module.finrank K (LinearMap.range (restriction ρ f E O B T)) : ℤ) =
    (Module.finrank K (fieldH ρ f 0 (onCycle E O B T)) : ℤ) at e
  exact_mod_cast e

include D in
/-- Restricting the constant one is nonzero on every embedded line. -/
theorem unit_nonzero (i : ι) :
    restriction ρ f E (structureModule X) 0 (basisCycle i) (Pluri.oneSection ρ f E) ≠ 0 := by
  let O := structureModule X
  let p := (Y i).j (pLine_evalPoint K 0)
  have hp : p ∈ ((E i).support : Set X) := by
    rw [D.support_range i]
    exact ⟨_,rfl⟩
  obtain ⟨W,hw,hpW,_⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := p) (by simp)
  let V : X.affineOpens := ⟨W,hw⟩
  intro hz
  let s := Pluri.oneSection ρ f E
  let x := atOpen ρ f (twisted E O 0) V.val s
  have hx := Pluri.project_on (E := E) i V.val s
  rw [show restriction ρ f E O 0 (basisCycle i) s = 0 from hz,map_zero] at hx
  let m := cycleTwistι (integralCycleIdeal E (basisCycle i)) (twisted E O 0)
  have he := (exact_app (ShortComplex.shortExact_mk_cokernel_π (C := X.Modules) m)
    V.val x).mp hx.symm
  letI : O.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent _
  obtain ⟨t,ht⟩ := (iterated_image (F := O) (integralCycleIdeal E (basisCycle i))
    (integralCycleIdeal E 0) V.val x).mp he
  have h1 : (cycleTwistι (integralCycleIdeal E 0) O).app V.val x =
      (1 : Γ(X,V.val)) := Pluri.one_on (ρ := ρ) (f := f) (E := E) V.val
  have hmem : (1 : Γ(X,V.val)) ∈
      (integralCycleIdeal E (basisCycle i) * integralCycleIdeal E 0).ideal V :=
    (IntrinsicIntersection.ideal_value _ V 1).mp ⟨t,ht.trans h1⟩
  rw [integralCycleIdeal_zero,mul_one,ideal_basis] at hmem
  exact (V.property.primeIdealOf ⟨p,hpW⟩).isPrime.one_notMem
    ((CodimOne.support_iff (E i) V ⟨p,hpW⟩).mp hp hmem)

end CartierConfiguration

/-- An effective cycle with arbitrarily large positive restriction degrees,
still anti-nef after adding the specified cycle T. -/
theorem exists_trace_cycle (M : Intersection ι) (T : ICycle ι) (n : ℕ) :
    ∃ B : ICycle ι, 0 ≤ B ∧ (∀ i, (n : ℤ) < -M.irow B i) ∧
      ∀ i, M.irow (B + T) i ≤ 0 := by
  obtain ⟨b,hb⟩ := M.row_surjective
    (fun i => ((-(n : ℤ) - 1 - max 0 (M.irow T i) : ℤ) : ℚ))
  obtain ⟨B,hB⟩ := M.feasible_bound_exists b
  have h (i : ι) : M.irow B i ≤ -(n : ℤ) - 1 - max 0 (M.irow T i) := by
    have e := hB i
    rw [M.row_sub,M.row_cast,hb] at e
    have e' : ((M.irow B i : ℤ) : ℚ) ≤
        (((-(n : ℤ) - 1 - max 0 (M.irow T i)) : ℤ) : ℚ) :=
      sub_nonpos.mp e
    exact (Int.cast_le (R := ℚ)).mp e'
  have hn (i : ι) : M.row (castCycle B) i ≤ 0 := by
    rw [M.row_cast]
    exact_mod_cast (show M.irow B i ≤ 0 by have := h i; omega)
  refine ⟨B,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · have a : (0 : ℚ) ≤ (B i : ℚ) := M.cone_nonneg _ hn i
    change (0 : ℤ) ≤ B i
    exact_mod_cast a
  · have := h i
    omega
  · have e : M.irow (B + T) i = M.irow B i + M.irow T i := by
      simp only [Intersection.irow,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    have := h i
    omega

/-- No ABC construction, node count, chart data or cotangent
hypotheses enter the rationality criterion. -/
theorem resolution_rational_iff_cartier [IsLocalRing A] [IsNoetherianRing A] [IsProper f]
    (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M) :
    M.RationalNumerical ↔ Subsingleton (fieldH ρ f 1 (structureModule X)) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  let O := structureModule X
  have v := dimensions_valid ρ f E O r D.ideal_layers
  have l := dimensions_line ρ f E r D.ideal_twists.restrictions
  letI : FiniteDimensional K (fieldH ρ f 1 (twisted E O 0)) :=
    twisted_finite ρ f E O r D.ideal_layers (B := 0) le_rfl
  letI : FiniteDimensional K (fieldH ρ f 1 O) :=
    Module.Finite.equiv (fieldEquiv ρ f 1 (Pluri.origin E O))
  constructor
  · intro rat
    have h := CycleDimensions.vanishing_of_nef v l rat (B := 0) le_rfl
      (fun i => le_of_eq (CycleDimensions.irow_origin M i))
    rw [dimensions_origin] at h
    exact Module.finrank_zero_iff.mp (show hDim ρ f 1 O = 0 by omega)
  · intro hz
    refine CycleDimensions.rational v l ?_ ?_
    · rw [dimensions_origin,show hDim ρ f 1 O = 0 from Module.finrank_zero_iff.mpr hz,
        Int.ofNat_zero]
    · intro T ht hn
      letI := (block_finite ρ f E O D.ideal_layers (B := 0) le_rfl ht).1
      exact image_pos (restriction ρ f E O 0 T)
        (restriction_witness ρ f E O (fun i => ⟨_,D.unit_nonzero i⟩) T ht hn)

end QHD.StacksBridge
