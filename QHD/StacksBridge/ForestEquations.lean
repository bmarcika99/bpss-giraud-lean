import QHD.Algebra.ForestGenerators
import QHD.StacksBridge.ResolutionNormality
import QHD.StacksBridge.AffineTwistSections
import QHD.StacksBridge.BranchProjection
import QHD.StacksBridge.AffineLineGenerator
import QHD.StacksBridge.ForestQuotient

/-! # Constructing the component equations by shrinking the two affines

The Cartier configuration already identifies the restriction of each
component ideal to every curve as a twist on the projective line.
Generate this restriction on the polynomial chart, then use leaf
peeling and the determinant trick. Shrinking by the resulting basic
open leaves the entire exceptional part of the affine unchanged.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Stacks.Algebraization Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Algebra CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {U : X.affineOpens} {V : Cover X}

/-- The actual affine scheme-theoretic pair intersections, not a choice
of local coordinates or equations. For an SNC tree of K-rational
curves, the edge quotient is either K or the zero ring. -/
abbrev AffineIntersectionScalars (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (E : ι → X.IdealSheafData) (M : Intersection ι) (U : X.affineOpens) : Prop :=
  ScalarIntersections (adj := M.Adjacent)
    ((scalars X U.val).comp ((baseRingHom A f).comp ρ)) (fun i => (E i).ideal U)

/-- The incidence condition follows from the usual scheme-theoretic
point description of an SNC tree. In particular no algebraic closure
of the base field is used: a crossing must be a K-rational point. -/
theorem AffineIntersectionScalars.of_points
    (dis : Forest.DisjointOffEdges E M)
    (points : ∀ i j, M.Adjacent i j →
      (E i).ideal U ⊔ (E j).ideal U = ⊤ ∨
      ∃ e : Γ(X,U.val) →+* K,
        RingHom.ker e = (E i).ideal U ⊔ (E j).ideal U ∧
        ∀ c : K, e (scalars X U.val (baseRingHom A f (ρ c))) = c) :
    AffineIntersectionScalars ρ f E M U := by
  refine ⟨dis.separated U, ?_⟩
  intro i j edge t
  rcases points i j edge with h | ⟨e, he, hc⟩
  · exact ⟨0, by rw [h]; exact Submodule.mem_top⟩
  · refine ⟨e t, ?_⟩
    rw [← he, RingHom.mem_ker, map_sub]
    change e t - e (scalars X U.val (baseRingHom A f (ρ (e t)))) = 0
    rw [hc, sub_self]

/-- A component ideal has a single generator after inverting a section
which restricts to 1 on every exceptional component in this affine. -/
theorem component_near_forest [IsLocallyNoetherian X] [(structureModule X).IsCoherent]
    (D : CartierConfiguration Y E M) (h : AffineIntersectionScalars ρ f E M U)
    (forest : LeafPeelable M.Adjacent) (charts : ∀ i, (Y i).InChart U.val) (j : ι) :
    ∃ x ∈ (E j).ideal U, ∃ a : Γ(X,U.val),
      (∀ i, a - 1 ∈ (E i).ideal U) ∧
      ∀ t ∈ (E j).ideal U, a*t ∈ Ideal.span {x} := by
  let O := structureModule X
  let F := twisted E O (basisCycle j)
  let p (i : ι) : Γ(F,U.val) →ₗ[Γ(X,U.val)] Γ(onComponent E O (basisCycle j) i,U.val) :=
    ExactSections.onRing (branchπ E O (basisCycle j) i) U.val
  let inc : Γ(F,U.val) →ₗ[Γ(X,U.val)] Γ(X,U.val) :=
    ExactSections.onRing (ComponentEquation.inclusion E j) U.val
  letI : IsNoetherianRing Γ(X,U.val) := IsLocallyNoetherian.component_noetherian U
  letI : IsNoetherian Γ(X,U.val) Γ(F,U.val) :=
    isNoetherian_of_injective inc (inj_app (ComponentEquation.inclusion E j) U.val)
  letI : F.IsQuasicoherent := twisted_qc E O (basisCycle j)
  have ker (i : ι) : LinearMap.ker (p i) =
      (E i).ideal U • (⊤ : Submodule Γ(X,U.val) Γ(F,U.val)) :=
    Forest.branch_kernel E O (basisCycle j) U i
  have cyc (i : ι) : ∃ s : Γ(F,U.val), ∀ t : Γ(F,U.val),
      ∃ b : Γ(X,U.val), p i t = b • p i s := by
    obtain ⟨e⟩ := D.single i j
    obtain ⟨g, hg⟩ := (Y i).generator U (charts i) (-M.entry i j)
    let I := integralCycleIdeal E (basisCycle i)
    letI : (cycleTwist I F).IsQuasicoherent :=
      Stacks.AlgebraicGeometry.IdealPowerComparison.isQuasicoherent_idealPowerMultiple I 1 F
    have he := ShortComplex.shortExact_mk_cokernel_π (C := X.Modules) (cycleTwistι I F)
    have onto : Function.Surjective (p i) := lift_affine he U.property
    obtain ⟨s, hs⟩ := onto ((sectionsIso e U.val).symm g)
    refine ⟨s, fun t => ?_⟩
    obtain ⟨b, hb⟩ := hg (sectionsIso e U.val (p i t))
    refine ⟨b, (sectionsIso e U.val).injective ?_⟩
    rw [map_smul, hs, LinearEquiv.apply_symm_apply]
    exact hb
  obtain ⟨x, a, ha, hmul⟩ := cyclic_near_forest (p := p) h forest ker cyc
  refine ⟨inc x, ?_, a, ha, ?_⟩
  · change inc x ∈ (E j).ideal U
    have hx : inc x ∈ (integralCycleIdeal E (basisCycle j)).ideal U := by
      rw [← idealModule_obj_affine]
      exact x.property
    rwa [ideal_basis] at hx
  · intro t ht
    have ht' : t ∈ (integralCycleIdeal E (basisCycle j)).ideal U := by rwa [ideal_basis]
    rw [← idealModule_obj_affine] at ht'
    let s : Γ(F,U.val) := ⟨t, ht'⟩
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hmul s)
    have eq := congrArg inc hb
    rw [map_smul, map_smul] at eq
    change b * inc x = a*t at eq
    exact Ideal.mem_span_singleton.mpr ⟨b, eq.symm.trans (mul_comm _ _)⟩

private theorem prod_congr_one (I : Ideal Γ(X,U.val)) (a : ι → Γ(X,U.val))
    (h : ∀ i, a i - 1 ∈ I) : (∏ i, a i) - 1 ∈ I := by
  classical
  have aux (s : Finset ι) : (∏ i ∈ s, a i) - 1 ∈ I := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, show a i * (∏ j ∈ s, a j) - 1 =
        a i * ((∏ j ∈ s, a j)-1) + (a i-1) by ring]
      exact I.add_mem (I.mul_mem_left _ ih) (h i)
  exact aux Finset.univ

/-- The common basic open and its equations. -/
theorem equations_near_forest [IsLocallyNoetherian X] [(structureModule X).IsCoherent]
    (D : CartierConfiguration Y E M) (h : AffineIntersectionScalars ρ f E M U)
    (forest : LeafPeelable M.Adjacent) (charts : ∀ i, (Y i).InChart U.val) :
    ∃ r : Γ(X,U.val), (∀ i, r - 1 ∈ (E i).ideal U) ∧
      Nonempty (∀ j, ComponentEquation E j (X.affineBasicOpen r)) := by
  classical
  choose x hx a ha hm using fun j => component_near_forest D h forest charts j
  let r := ∏ j, a j
  let W := X.affineBasicOpen r
  let l : W.val ≤ U.val := X.basicOpen_le r
  let φ : Γ(X,U.val) →+* Γ(X,W.val) := (X.presheaf.map (homOfLE l).op).hom
  letI : Algebra Γ(X,U.val) Γ(X,W.val) := φ.toAlgebra
  letI : IsLocalization.Away r Γ(X,W.val) := U.property.isLocalization_basicOpen r
  have unit : IsUnit (φ r) := by
    change IsUnit (algebraMap Γ(X,U.val) Γ(X,W.val) r)
    exact IsLocalization.Away.algebraMap_isUnit (S := Γ(X,W.val)) r
  refine ⟨r, fun i => prod_congr_one ((E i).ideal U) a (fun j => ha j i), ⟨fun j => ?_⟩⟩
  have hmul (t : Γ(X,U.val)) (ht : t ∈ (E j).ideal U) : r*t ∈ Ideal.span {x j} := by
    obtain ⟨b, hb⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ j)
    change r = a j * b at hb
    rw [hb, mul_comm (a j) b, mul_assoc]
    exact Ideal.mul_mem_left _ _ (hm j t ht)
  have eq : (E j).ideal W = Ideal.span {φ (x j)} := by
    rw [← (E j).map_ideal' (U := W) (V := U) (homOfLE l).op]
    change Ideal.map φ ((E j).ideal U) = _
    refine le_antisymm ?_ ((Ideal.map φ ((E j).ideal U)).span_singleton_le_iff_mem.mpr
      (Ideal.mem_map_of_mem φ (hx j)))
    apply Ideal.map_le_iff_le_comap.mpr
    intro t ht
    change φ t ∈ Ideal.span {φ (x j)}
    apply (Ideal.unit_mul_mem_iff_mem _ unit).mp
    rw [← map_mul, Ideal.mem_span_singleton]
    exact map_dvd φ (Ideal.mem_span_singleton.mp (hmul t ht))
  exact { x := φ (x j), ideal := fun t => by rw [eq, Ideal.mem_span_singleton] }

/-- The basic open removes no point of any exceptional component met
by the original affine. -/
theorem retains_support {r : Γ(X,U.val)} (hr : ∀ i, r - 1 ∈ (E i).ideal U)
    (i : ι) {x : X} (hx : x ∈ U.val) (he : x ∈ (E i).support) :
    x ∈ X.basicOpen r := by
  let p := (U.property.primeIdealOf ⟨x,hx⟩).asIdeal
  have hp : p.IsPrime := (U.property.primeIdealOf ⟨x,hx⟩).isPrime
  apply (U.property.mem_basicOpen_iff_notMem_primeIdealOf ⟨x,hx⟩ r).mpr
  intro h
  have h' : r - 1 ∈ p := (support_iff (E i) U ⟨x,hx⟩).mp he (hr i)
  exact hp.one_notMem (by simpa only [sub_sub_cancel] using p.sub_mem h h')

/-- The inverse image on the actual embedded projective line is unchanged
as an open, not just isomorphic to the previous open. -/
theorem retains_line (D : CartierConfiguration Y E M) {r : Γ(X,U.val)}
    (hr : ∀ i, r - 1 ∈ (E i).ideal U) (i : ι) :
    (Y i).j ⁻¹ᵁ X.basicOpen r = (Y i).j ⁻¹ᵁ U.val := by
  letI : IsClosedImmersion (Y i).j := (Y i).closed
  have h := hr i
  rw [← D.ideal i, (Y i).j.ker_apply, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h
  rw [(Y i).j.preimage_basicOpen, h, Scheme.basicOpen_one]

/-- The original two opens must have the standard traces on the lines.
The equations are constructed, possibly on smaller opens. Properness
keeps those opens a cover because the entire closed fibre is retained. -/
theorem TangentCharts.exists_of_forest [IsLocalRing A] [IsProper f] [IsLocallyNoetherian X]
    [(structureModule X).IsCoherent]
    (D : CartierConfiguration Y E M) (r : ExceptionalFamily f E) (o : LineOpens Y E V)
    (forest : LeafPeelable M.Adjacent)
    (hl : AffineIntersectionScalars ρ f E M (firstOpen V))
    (hr : AffineIntersectionScalars ρ f E M (secondOpen V)) :
    ∃ W : Cover X, Nonempty (TangentCharts Y E M W) := by
  obtain ⟨a, ha, ⟨ga⟩⟩ := equations_near_forest D hl forest o.in_left
  obtain ⟨b, hb, ⟨gb⟩⟩ := equations_near_forest D hr forest o.in_right
  let U' := X.affineBasicOpen a
  let V' := X.affineBasicOpen b
  have cov : U'.val ⊔ V'.val = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, i, g, hi⟩ := specializes_to_component r x
    apply g.mem_open (U'.val ⊔ V'.val).isOpen
    change y ∈ X.basicOpen a ∨ y ∈ X.basicOpen b
    rcases covers_point V y with hu | hv
    · exact Or.inl (retains_support (U := firstOpen V) ha i hu hi)
    · exact Or.inr (retains_support (U := secondOpen V) hb i hv hi)
  let W : Cover X := ⟨U'.val, V'.val, U'.property, V'.property, cov⟩
  refine ⟨W, ⟨{ divisors := D, onU := ga, onV := gb, opens := ?_ }⟩⟩
  refine ⟨fun i => (retains_line D ha i).trans (o.left i),
    fun i => (retains_line D hb i).trans (o.right i), ?_⟩
  intro i j ne x hi hj
  exact retains_support (U := firstOpen V) ha i (o.finite i j ne x hi hj) hi

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.AffineIntersectionScalars.of_points
#print axioms QHD.StacksBridge.OpenCech.component_near_forest
#print axioms QHD.StacksBridge.OpenCech.equations_near_forest
#print axioms QHD.StacksBridge.OpenCech.retains_line
#print axioms QHD.StacksBridge.OpenCech.TangentCharts.exists_of_forest
