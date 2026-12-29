import QHD.Geometry.TraceScalars
import QHD.StacksBridge.ReducedCartier
import QHD.StacksBridge.IntrinsicIntersectionLength

/-! # Lifting prescribed sections simultaneously from all exceptional lines

Numerical rationality supplies the strict dimension inequality on the
reduced cycle. Once the directions generate at the crossings, every
coefficient is nonzero. The final lift is on X itself.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions Stacks.AlgebraicGeometry.CoherenceCriteria
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge.OpenCech.CartierTrace
open QHD.Numerical QHD.Geometry IntrinsicIntersection Forest

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {B : ICycle ι} {U : X.affineOpens} {i j : ι}

abbrev Trace (ρ : K →+* A) (f : X ⟶ Spec (.of A)) (E : ι → X.IdealSheafData)
    (B : ICycle ι) (i : ι) := fieldH ρ f 0 (onComponent E (structureModule X) B i)

abbrev onPatch (s : Trace ρ f E B i) (U : X.affineOpens) :
    Γ(onComponent E (structureModule X) B i,U.val) :=
  atOpen ρ f _ U.val s

/-- The given section is a basis on some affine neighborhood of the
point. This condition refers to just one component at a time. -/
def BasisNear (E : ι → X.IdealSheafData) (B : ICycle ι) (i : ι)
    (s : Trace ρ f E B i) (x : X) : Prop :=
  ∃ U : X.affineOpens, x ∈ U.val ∧
    (∀ y : Γ(onComponent E (structureModule X) B i,U.val),
      ∃ a : Γ(X,U.val), y = a • onPatch s U) ∧
    ∀ a : Γ(X,U.val), a • onPatch s U = 0 → a ∈ (E i).ideal U

variable [IsLocalRing A] [IsNoetherianRing A] [IsProper f] [(structureModule X).IsCoherent]

theorem edge_point (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) (e : M.Adjacent i j) :
    ∃ x : X, x ∈ (E i).support ∧ x ∈ (E j).support := by
  obtain ⟨C,_,_⟩ := r.exists_cover_containing_crossings D neg
  obtain ⟨_,hd,_⟩ := length_eq r D neg e.1 C
  by_contra bad
  have h : E i ⊔ E j = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff,Scheme.IdealSheafData.support_sup]
    exact le_bot_iff.mp (fun x hx => False.elim (bad ⟨x,hx.1,hx.2⟩))
  let O := structureModule X
  letI : O.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent _
  have z : IsZero (target (E i) (E j)) := by
    unfold target middle
    rw [h,← Scheme.IdealSheafData.one_eq_top]
    exact unit_quotient_zero O
  have hz := (finite01_zero ρ f z).2.1
  rw [hz,Int.ofNat_zero] at hd
  exact e.2.ne hd

/-- A section vanishing on j cannot generate on i at their common point. -/
theorem incompatible {s : Trace ρ f E B i} {x : X}
    (near : BasisNear E B i s x) (hi : x ∈ (E i).support) (hj : x ∈ (E j).support)
    (z : fieldH ρ f 0 (twisted E (structureModule X) B)) {c : K} (hc : c ≠ 0)
    (hz : restriction ρ f E (structureModule X) B (basisCycle i) z = c • s)
    (zero : restriction ρ f E (structureModule X) B (basisCycle j) z = 0) : False := by
  obtain ⟨W,hx,gen,ann⟩ := near
  let O := structureModule X
  let L := twisted E O B
  let y : Γ(L,W.val) := atOpen ρ f L W.val z
  let q := branch E O B W i
  let t : Γ(onComponent E O B i,W.val) := atOpen ρ f _ W.val s
  let σ : K →+* Γ(X,W.val) := (scalars X W.val).comp ((baseRingHom A f).comp ρ)
  have he : q y = σ c • t := by
    have a := atOpen_map ρ f W.val (πD E O B (basisCycle i)) z
    change atOpen ρ f _ W.val (restriction ρ f E O B (basisCycle i) z) = q y at a
    rw [hz,map_smul] at a
    exact a.symm
  have hy : y ∈ (E j).ideal W • (⊤ : Submodule Γ(X,W.val) Γ(L,W.val)) := by
    rw [← Forest.branch_kernel E O B W j]
    apply LinearMap.mem_ker.mpr
    have a := atOpen_map ρ f W.val (πD E O B (basisCycle j)) z
    change atOpen ρ f _ W.val (restriction ρ f E O B (basisCycle j) z) =
      branch E O B W j y at a
    rw [zero,map_zero] at a
    exact a.symm
  have factor : ∃ a ∈ (E j).ideal W, q y = a • t := by
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro a ha w _
      obtain ⟨b,hb⟩ := gen (q w)
      refine ⟨a*b,Ideal.mul_mem_right _ _ ha,?_⟩
      change q w = b • t at hb
      rw [map_smul,hb,mul_smul]
    · rintro a b ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
      exact ⟨u+v,((E j).ideal W).add_mem hu hv,by rw [map_add,eu,ev,add_smul]⟩
  obtain ⟨a,ha,ea⟩ := factor
  have hm : σ c - a ∈ (E i).ideal W := by
    apply ann
    change (σ c - a) • t = 0
    rw [sub_smul,← he,ea,sub_self]
  let p := W.property.primeIdealOf ⟨x,hx⟩
  have hi' : σ c - a ∈ p.asIdeal := (CodimOne.support_iff (E i) W ⟨x,hx⟩).mp hi hm
  have hj' : a ∈ p.asIdeal := (CodimOne.support_iff (E j) W ⟨x,hx⟩).mp hj ha
  have hu : σ c ∈ p.asIdeal := by simpa only [sub_add_cancel] using p.asIdeal.add_mem hi' hj'
  apply p.isPrime.one_notMem
  simpa only [← map_mul,inv_mul_cancel₀ hc,map_one] using p.asIdeal.mul_mem_left (σ (c⁻¹)) hu

theorem dimension_gap [Nonempty ι] (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (rat : M.RationalNumerical) (hb : 0 ≤ B) (hn : ∀ i, M.irow B i ≤ 0) :
    (∑ i, Module.finrank K (Trace ρ f E B i)) <
      Module.finrank K (fieldH ρ f 0 (onCycle E (structureModule X) B (uniformCycle ι 1))) +
        Fintype.card ι := by
  let T := uniformCycle ι 1
  let O := structureModule X
  have ht : 0 ≤ T := uniform_nonneg 1
  have ht' : T ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    intro e
    simpa [T,uniformCycle] using congrFun e i
  let d : ICycle ι := fun i => -M.irow B i
  have sum : ((∑ i, Module.finrank K (Trace ρ f E B i) : ℕ) : ℤ) =
      (∑ i, d i) + (Fintype.card ι : ℤ) := by
    have hi (i : ι) : (Module.finrank K (Trace ρ f E B i) : ℤ) = d i + 1 := by
      have e := (dimensions_of_p1 ρ f E D.ideal_twists.restrictions hb i).1
      rw [Pi.zero_apply,zero_sub,max_eq_right (by have := hn i; omega : 0 ≤ -M.irow B i + 1)] at e
      exact e
    simp only [Nat.cast_sum,hi,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_one]
  have v := dimensions_valid ρ f E O r D.ideal_layers
  have l := dimensions_line ρ f E r D.ideal_twists.restrictions
  have eu := (CycleDimensions.lineData v l B hb).euler_formula T ht
  change 2 * ((hDim ρ f 0 (onCycle E O B T) : ℤ) - hDim ρ f 1 (onCycle E O B T)) =
    M.eulerTwice (fun i => (0 : ICycle ι) i - M.irow B i) T at eu
  have deg : Intersection.degreeSum T (fun i => (0 : ICycle ι) i - M.irow B i) =
      ∑ i, d i := by simp [T,uniformCycle,Intersection.degreeSum,d]
  rw [Intersection.eulerTwice,deg] at eu
  have hn' := rat T ht ht'
  change (∑ i, Module.finrank K (Trace ρ f E B i)) < hDim ρ f 0 (onCycle E O B T) + Fintype.card ι
  omega

theorem interpolate [Nonempty ι] (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) (conn : M.CutConnected) (rat : M.RationalNumerical)
    (hb : 0 ≤ B) (hn : ∀ i, M.irow B i ≤ 0)
    (ht : ∀ i, M.irow (B + uniformCycle ι 1) i ≤ 0)
    (s : ∀ i, Trace ρ f E B i)
    (good : ∀ i j, M.Adjacent i j → ∀ x : X, x ∈ (E i).support →
      x ∈ (E j).support → BasisNear E B i (s i) x) :
    ∃ (z : fieldH ρ f 0 (twisted E (structureModule X) B)) (c : ι → K),
      (∀ i, c i ≠ 0) ∧ ∀ i, restriction ρ f E (structureModule X) B (basisCycle i) z = c i • s i := by
  let O := structureModule X
  let T := uniformCycle ι 1
  have red : ReducedBlock T := fun i => Or.inr (by simp [T,uniformCycle])
  let pt (i : ι) : Piece T := ⟨i,by simp [T,uniformCycle]⟩
  let p (i : ι) : fieldH ρ f 0 (onCycle E O B T) →ₗ[K] Trace ρ f E B i :=
    Forest.read ρ f E O B red (pt i)
  letI : ∀ i, FiniteDimensional K (Trace ρ f E B i) :=
    fun i => (components_finite_of_p1 ρ f E D.ideal_twists.restrictions B i hb).1
  letI : FiniteDimensional K (fieldH ρ f 0 (onCycle E O B T)) :=
    (block_finite ρ f E O D.ideal_layers hb red.effective).1
  have joint (x : fieldH ρ f 0 (onCycle E O B T)) (h : ∀ i, p i x = 0) : x = 0 :=
    detect_global r D neg hb red x (fun i => h i.val)
  obtain ⟨x,c,hc,hx⟩ := trace_scalars (K := K) (G := fieldH ρ f 0 (onCycle E O B T))
    (N := fun i => Trace ρ f E B i) p s joint
    (dimension_gap r D rat hb hn)
  obtain ⟨z,hz⟩ := D.lift_cycle r rat hb red.effective ht x
  have he (i : ι) : restriction ρ f E O B (basisCycle i) z = c i • s i := by
    have e : p i (restriction ρ f E O B T z) = restriction ρ f E O B (basisCycle i) z :=
      fieldMap_composite ρ f 0 (factor_eq E O B red.effective (pt i).property) z
    rw [hz,hx i] at e
    exact e.symm
  refine ⟨z,c,trace_scalars_nonzero conn hc ?_,he⟩
  intro i j e hi hj
  obtain ⟨w,hw,hw'⟩ := edge_point r D neg e
  exact incompatible (good i j e w hw hw') hw hw' z hi (he i) (by rw [he,hj,zero_smul])

end QHD.StacksBridge.OpenCech.CartierTrace
