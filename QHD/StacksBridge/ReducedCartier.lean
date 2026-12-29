import QHD.StacksBridge.CartierVanishing
import QHD.StacksBridge.ForestSections

/-! # Detection on a reduced union of Cartier lines

Work in O(-B) for any effective B. Vanishing on distinct components
can be imposed successively because a nonzero function on an integral
line acts injectively on every line bundle. No simultaneous system of
local equations, affine frame, or incidence hypothesis is used.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Geometry IntrinsicIntersection Forest

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {B T : ICycle ι} {U : X.affineOpens} {i j : ι}

namespace CartierTrace

abbrev inRing (E : ι → X.IdealSheafData) (B : ICycle ι) (U : X.affineOpens) :
    Γ(twisted E (structureModule X) B,U.val) →ₗ[Γ(X,U.val)] Γ(X,U.val) :=
  ExactSections.onRing (cycleTwistι (integralCycleIdeal E B) (structureModule X)) U.val

variable [(structureModule X).IsCoherent]

theorem cut_iff (hb : 0 ≤ B) (ht : 0 ≤ T) (U : X.affineOpens)
    (x : Γ(twisted E (structureModule X) B,U.val)) :
    (πD E (structureModule X) B T).app U.val x = 0 ↔
      inRing E B U x ∈ (integralCycleIdeal E (B + T)).ideal U := by
  let O := structureModule X
  letI : O.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent _
  let m := cycleTwistι (integralCycleIdeal E T) (twisted E O B)
  rw [ideal_add_effective E hb ht]
  exact (exact_app (ShortComplex.shortExact_mk_cokernel_π (C := X.Modules) m) U.val x).trans
    ((iterated_image (F := O) (integralCycleIdeal E T) (integralCycleIdeal E B) U.val x).trans
      (ideal_value _ U _))

/-- A trivialization on a small patch has precisely the component
ideal as annihilator. The proof also covers negative degrees. -/
theorem local_basis (D : CartierConfiguration Y E M) (hb : 0 ≤ B)
    (hU : (Y i).InChart U.val) :
    ∃ z : Γ(onComponent E (structureModule X) B i,U.val),
      (∀ y : Γ(onComponent E (structureModule X) B i,U.val),
        ∃ c : Γ(X,U.val), y = c • z) ∧
      ∀ c : Γ(X,U.val), c • z = 0 ↔ c ∈ (E i).ideal U := by
  let L := Y i
  let n := (0 : ICycle ι) i - M.irow B i
  obtain ⟨e⟩ := D.ideal_twists B i hb
  obtain ⟨w⟩ := L.shift_exists U.property hU (-n) n
  obtain ⟨z,hz,hg⟩ := L.dual_exists U.property hU n w.gen w.cyclic
  let a := sectionsIso e U.val
  refine ⟨a.symm z,?_,?_⟩
  · intro y
    obtain ⟨c,hc⟩ := hg (a y)
    refine ⟨c,a.injective ?_⟩
    rw [map_smul,LinearEquiv.apply_symm_apply,hc]
  · intro c
    have eq : c • a.symm z = 0 ↔ c • z = 0 := by
      constructor
      · intro h
        have h' := congrArg a h
        rw [map_smul,LinearEquiv.apply_symm_apply,map_zero] at h'
        exact h'
      · intro h
        rw [← map_smul,h,map_zero]
    rw [eq,hz.annihilator,← D.ideal i,(Y i).j.ker_apply,RingHom.mem_ker] <;> rfl

variable [IsLocalRing A]

/-- Divide out the extra component j. The multiplier can be any
element of I_j outside I_i. No principal generator is needed. -/
private theorem cancel_patch (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) (hb : 0 ≤ B) (ne : i ≠ j)
    (hU : (Y i).InChart U.val)
    (y : Γ(twisted E (structureModule X) (B + basisCycle j),U.val))
    (h : inRing E (B + basisCycle j) U y ∈ (integralCycleIdeal E (B + basisCycle i)).ideal U) :
    branch E (structureModule X) (B + basisCycle j) U i y = 0 := by
  let C := B + basisCycle j
  let O := structureModule X
  let q := branch E O C U i
  by_cases hn : Nonempty ((Y i).j ⁻¹ᵁ U.val)
  · obtain ⟨hp,hd⟩ := affine_prime_distinct r D neg ne U hn
    obtain ⟨a,ha,ha'⟩ := Set.not_subset.mp (show ¬ ((E j).ideal U : Set Γ(X,U.val)) ⊆
      ((E i).ideal U : Set Γ(X,U.val)) from hd)
    have hc : 0 ≤ C := add_nonneg hb (basis_nonneg j)
    have hq : q (a • y) = 0 := by
      apply (cut_iff hc (basis_nonneg i) U _).mpr
      rw [map_smul,smul_eq_mul]
      have he : integralCycleIdeal E (C + basisCycle i) =
          E j * integralCycleIdeal E (B + basisCycle i) := by
        rw [show C + basisCycle i = (B + basisCycle i) + basisCycle j by
          unfold C; abel,ideal_add_effective E (add_nonneg hb (basis_nonneg i))
            (basis_nonneg j),ideal_basis]
      rw [he]
      exact Ideal.mul_mem_mul ha h
    obtain ⟨z,gen,ann⟩ := local_basis (U := U) D hc hU
    obtain ⟨c,hc'⟩ := gen (q y)
    rw [map_smul,hc',← mul_smul] at hq
    exact hc'.trans ((ann c).mpr ((hp.mem_or_mem ((ann _).mp hq)).resolve_left ha'))
  · obtain ⟨e⟩ := D.ideal_twists C i (add_nonneg hb (basis_nonneg j))
    apply (sectionsIso e U.val).injective
    exact Subtype.ext (funext fun p => False.elim (hn ⟨p⟩))

theorem combine (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) (hb : 0 ≤ B) (ne : i ≠ j)
    (U : X.affineOpens) (t : Γ(X,U.val))
    (hi : t ∈ (integralCycleIdeal E (B + basisCycle i)).ideal U)
    (hj : t ∈ (integralCycleIdeal E (B + basisCycle j)).ideal U) :
    t ∈ (integralCycleIdeal E (B + basisCycle j + basisCycle i)).ideal U := by
  let O := structureModule X
  let C := B + basisCycle j
  obtain ⟨y,hy⟩ := (ideal_value (integralCycleIdeal E C) U t).mpr hj
  change inRing E C U y = t at hy
  rw [← hy]
  apply (cut_iff (add_nonneg hb (basis_nonneg j)) (basis_nonneg i) U y).mp
  apply TopCat.Presheaf.IsSheaf.section_ext (onComponent E O C i).isSheaf
  intro p hp
  obtain ⟨W,hw,hpw,hc⟩ := small_affine_chart (Y i) U ⟨p,hp⟩
  refine ⟨W.val,hw,hpw,?_⟩
  change res (onComponent E O C i) hw ((branchπ E O C i).app U.val y) =
    res (onComponent E O C i) hw 0
  rw [map_zero,← app_res]
  apply cancel_patch r D neg hb ne (U := W) hc
  change (cycleTwistι (integralCycleIdeal E C) O).app W.val
    (res (twisted E O C) hw y) ∈ _
  rw [app_res]
  change (cycleTwistι (integralCycleIdeal E C) O).app U.val y = t at hy
  rw [hy]
  let I := integralCycleIdeal E (B + basisCycle i)
  let φ : Γ(X,U.val) →+* Γ(X,W.val) :=
    (X.presheaf.map (homOfLE hw).op).hom
  rw [← I.map_ideal' (U := W) (V := U) (homOfLE hw).op]
  change φ t ∈ Ideal.map φ (I.ideal U)
  exact Ideal.mem_map_of_mem φ hi

/-- On a reduced union, intersecting all the ideals I_(B+i) inside
I_B gives I_(B+T). Repeated components are excluded at the induction step. -/
theorem reduced_membership (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) (U : X.affineOpens) (t : Γ(X,U.val))
    (red : ReducedBlock T) (hb : 0 ≤ B)
    (base : t ∈ (integralCycleIdeal E B).ideal U)
    (h : ∀ i, 0 < T i → t ∈ (integralCycleIdeal E (B + basisCycle i)).ideal U) :
    t ∈ (integralCycleIdeal E (B + T)).ideal U := by
  suffices aux : ∀ S : ICycle ι, 0 ≤ S → ReducedBlock S →
      ∀ A : ICycle ι, 0 ≤ A → t ∈ (integralCycleIdeal E A).ideal U →
      (∀ i, 0 < S i → t ∈ (integralCycleIdeal E (A + basisCycle i)).ideal U) →
      t ∈ (integralCycleIdeal E (A + S)).ideal U from
    aux T red.effective red B hb base h
  refine induction_by_bumps (fun S => ReducedBlock S →
    ∀ A : ICycle ι, 0 ≤ A → t ∈ (integralCycleIdeal E A).ideal U →
    (∀ i, 0 < S i → t ∈ (integralCycleIdeal E (A + basisCycle i)).ideal U) →
    t ∈ (integralCycleIdeal E (A + S)).ideal U) ?_ ?_
  · intro _ A _ ht _
    rwa [add_zero]
  · intro S j hs ih hd A ha _ hall
    have hj : 0 < bump S j j := by
      rw [bump_eq_add_basis,Pi.add_apply,basisCycle_same]
      have : 0 ≤ S j := hs j
      omega
    have hr : ReducedBlock S := by
      intro i
      have hh := hd i
      have hh' := le_bump S j i
      have hn : 0 ≤ S i := hs i
      change S i ≤ bump S j i at hh'
      omega
    have eq : A + bump S j = A + basisCycle j + S := by rw [bump_eq_add_basis]; abel
    rw [eq]
    apply ih hr (A + basisCycle j) (add_nonneg ha (basis_nonneg j)) (hall j hj)
    intro i hi
    have ne : i ≠ j := by
      intro e
      subst i
      have h' := hd j
      rw [bump_eq_add_basis,Pi.add_apply,basisCycle_same] at h'
      omega
    exact combine r D neg ha ne U t (hall i (hi.trans_le (le_bump S j i))) (hall j hj)

theorem detect (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) (hb : 0 ≤ B) (red : ReducedBlock T)
    (U : X.affineOpens) (x : Γ(onCycle E (structureModule X) B T,U.val))
    (h : ∀ i : Piece T, (toPiece E (structureModule X) B red.effective i.property).app U.val x = 0) :
    x = 0 := by
  let O := structureModule X
  obtain ⟨y,rfl⟩ := πD_onto E O B T U x
  apply (cut_iff hb red.effective U y).mpr
  apply reduced_membership r D neg U _ red hb
  · exact (ideal_value (integralCycleIdeal E B) U _).mp ⟨y,rfl⟩
  · intro i hi
    apply (cut_iff hb (basis_nonneg i) U y).mp
    rw [← piece_apply (U := U) red.effective hi]
    exact h ⟨i,hi⟩

theorem detect_global (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) (hb : 0 ≤ B) (red : ReducedBlock T)
    (x : fieldH ρ f 0 (onCycle E (structureModule X) B T))
    (h : ∀ i : Piece T, Forest.read ρ f E (structureModule X) B red i x = 0) : x = 0 := by
  let O := structureModule X
  let G := onCycle E O B T
  apply (atZero ρ f G).injective
  rw [map_zero]
  change (atZero ρ f G x : Γ(G,⊤)) = 0
  apply TopCat.Presheaf.IsSheaf.section_ext G.isSheaf
  intro p hp
  obtain ⟨W,hw,hpW,l⟩ := exists_isAffineOpen_mem_and_subset hp
  refine ⟨W,l,hpW,?_⟩
  change res G (le_top : W ≤ ⊤) (atZero ρ f G x) = res G (le_top : W ≤ ⊤) 0
  rw [map_zero]
  apply CartierTrace.detect r D neg hb red ⟨W,hw⟩
  intro i
  have he := atOpen_map ρ f W (toPiece E O B red.effective i.property) x
  change atOpen ρ f _ W (Forest.read ρ f E O B red i x) =
    (toPiece E O B red.effective i.property).app W (atOpen ρ f G W x) at he
  rw [h i,map_zero] at he
  exact he.symm

end CartierTrace
end QHD.StacksBridge.OpenCech
