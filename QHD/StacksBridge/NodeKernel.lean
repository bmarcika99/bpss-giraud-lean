import QHD.StacksBridge.NodeCut
import QHD.Geometry.ExactDimensions

/-! The kernel of a nonzero normal coordinate at an ordinary crossing.
Adding a neighbouring component drops the degree by one. The resulting
subspace exhausts the kernel, even when the initial line has no sections. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Geometry QHD.Log

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {E : ι → X.IdealSheafData}
    {O S L : X.Modules} {W : ICycle ι}
    [Algebra ℚ K] {H : Type w} [Field H] [Algebra K H] {P : Plane K H}
    {a : RCycle ι} {atlas : Atlas P a} {U U' : X.affineOpens}
    {i j : ι} {M : Intersection ι}

namespace Forest

private theorem lift_multiple {R D B T : Type*} [CommRing R] [AddCommGroup D]
    [AddCommGroup B] [AddCommGroup T] [Module R D] [Module R B] [Module R T]
    (p : D →ₗ[R] T) (q : B →ₗ[R] T) (hq : Function.Surjective q)
    (I : Ideal R) (x : D) (hx : x ∈ I • (⊤ : Submodule R D)) :
    ∃ y ∈ I • (⊤ : Submodule R B), q y = p x := by
  have h : I • (⊤ : Submodule R D) ≤ ((I • (⊤ : Submodule R B)).map q).comap p := by
    refine Submodule.smul_le.mpr fun r hr z _ => ?_
    obtain ⟨y,hy⟩ := hq (p z)
    exact Submodule.mem_comap.mpr
      ⟨r • y,Submodule.smul_mem_smul hr Submodule.mem_top,by rw [map_smul,hy,map_smul]⟩
  exact h hx

variable [O.IsCoherent] [S.IsCoherent] {C : Cover X}

theorem PairLift.map_zero {x : Γ(onComponent E O W i,U.val)}
    (h : PairLift E O W U i j x 0)
    (m : onComponent E O W i ⟶ onComponent E S W i) :
    PairLift E S W U i j (m.app U.val x) 0 := by
  obtain ⟨z,rfl,hz⟩ := h
  have hm : z ∈ (E j).ideal U • (⊤ : Submodule Γ(X,U.val) Γ(twisted E O W,U.val)) := by
    rw [← branch_kernel]
    exact hz
  let p := ((m.val.app (op U.val)).hom).comp (branch E O W U i)
  obtain ⟨y,hy,ey⟩ := lift_multiple p (branch E S W U i)
    (πD_onto E S W (basisCycle i) U) ((E j).ideal U) z hm
  refine ⟨y,ey,?_⟩
  rw [← branch_kernel] at hy
  exact hy

theorem Match.map_zero {x : fieldH ρ f 0 (onComponent E O W i)}
    (h : Match C ρ f E O W i j x 0) (m : onComponent E O W i ⟶ onComponent E S W i) :
    Match C ρ f E S W i j (fieldMap ρ f 0 m x) 0 := by
  have pair (U : X.affineOpens)
      (hU : PairLift E O W U i j (atOpen ρ f _ U.val x)
        (atOpen ρ f (onComponent E O W j) U.val 0)) :
      PairLift E S W U i j (atOpen ρ f _ U.val (fieldMap ρ f 0 m x))
        (atOpen ρ f (onComponent E S W j) U.val 0) := by
    have ho : (show Γ(onComponent E O W j,U.val) from
        atOpen ρ f (onComponent E O W j) U.val 0) = 0 :=
      _root_.map_zero (atOpen ρ f (onComponent E O W j) U.val)
    have hs : (show Γ(onComponent E S W j,U.val) from
        atOpen ρ f (onComponent E S W j) U.val 0) = 0 :=
      _root_.map_zero (atOpen ρ f (onComponent E S W j) U.val)
    obtain ⟨z,hz,hz'⟩ := hU
    have hp : PairLift E O W U i j (atOpen ρ f _ U.val x) 0 :=
      ⟨z,hz,hz'.trans ho⟩
    obtain ⟨y,hy,hy'⟩ := PairLift.map_zero hp m
    have he : (show Γ(onComponent E S W i,U.val) from
        atOpen ρ f _ U.val (fieldMap ρ f 0 m x)) =
        m.app U.val (atOpen ρ f _ U.val x) :=
      atOpen_map ρ f U.val m x
    exact ⟨y,hy.trans he.symm,hy'.trans hs.symm⟩
  exact ⟨pair ⟨C.U,C.affineU⟩ h.1,pair ⟨C.V,C.affineV⟩ h.2⟩

theorem Match.inNode {x : fieldH ρ f 0 (onComponent E O W i)}
    (h : Match C ρ f E O W i j x 0) (U : X.affineOpens)
    (hU : U.val = C.U ∨ U.val = C.V)
    (z : Γ(twisted E O W,U.val)) (hz : branch E O W U i z = atOpen ρ f _ U.val x) :
    InNode E O W i j U z := by
  have hp : PairLift E O W U i j (atOpen ρ f _ U.val x)
      (atOpen ρ f (onComponent E O W j) U.val 0) := by
    rcases hU with he | he
    · have eq : U = ⟨C.U,C.affineU⟩ := Subtype.ext he
      subst U
      exact h.1
    · have eq : U = ⟨C.V,C.affineV⟩ := Subtype.ext he
      subst U
      exact h.2
  have hzero : (show Γ(onComponent E O W j,U.val) from
      atOpen ρ f (onComponent E O W j) U.val 0) = 0 :=
    _root_.map_zero (atOpen ρ f (onComponent E O W j) U.val)
  obtain ⟨q,hq,hq'⟩ := hp
  have hp' : PairLift E O W U i j (branch E O W U i z)
      (branch E O W U j 0) :=
    ⟨q,hq.trans hz.symm,(hq'.trans hzero).trans
      (_root_.map_zero (branch E O W U j)).symm⟩
  have hc := (crossing_iff (E := E) (F := O) (W := W) (U := U) i j z 0).mp hp'
  unfold InNode
  simpa only [sub_zero] using hc

end Forest

private theorem kernel_by_count {D B : Type*} [AddCommGroup D] [AddCommGroup B]
    [Module K D] [Module K B] [FiniteDimensional K D] [FiniteDimensional K B]
    (m : D →ₗ[K] B) (hm : Function.Injective m) (u : B →ₗ[K] K)
    (hz : ∀ x, u (m x) = 0)
    (hu : 0 < Module.finrank K B → ∃ w, u w ≠ 0)
    (d : ℤ) (hs : (Module.finrank K D : ℤ) = max 0 d)
    (ht : (Module.finrank K B : ℤ) = max 0 (d+1)) :
    LinearMap.range m = LinearMap.ker u := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨x,rfl⟩
    exact hz x
  · rw [range_dim_of_injective m hm]
    have h := LinearMap.finrank_range_add_finrank_ker u
    by_cases hp : 0 < Module.finrank K B
    · have hp' := image_pos u (hu hp)
      omega
    · omega

/-- It suffices to test the normal value against the Euler reading on
the opposite branch. There is no independent local vanishing test. -/
theorem RationalPair.zeroAt_of_shared [O.IsCoherent] [S.IsCoherent]
    (C : RationalPair ρ f E O S L atlas) (o : ProjectiveLineRestrictions ρ f E M O 0)
    (hW : 0 ≤ W) (ne : i ≠ j) (hij : M.entry i j = 1)
    (m : onComponent E O W i ⟶ onComponent E S W i)
    (b : fieldH ρ f 0 (onComponent E S W i) →ₗ[K] K)
    (c : fieldH ρ f 0 (onComponent E S W j) →ₗ[K] K)
    (hs : Forest.Shared C.opens ρ f E S W i j (fun x => b x) (fun y => c y))
    (hn : 0 < Module.finrank K (fieldH ρ f 0 (onComponent E O W i)) →
      ∃ w, b (fieldMap ρ f 0 m w) ≠ 0) :
    Forest.ZeroAt C.opens ρ f E O W i j (fun w => b (fieldMap ρ f 0 m w)) := by
  let u := b.comp (fieldMap ρ f 0 m)
  have he := add_nonneg hW (basis_nonneg j)
  letI : FiniteDimensional K (fieldH ρ f 0 (onComponent E O W i)) :=
    (components_finite_of_p1 ρ f E o W i hW).1
  letI : FiniteDimensional K (fieldH ρ f 0 (onComponent E O (W + basisCycle j) i)) :=
    (components_finite_of_p1 ρ f E o _ i he).1
  obtain ⟨g,hg,hmatch⟩ := C.node_inclusion hW ne
  have vanish (x) : u (g x) = 0 :=
    (hs.equal ((hmatch x).map_zero m)).trans (map_zero c)
  have row : M.irow (W + basisCycle j) i = M.irow W i + 1 := by
    simp [Intersection.irow,Pi.add_apply,mul_add,Finset.sum_add_distrib,basisCycle,mul_ite,hij]
  have d := (dimensions_of_p1 ρ f E o hW i).1
  have d' := (dimensions_of_p1 ρ f E o he i).1
  rw [Pi.zero_apply,zero_sub] at d
  rw [Pi.zero_apply,zero_sub,row,show -(M.irow W i + 1) + 1 = -M.irow W i by ring] at d'
  have eq := kernel_by_count g hg u vanish hn (-M.irow W i) d' d
  intro x hx
  have hm : x ∈ LinearMap.ker u := hx
  rw [← eq] at hm
  obtain ⟨y,rfl⟩ := hm
  exact (hmatch y).inNode

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.Forest.Match.map_zero
#print axioms QHD.StacksBridge.OpenCech.Forest.Match.inNode
#print axioms QHD.StacksBridge.OpenCech.RationalPair.zeroAt_of_shared
