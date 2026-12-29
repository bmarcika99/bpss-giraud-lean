import QHD.Geometry.CycleFlag

/-! # Čech cokernels under restriction to closed cycles -/

noncomputable section

namespace QHD.Geometry
open QHD.Numerical

universe u v
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {K : Type u} [Field K]
    {U V : CycleFlag ι K} {D : ICycle ι} {H G : ModuleCat.{u} K}

/-- The kernel of restriction on H¹ consists of classes represented
by sections on the overlap with the additional vanishing D. -/
theorem FlagMap.descend (δ : FlagMap U V) (h : 0 ≤ D)
    (q : V.space →ₗ[K] H) (exactq : Function.Exact δ.map q)
    (ontoq : Function.Surjective q) (p : H →ₗ[K] G) (ontop : Function.Surjective p)
    (lift : ∀ y, p y = 0 ↔ ∃ z ∈ V.cut D, q z = y) :
    ∃ b : V.piece D →ₗ[K] G,
      Function.Exact (δ.reduce h) b ∧ Function.Surjective b ∧
        ∀ x, b (V.project D x) = p (q x) := by
  have hk : V.cut D ≤ LinearMap.ker (p.comp q) := by
    intro x hx
    exact LinearMap.mem_ker.mpr ((lift _).mpr ⟨x,hx,rfl⟩)
  let b := (V.cut D).liftQ (p.comp q) hk
  have hb (x : V.space) : b (V.project D x) = p (q x) := rfl
  refine ⟨b,?_,?_,hb⟩
  · intro y
    constructor
    · obtain ⟨x,rfl⟩ := V.onto D y
      rw [hb,lift]
      rintro ⟨z,hz,he⟩
      have hh : q (x-z) = 0 := by rw [map_sub,he,sub_self]
      obtain ⟨w,hw⟩ := (exactq _).mp hh
      refine ⟨U.project D w,?_⟩
      rw [δ.reduce_project,hw,map_sub,(V.kill D z).mpr hz,sub_zero]
    · rintro ⟨x,rfl⟩
      obtain ⟨w,rfl⟩ := U.onto D x
      rw [δ.reduce_project,hb,(exactq _).mpr ⟨w,rfl⟩,map_zero]
  · intro g
    obtain ⟨y,rfl⟩ := ontop g
    obtain ⟨x,rfl⟩ := ontoq y
    exact ⟨V.project D x,hb x⟩

end QHD.Geometry

#print axioms QHD.Geometry.FlagMap.descend
