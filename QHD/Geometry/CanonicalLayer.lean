import QHD.Geometry.CycleFlag

/-! # The subquotient of two successive cuts

Only the map on the smaller ambient subspace is intrinsic. A linear
retraction lets us use the existing interface on the ambient space.
The coefficient space stays in the universe of the section module. -/

noncomputable section

namespace QHD.Geometry.CycleFlag
open QHD.Numerical

universe u v
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {K : Type u} [Field K]

theorem layer_exists (B : CycleFlag ι K) (D : ICycle ι) (i : ι) :
    ∃ V : ModuleCat.{u} K, Nonempty (B.Layer D i V) := by
  let T := B.cut D
  let N := (B.cut (bump D i)).comap T.subtype
  obtain ⟨p,hp⟩ := T.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr T.subtype_injective)
  have he (x : T) : p (x : B.space) = x := LinearMap.congr_fun hp x
  refine ⟨ModuleCat.of K (T ⧸ N),⟨⟨N.mkQ.comp p,?_,?_⟩⟩⟩
  · intro y
    obtain ⟨x,hx⟩ := N.mkQ_surjective y
    refine ⟨x.val,x.property,?_⟩
    change N.mkQ (p x.val) = y
    rw [he,hx]
  · intro x hx
    let y : T := ⟨x,hx⟩
    change y ∈ N ↔ N.mkQ (p y.val) = 0
    rw [he,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]

end QHD.Geometry.CycleFlag

#print axioms QHD.Geometry.CycleFlag.layer_exists
