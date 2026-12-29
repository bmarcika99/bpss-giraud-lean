import QHD.Geometry.ResidueFiltration
import QHD.Log.OrderChange

/-! # Rational descriptions of affine sections

J indexes the opens in one Čech degree. All entries use the same
rational frame. The tests for the three flags are at the generic points
of the components meeting the open. Other prime divisors are checked
once, at the initial twist. No local connection map is part of the data.
-/

noncomputable section

namespace QHD.Log
open QHD.Numerical QHD.Numerical.Intersection QHD.Geometry

universe u v w
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {K : Type u} [Field K] [Algebra ℚ K]
    {F : Type w} [Field F] [Algebra K F] {P : Plane K F}
    {a : RCycle ι} {W : ICycle ι} {J : Type}

structure AffineFlags (A : Atlas P a) (W : ICycle ι) (J : Type) where
  meets : J → ι → Prop
  other : J → Set (Chart P)
  L : CycleFlag ι K
  S : CycleFlag ι K
  O : CycleFlag ι K
  l : L.space →ₗ[K] (J → F)
  s : S.space →ₗ[K] (J → F × F)
  o : O.space →ₗ[K] (J → F)
  injL : Function.Injective l
  injS : Function.Injective s
  injO : Function.Injective o
  orderL : ∀ D, 0 ≤ D → ∀ x, x ∈ L.cut D ↔ ∀ j i, meets j i →
    (A.branch i).chart.scalar (W i + D i) (l x j) ∈ (A.branch i).R
  orderS : ∀ D, 0 ≤ D → ∀ x, x ∈ S.cut D ↔ ∀ j i, meets j i →
    (A.branch i).chart.regular (W i + D i) (s x j)
  orderO : ∀ D, 0 ≤ D → ∀ x, x ∈ O.cut D ↔ ∀ j i, meets j i →
    (A.branch i).chart.top (W i + D i) (o x j) ∈ (A.branch i).R
  awayL : ∀ x j, ∀ C ∈ other j, C.scalar 0 (l x j) ∈ C.R
  awayS : ∀ x j, ∀ C ∈ other j, C.regular 0 (s x j)
  extendS : ∀ b : J → F × F,
    (∀ j i, meets j i → (A.branch i).chart.regular (W i + 0) (b j)) →
    (∀ j, ∀ C ∈ other j, C.regular 0 (b j)) → ∃ y, s y = b
  extendO : ∀ b : J → F,
    (∀ j i, meets j i → (A.branch i).chart.top (W i + 0) (b j) ∈ (A.branch i).R) →
    (∀ j, ∀ C ∈ other j, C.top 0 (b j) ∈ C.R) → ∃ y, o y = b

namespace AffineFlags
variable {A : Atlas P a} (U : AffineFlags A W J)

private theorem realize {B C : ModuleCat.{u} K}
    {H G : Type w} [AddCommGroup H] [Module K H] [AddCommGroup G] [Module K G]
    (b : B →ₗ[K] (J → H)) (c : C →ₗ[K] (J → G)) (d : H →ₗ[K] G)
    (hc : Function.Injective c) (ex : ∀ x, ∃ y, c y = fun j => d (b x j)) :
    ∃ f : B →ₗ[K] C, ∀ x j, c (f x) j = d (b x j) := by
  choose f hf using ex
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ }, fun x j => congrFun (hf x) j⟩
  · intro x y
    apply hc
    funext j
    simp only [hf,map_add,Pi.add_apply]
  · intro k x
    apply hc
    change c (f (k • x)) = c (k • f x)
    funext j
    simp only [hf,map_smul,Pi.smul_apply]

/-- All flags use the same twist, so the two rational operators restrict
simultaneously to all additional effective orders. -/
structure Connection where
  d₀ : FlagMap U.L U.S
  d₁ : FlagMap U.S U.O
  first : ∀ x j, U.s (d₀.map x) j = P.first (U.l x j)
  second : ∀ x j, U.o (d₁.map x) j = P.second (U.s x j)

theorem connection_exists : Nonempty U.Connection := by
  obtain ⟨f,hf⟩ := realize U.l U.s P.first U.injS (by
    intro x
    exact U.extendS _ (fun j i h => (A.branch i).chart.first_regular _ _
      ((U.orderL 0 le_rfl x).mp (U.L.start x) j i h))
      (fun j C h => C.first_regular _ _ (U.awayL x j C h)))
  obtain ⟨g,hg⟩ := realize U.s U.o P.second U.injO (by
    intro y
    exact U.extendO _ (fun j i h => (A.branch i).chart.second_regular _ _
      ((U.orderS 0 le_rfl y).mp (U.S.start y) j i h))
      (fun j C h => C.second_regular _ _ (U.awayS y j C h)))
  refine ⟨⟨⟨f,?_⟩,⟨g,?_⟩,hf,hg⟩⟩
  · intro D h x hx
    apply (U.orderS D h _).mpr
    intro j i hi
    rw [hf]
    exact (A.branch i).chart.first_regular _ _ ((U.orderL D h _).mp hx j i hi)
  · intro D h x hx
    apply (U.orderO D h _).mpr
    intro j i hi
    rw [hg]
    exact (A.branch i).chart.second_regular _ _ ((U.orderS D h _).mp hx j i hi)

variable {U}

def Connection.row (d : U.Connection) : FlagRow ι K where
  L := U.L
  S := U.S
  O := U.O
  a := d.d₀
  b := d.d₁
  flat x := by
    apply U.injO
    funext j
    rw [d.second,d.first,P.flat,map_zero,Pi.zero_apply]

end AffineFlags
end QHD.Log

#print axioms QHD.Log.AffineFlags.connection_exists
#print axioms QHD.Log.AffineFlags.Connection.row
