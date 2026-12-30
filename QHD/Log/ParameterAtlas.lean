import QHD.Log.LocalParameters
import QHD.Numerical.LogPower

/-! # The atlas attached to local equations and a rational power

The integer multiplicities, the determinant equations and the
nontriviality of the exceptional ideals are conclusions. The rational
section and its local unit tests remain geometric input. -/

noncomputable section

namespace QHD.Log
open QHD.Numerical QHD.Numerical.Intersection

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Intersection ι}

structure PowerData (K H : Type*) [Field K] [Field H] [Algebra K H]
    (M : Intersection ι) where
  coordinates : Coordinates K H
  extra : ℕ
  value : H
  nonzero : value ≠ 0
  hn : (M.logPower extra : H) ≠ 0

variable {K H : Type*} [Field K] [Field H] [Algebra K H]

/-- The denominator-clearing power is invertible in any extension field
if it is invertible in the coefficient field. -/
theorem power_ne_zero_of_base (extra : ℕ) (h : (M.logPower extra : K) ≠ 0) :
    (M.logPower extra : H) ≠ 0 := by
  intro e
  apply h
  apply (algebraMap K H).injective
  rw [map_natCast,map_zero]
  exact e

/-- The previous characteristic-zero constructor needs no extra input. -/
theorem power_ne_zero_of_charZero [CharZero K] (extra : ℕ) :
    (M.logPower extra : H) ≠ 0 :=
  power_ne_zero_of_base (K := K) (M := M) extra
    (Nat.cast_ne_zero.mpr (M.logPower_pos extra).ne')

abbrev PowerData.plane (d : PowerData K H M) :=
  d.coordinates.plane (M.logPower d.extra) d.hn d.value d.nonzero

structure ParameterAtlas (d : PowerData K H M) where
  exceptional : ι → Parameters K H
  nonunit : ∀ i, (exceptional i).basis.ξ⁻¹ ∉ (exceptional i).ring
  units : ∀ i, (exceptional i).ResidualUnit d.plane
    ((exceptional i).exceptionalJac d.plane) (exceptional i).basis.ξ (M.logOrder d.extra i)
  other : Set (Parameters K H)
  regular : ∀ b ∈ other, b.ResidualUnit d.plane (b.basis.jac d.plane) 1 0

variable {d : PowerData K H M}

def ParameterAtlas.atlas (D : ParameterAtlas d) :
    Atlas d.plane (logClass M.canonicalCycle) where
  branch i := (D.exceptional i).transverse d.plane _ (D.units i)
  ordinary := Set.range fun b : D.other => b.val.ordinary d.plane (D.regular _ b.property)
  proper i := (D.exceptional i).proper d.plane _ (D.units i) (D.nonunit i)
  det i := (D.exceptional i).transverse_det d.plane _ (D.units i)
  ordinaryDet := by
    rintro _ ⟨b,rfl⟩
    exact b.val.ordinary_det d.plane (D.regular _ b.property)
  divisor i := M.logOrder_eq d.extra i

end QHD.Log

#print axioms QHD.Log.power_ne_zero_of_base
#print axioms QHD.Log.power_ne_zero_of_charZero
#print axioms QHD.Log.ParameterAtlas.atlas
