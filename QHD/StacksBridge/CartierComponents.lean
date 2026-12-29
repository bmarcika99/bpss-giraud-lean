import QHD.StacksBridge.PicardRestriction
import QHD.StacksBridge.ComponentPropagation
import QHD.Numerical.LogPower
import StacksFrontier.AlgebraicGeometry.FormalGeometry.IdealSheafFiniteType
import StacksFrontier.AlgebraicGeometry.Modules.SubmoduleKernel
import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClass

/-! # Cartier components on the resolution

The intersection with Eᵢ is the degree of the restricted divisor class.
The negative twist uses the kernel of the map to the closed subscheme.
The calculation for the log line works also when its power relation
holds only modulo a class killed by a positive integer.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Stacks.Divisors
universe u v

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000

abbrev structureModule (X : Scheme.{u}) : X.Modules :=
  _root_.SheafOfModules.unit X.ringCatSheaf

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {E : ι → X.IdealSheafData} {Y : ι → EmbeddedLine ρ f}

/-- The negative Cartier twist, at the index used by `Scheme.Modules`. -/
abbrev cartierNegativeTwist (I : X.IdealSheafData) : X.Modules :=
  Stacks.Divisors.negativeTwist' I

/-- Match the ideal multiple used for cycle restriction with the sheaf
used by the Cartier divisor API. No choice of a local equation enters. -/
def idealNegativeIso (I : X.IdealSheafData) :
    cycleTwist I (structureModule X) ≅ cartierNegativeTwist I := by
  change ((Stacks.Algebraization.idealPowerMultiple I 1
    (_root_.SheafOfModules.unit X.ringCatSheaf)).toSheafOfModules : X.Modules) ≅ _
  rw [Stacks.Algebraization.idealPowerMultiple_unit_eq_kernel I]
  exact Stacks.Algebraization.kernelSubmoduleIso
    (_root_.SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom)

def basisNegativeIso (E : ι → X.IdealSheafData) (j : ι) :
    twisted E (structureModule X) (basisCycle j) ≅ cartierNegativeTwist (E j) := by
  unfold twisted
  rw [ideal_basis]
  exact idealNegativeIso (E j)

def divisorClasses (E : ι → X.IdealSheafData)
    (h : ∀ i, IsEffectiveCartierDivisor (E i)) (i : ι) : X.picardGroup :=
  letI := h i
  Stacks.Divisors.picardClass (E i)

structure CartierConfiguration (Y : ι → EmbeddedLine ρ f)
    (E : ι → X.IdealSheafData) (M : Intersection ι) : Prop where
  ideal : ∀ i, (Y i).j.ker = E i
  cartier : ∀ i, IsEffectiveCartierDivisor (E i)
  matrix : ∀ i j, (Y i).degree (divisorClasses E cartier j) = M.entry i j

namespace CartierConfiguration

variable (D : CartierConfiguration Y E M)

include D in
theorem single [(structureModule X).IsCoherent] :
    OpenCech.RationalPair.SingleRestrictions Y E M (structureModule X) := by
  intro i j
  letI := D.cartier j
  have inv : InvertibleLine (cartierNegativeTwist (E j)) :=
    isInvertible_negativeTwist_picard (E j)
  have e := (Y i).component_iso (E := E) (i := i) (F := structureModule X)
    (W := basisCycle j) (D.ideal i) (basisNegativeIso E j) inv
  have h : X.picardClass (cartierNegativeTwist (E j)) inv = -divisorClasses E D.cartier j :=
    negativeTwistPicardClass_eq_neg (E j)
  rw [h,map_neg,D.matrix] at e
  exact e

/-- Class of the divisor associated to a signed integral cycle. -/
def cycleClass (W : ICycle ι) : X.picardGroup :=
  ∑ j, W j • divisorClasses E D.cartier j

theorem degree_cycleClass (W : ICycle ι) (i : ι) :
    (Y i).degree (D.cycleClass W) = M.irow W i := by
  unfold cycleClass Intersection.irow
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul,D.matrix,zsmul_eq_mul,mul_comm] <;> simp

/-- A torsion ambiguity in the choice of a global root is harmless. -/
def PowerRelation (extra : ℕ) (c : X.picardGroup) : Prop :=
  ∃ q : ℤ, q ≠ 0 ∧ q • ((M.logPower extra : ℤ) • c +
    D.cycleClass (M.logOrder extra)) = 0

theorem powerRelation_of_eq {extra : ℕ} {c : X.picardGroup}
    (h : (M.logPower extra : ℤ) • c = -D.cycleClass (M.logOrder extra)) :
    D.PowerRelation extra c := by
  letI : AddCommGroup X.picardGroup :=
    Stacks.SheafOfModules.instAddCommGroupPicardGroup X.presheaf X.ringCatIsSheaf
  refine ⟨(1 : ℤ), one_ne_zero, ?_⟩
  rw [one_zsmul, h]
  exact neg_add_cancel (D.cycleClass (M.logOrder extra))

theorem degree_log {extra : ℕ} {c : X.picardGroup}
    (h : D.PowerRelation extra c) (i : ι) :
    (Y i).degree c = logDegree M i := by
  obtain ⟨q,hq,e⟩ := h
  have he := congrArg (Y i).degree e
  rw [map_zsmul,map_add,map_zsmul,D.degree_cycleClass,M.logOrder_degree,
    map_zero,zsmul_eq_mul,zsmul_eq_mul] at he
  have hz := (mul_eq_zero.mp he).resolve_left hq
  have hn : (M.logPower extra : ℤ) ≠ 0 := by exact_mod_cast (M.logPower_pos extra).ne'
  apply mul_left_cancel₀ hn
  unfold logDegree
  linear_combination hz

theorem logZero {extra : ℕ} {L : X.Modules} [L.IsCoherent]
    (inv : InvertibleLine L) (h : D.PowerRelation extra (X.picardClass L inv)) (i : ι) :
    Nonempty (onComponent E L 0 i ≅ (Y i).push (logDegree M i)) := by
  have e := (Y i).component_zero (E := E) (i := i) (D.ideal i) inv
  rw [D.degree_log h i] at e
  exact e

end CartierConfiguration
end QHD.StacksBridge

#print axioms QHD.StacksBridge.idealNegativeIso
#print axioms QHD.StacksBridge.CartierConfiguration.single
#print axioms QHD.StacksBridge.CartierConfiguration.degree_log
#print axioms QHD.StacksBridge.CartierConfiguration.logZero
