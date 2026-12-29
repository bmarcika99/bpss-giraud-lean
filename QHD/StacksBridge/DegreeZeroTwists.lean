import QHD.StacksBridge.PowerTwist

/-! # All effective twists of a line of multidegree zero -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech.Pluri
open QHD.Numerical QHD.Geometry QHD.Log
open CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {V : Cover X} {U W : X.affineOpens} {F G L J : X.Modules}

variable [IsProper f] [IsIntegral X] [IsLocallyNoetherian X] [(structureModule X).IsCoherent]
    {D : TangentCharts Y E M V}

theorem twist_class (snc : D.transverse) (i : ι) (a : InvertibleLine F)
    (T : ICycle ι) (ht : 0 ≤ T) :
    ∃ B : X.Modules, ∃ b : InvertibleLine B,
      X.picardClass B b = X.picardClass F a - D.divisors.cycleClass T ∧
      Nonempty (twisted E F T ≅ B) := by
  letI : AddCommGroup X.picardGroup :=
    Stacks.SheafOfModules.instAddCommGroupPicardGroup X.presheaf X.ringCatIsSheaf
  obtain ⟨J,j,hj,_⟩ := dual_exists a
  obtain ⟨ev⟩ := tensor_iso a j (unit_inv X) (by rw [hj,unit_class,add_neg_cancel])
  obtain ⟨b₀,h₀⟩ := ideal_class D.divisors T ht
  obtain ⟨B,b,hb⟩ := representative (X := X) (X.picardClass F a - D.divisors.cycleClass T)
  obtain ⟨evI⟩ := tensor_iso b j b₀ (by rw [hb,hj,h₀]; abel)
  letI := qc a
  letI := qc j
  letI := qc b
  letI := qc (unit_inv X)
  letI : (twisted E F T).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.IdealPowerComparison.isQuasicoherent_idealPowerMultiple _ 1 _
  letI : Nonempty V.U := ⟨⟨center D i,(first_centers D).mem i⟩⟩
  letI : Nonempty V.V := ⟨⟨center D i,(second_centers D).mem i⟩⟩
  letI : Nonempty V.over := ⟨centerPoint D i⟩
  let g : ∀ k, ComponentEquation E k (commonOpen f V) :=
    fun k => (D.onU k).restrictTo (V := commonOpen f V) V.l
  obtain ⟨u,hu⟩ := local_twist (I := integralCycleIdeal E T) j ev evI (firstOpen V)
    _ (generator_ne snc V.l D.onU T) (principal D.onU T ht)
  obtain ⟨v,hv⟩ := local_twist (I := integralCycleIdeal E T) j ev evI (secondOpen V)
    _ (generator_ne snc V.r D.onV T) (principal D.onV T ht)
  obtain ⟨w,hw⟩ := local_twist (I := integralCycleIdeal E T) j ev evI (commonOpen f V)
    _ (generator_ne snc le_rfl g T) (principal g T ht)
  obtain ⟨e⟩ := V.descend_iso (F := B) (G := twisted E F T) (V.affine_intersection f)
    u v w
    (twist_res (I := integralCycleIdeal E T) (U := firstOpen V) (W := commonOpen f V)
      j ev evI V.l hu hw)
    (twist_res (I := integralCycleIdeal E T) (U := secondOpen V) (W := commonOpen f V)
      j ev evI V.r hv hw)
  exact ⟨B,b,hb,⟨e.symm⟩⟩

def ZeroDegree (Y : ι → EmbeddedLine ρ f) (a : InvertibleLine F) : Prop :=
  ∀ i, (Y i).degree (X.picardClass F a) = 0

theorem unit_degree (Y : ι → EmbeddedLine ρ f) : ZeroDegree Y (unit_inv X) := by
  intro i
  rw [unit_class,map_zero]

theorem twists (snc : D.transverse) [F.IsCoherent] (a : InvertibleLine F)
    (hd : ZeroDegree Y a) : ComponentTwists Y E M F 0 := by
  intro T i ht
  obtain ⟨B,b,hb,⟨e⟩⟩ := twist_class snc i a T ht
  have he := (Y i).component_iso (E := E) (i := i) (F := F)
    (W := T) (D.divisors.ideal i) e b
  rw [hb,map_sub,hd i,D.divisors.degree_cycleClass] at he
  exact he

end QHD.StacksBridge.OpenCech.Pluri
