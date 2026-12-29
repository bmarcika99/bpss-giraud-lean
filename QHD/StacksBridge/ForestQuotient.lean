import QHD.Algebra.ForestLifting
import QHD.StacksBridge.UntwistedSymbols

/-! # The normalization maps on an effective cycle

The arrows to the individual branches are morphisms of sheaves. On
an affine, a branch quotient is the actual quotient by Iᵢ times the
module of sections of the twist. Matching of two lifts is equality in
the quotient by the sum of those two submodules. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Geometry QHD.Log

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {E : ι → X.IdealSheafData}
    {O S L F : X.Modules} {W D : ICycle ι}
    [Algebra ℚ K] {H : Type w} [Field H] [Algebra K H] {P : Plane K H}
    {a : RCycle ι} {atlas : Atlas P a} {U : X.affineOpens}
    {V : Type w} [AddCommGroup V] [Module H V] [Module K V] {r : Rows P V}
    {i : ι} {t : ComponentSequences E O S L}

open QHD.Numerical.Intersection
open QHD.Algebra

namespace Forest

def ReducedBlock (D : ICycle ι) : Prop := ∀ j, D j = 0 ∨ D j = 1

theorem ReducedBlock.effective (d : ReducedBlock D) : 0 ≤ D := by
  intro j
  change 0 ≤ D j
  rcases d j with h|h <;> omega

theorem core_reduced (M : Intersection ι) : ReducedBlock M.innerCycle := by
  intro j
  unfold innerCycle
  split <;> simp

theorem zero_reduced (M : Intersection ι) (z : RCycle ι) : ReducedBlock (zeroBlock M z) := by
  intro j
  simp only [zeroBlock,Pi.sub_apply,afterZero]
  split <;> omega

abbrev πD (E : ι → X.IdealSheafData) (F : X.Modules) (W D : ICycle ι) :
    twisted E F W ⟶ onCycle E F W D :=
  cokernel.π (C := X.Modules) (cycleTwistι (integralCycleIdeal E D) (twisted E F W))

variable [F.IsCoherent]

theorem πD_onto (E : ι → X.IdealSheafData) (F : X.Modules) [F.IsCoherent]
    (W D : ICycle ι) (U : X.affineOpens) : Function.Surjective ((πD E F W D).app U.val) := by
  let T := twisted E F W
  let I := integralCycleIdeal E D
  letI : T.IsQuasicoherent := twisted_qc E F W
  letI : (cycleTwist I T).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.IdealPowerComparison.isQuasicoherent_idealPowerMultiple I 1 T
  have he := ShortComplex.shortExact_mk_cokernel_π (C := X.Modules) (cycleTwistι I T)
  exact lift_affine he U.property

private theorem factor_ideal (T : X.Modules) [T.IsQuasicoherent]
    (I J K : X.IdealSheafData) (e : K = I * J) :
    ∃ g : cycleQuotient K T ⟶ cycleQuotient J T,
      cokernel.π (C := X.Modules) (cycleTwistι K T) ≫ g =
        cokernel.π (C := X.Modules) (cycleTwistι J T) := by
  subst K
  exact ⟨(finiteCycleStep I J T).g,finiteCycleStep_restriction_π I J T⟩

theorem factor (E : ι → X.IdealSheafData) (F : X.Modules) [F.IsCoherent]
    (W : ICycle ι) (hD : 0 ≤ D) (hi : 0 < D i) :
    ∃ g : onCycle E F W D ⟶ onComponent E F W i,
      πD E F W D ≫ g = πD E F W (basisCycle i) := by
  letI := twisted_qc E F W
  have h : 0 ≤ D - basisCycle i := by
    intro k
    change 0 ≤ D k - basisCycle i k
    by_cases e : k = i
    · subst k
      rw [basisCycle_same]
      omega
    · rw [basisCycle_other e,sub_zero]
      exact hD k
  have e : integralCycleIdeal E D =
      integralCycleIdeal E (D - basisCycle i) * integralCycleIdeal E (basisCycle i) := by
    have a := ideal_add_effective E (basis_nonneg i) h
    rw [show basisCycle i + (D - basisCycle i) = D by abel] at a
    exact a
  exact factor_ideal (twisted E F W) (integralCycleIdeal E (D - basisCycle i))
    (integralCycleIdeal E (basisCycle i)) (integralCycleIdeal E D) e

def toPiece (E : ι → X.IdealSheafData) (F : X.Modules) [F.IsCoherent]
    (W : ICycle ι) (hD : 0 ≤ D) (hi : 0 < D i) :
    onCycle E F W D ⟶ onComponent E F W i :=
  Classical.choose (factor E F W hD hi)

theorem factor_eq (E : ι → X.IdealSheafData) (F : X.Modules) [F.IsCoherent]
    (W : ICycle ι) (hD : 0 ≤ D) (hi : 0 < D i) :
    πD E F W D ≫ toPiece E F W hD hi = πD E F W (basisCycle i) :=
  Classical.choose_spec (factor E F W hD hi)

theorem piece_apply (hD : 0 ≤ D) (hi : 0 < D i) (x : Γ(twisted E F W,U.val)) :
    (toPiece E F W hD hi).app U.val ((πD E F W D).app U.val x) =
      (πD E F W (basisCycle i)).app U.val x := by
  rw [← comp_apply,factor_eq]

/-- Retain the native module structure over the coordinate ring. -/
abbrev branch (E : ι → X.IdealSheafData) (F : X.Modules) (W : ICycle ι)
    (U : X.affineOpens) (i : ι) :
    Γ(twisted E F W,U.val) →ₗ[Γ(X,U.val)] Γ(onComponent E F W i,U.val) :=
  ((πD E F W (basisCycle i)).val.app (op U.val)).hom

theorem branch_kernel (E : ι → X.IdealSheafData) (F : X.Modules) [F.IsCoherent]
    (W : ICycle ι) (U : X.affineOpens) (i : ι) :
    LinearMap.ker (branch E F W U i) =
      (E i).ideal U • (⊤ : Submodule Γ(X,U.val) Γ(twisted E F W,U.val)) := by
  letI := twisted_qc E F W
  let I := integralCycleIdeal E (basisCycle i)
  let m := cycleTwistι I (twisted E F W)
  apply Submodule.ext
  intro x
  rw [LinearMap.mem_ker,← ideal_basis E i]
  exact (exact_app (ShortComplex.shortExact_mk_cokernel_π (C := X.Modules) m) U.val x).trans
    (affine_multiple (F := twisted E F W) I U x)

def Separated (E : ι → X.IdealSheafData) (M : Intersection ι) (U : X.affineOpens) : Prop :=
  ∀ i j, i ≠ j → ¬ M.Adjacent i j → (E i).ideal U ⊔ (E j).ideal U = ⊤

/-- The only incidence input for the lifting argument. No affine
generators for any of the ideals are required. -/
def DisjointOffEdges (E : ι → X.IdealSheafData) (M : Intersection ι) : Prop :=
  ∀ i j, i ≠ j → ¬ M.Adjacent i j → (E i).support ⊓ (E j).support = ⊥

theorem DisjointOffEdges.separated {M : Intersection ι} (h : DisjointOffEdges E M)
    (U : X.affineOpens) : Separated E M U := by
  intro i j hne hn
  have e : E i ⊔ E j = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff,Scheme.IdealSheafData.support_sup]
    exact h i j hne hn
  change (E i ⊔ E j).ideal U = ⊤
  rw [e] <;> rfl

private theorem kill (c : Γ(X,U.val)) (hc : c ∈ (E i).ideal U)
    (x : Γ(twisted E F W,U.val)) : branch E F W U i (c • x) = 0 := by
  apply LinearMap.mem_ker.mp
  rw [branch_kernel]
  exact Submodule.smul_mem_smul hc
    (Submodule.mem_top : x ∈ (⊤ : Submodule Γ(X,U.val) Γ(twisted E F W,U.val)))

theorem separatedAway {M : Intersection ι} (h : Separated E M U)
    (F : X.Modules) [F.IsCoherent] (W : ICycle ι) :
    SeparatedAway (branch E F W U) M.Adjacent := by
  intro i j hne hn
  have h1 : (1 : Γ(X,U.val)) ∈ (E i).ideal U ⊔ (E j).ideal U := by
    rw [h i j hne hn]
    exact Submodule.mem_top
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp h1
  refine ⟨b,?_,fun x => kill b hb x⟩
  intro x
  have he := congrArg (fun c : Γ(X,U.val) => branch E F W U i (c • x)) e
  change branch E F W U i ((a+b) • x) = branch E F W U i ((1 : Γ(X,U.val)) • x) at he
  rw [add_smul,map_add,kill a ha,zero_add,one_smul] at he
  exact he

end Forest

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.Forest.factor_eq
#print axioms QHD.StacksBridge.OpenCech.Forest.branch_kernel
#print axioms QHD.StacksBridge.OpenCech.Forest.DisjointOffEdges.separated
#print axioms QHD.StacksBridge.OpenCech.Forest.separatedAway
