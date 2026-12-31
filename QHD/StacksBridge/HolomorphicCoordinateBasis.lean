import QHD.StacksBridge.HolomorphicFrames
import QHD.StacksBridge.HolomorphicCotangentMap
import QHD.StacksBridge.HolomorphicWedge

/-! # The differentials of chart coordinates form a basis

The coefficient rings here consist of all holomorphic functions on the
chosen open. The basis statements include uniqueness of both expansions.
-/

noncomputable section

open TopologicalSpace IsManifold Filter
open scoped Topology Manifold ContDiff

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 360000

variable {V : Type} [TopologicalSpace V] [ChartedSpace CPlane V] {D U : Opens V} {i : V}

def IsFormBasis (u v : formsOver covectorLaw D) (w : formsOver volumeLaw D) : Prop :=
  Function.Bijective (fun c : holoRing D × holoRing D => c.1 • u + c.2 • v) ∧
  Function.Bijective (fun c : holoRing D => c • w)

variable [IsManifold 𝓘(ℂ, CPlane) ∞ V]

theorem basis_of_coefficients (h : ∀ x ∈ D, x ∈ (surfaceChart i).source)
    (u v : formsOver covectorLaw D) (w : formsOver volumeLaw D)
    (hu : covectorFrame h u = (1, 0)) (hv : covectorFrame h v = (0, 1))
    (hw : volumeFrame h w = 1) :
    IsFormBasis u v w := by
  have e : (fun c : holoRing D × holoRing D => c.1 • u + c.2 • v) =
      ⇑(covectorFrame h).symm := by
    funext c
    apply (covectorFrame h).injective
    rw [map_add, map_smul, map_smul, hu, hv, LinearEquiv.apply_symm_apply]
    apply Prod.ext <;> simp [smul_eq_mul]
  have d : (fun c : holoRing D => c • w) = ⇑(volumeFrame h).symm := by
    funext c
    apply (volumeFrame h).injective
    rw [map_smul, hw, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  unfold IsFormBasis
  rw [e, d]
  exact ⟨(covectorFrame h).symm.bijective, (volumeFrame h).symm.bijective⟩

theorem read_coordinate_derivative (h : ∀ x ∈ D, x ∈ (surfaceChart i).source)
    (a : holoRing D) (l : PlaneDual) (ha : ∀ x : D, a.val x = l (surfaceChart i x.val))
    (x : D) :
    readForm covectorLaw (holoDerivative D a).val i (surfaceChart i x.val) = l := by
  have he : readForm functionLaw a.val i =ᶠ[𝓝 (surfaceChart i x.val)] ⇑l := by
    filter_upwards [chartDomain_near (h x.val x.property) x.property] with z hz
    have hm : (surfaceChart i).symm z ∈ D := hz.2
    simp only [readForm, dif_pos hm]
    exact (ha ⟨_, hm⟩).trans (congrArg l ((surfaceChart i).right_inv hz.1))
  refine (differential_read gradientOp (show formModule functionLaw D from a)
    (h x.val x.property) x.property).trans ?_
  exact (he.fderiv_eq (𝕜 := ℂ)).trans l.hasFDerivAt.fderiv

theorem chart_coordinate_basis (h : ∀ x ∈ D, x ∈ (surfaceChart i).source)
    (a b : holoRing D) (hc : ∀ x : D, surfaceChart i x.val = (a.val x, b.val x)) :
    IsFormBasis (holoDerivative D a) (holoDerivative D b)
      (holoWedge (holoDerivative D a) (holoDerivative D b)) := by
  have ha := read_coordinate_derivative h a (ContinuousLinearMap.fst ℂ ℂ ℂ)
    (fun x => congrArg Prod.fst (hc x).symm)
  have hb := read_coordinate_derivative h b (ContinuousLinearMap.snd ℂ ℂ ℂ)
    (fun x => congrArg Prod.snd (hc x).symm)
  refine basis_of_coefficients h _ _ _ (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) ?_
  · apply Subtype.ext
    funext x
    change readForm covectorLaw (holoDerivative D a).val i (surfaceChart i x.val) axisX = 1
    rw [ha x] <;> rfl
  · apply Subtype.ext
    funext x
    change readForm covectorLaw (holoDerivative D a).val i (surfaceChart i x.val) axisY = 0
    rw [ha x] <;> rfl
  · apply Subtype.ext
    funext x
    change readForm covectorLaw (holoDerivative D b).val i (surfaceChart i x.val) axisX = 0
    rw [hb x] <;> rfl
  · apply Subtype.ext
    funext x
    change readForm covectorLaw (holoDerivative D b).val i (surfaceChart i x.val) axisY = 1
    rw [hb x] <;> rfl
  · apply Subtype.ext
    funext x
    change readForm volumeLaw (fun y =>
      wedgeCoefficient ((holoDerivative D a).val y) ((holoDerivative D b).val y))
        i (surfaceChart i x.val) = 1
    rw [readForm_wedge]
    change wedgeCoefficient
      (readForm covectorLaw (holoDerivative D a).val i (surfaceChart i x.val))
      (readForm covectorLaw (holoDerivative D b).val i (surfaceChart i x.val)) = 1
    rw [ha x, hb x]
    change (1 : ℂ) * 1 - 0 * 0 = 1
    simp

theorem restricted_coordinate_basis (k : D ≤ U)
    (h : ∀ x ∈ D, x ∈ (surfaceChart i).source) (a b : holoRing U)
    (hc : ∀ x : D, surfaceChart i x.val =
      (a.val ⟨x.val, k x.property⟩, b.val ⟨x.val, k x.property⟩)) :
    IsFormBasis (D := D) (restrictForm covectorLaw k (holoDerivative U a))
      (restrictForm covectorLaw k (holoDerivative U b))
      (restrictForm volumeLaw k (holoWedge (holoDerivative U a) (holoDerivative U b))) := by
  have hr (g : holoRing U) : holoDerivative D (restrictHolo k g) =
      restrictForm covectorLaw k (holoDerivative U g) :=
    differential_restrict gradientOp k g
  have t := chart_coordinate_basis h (restrictHolo k a) (restrictHolo k b) hc
  rw [hr a, hr b] at t
  exact t

end QHD.StacksBridge.HodgeComparison
