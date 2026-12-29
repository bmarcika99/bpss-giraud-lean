import QHD.StacksBridge.NormalCoordinates
import QHD.StacksBridge.StandardLines

/-! # Constructing the normal derivative from ambient derivations

The restriction tests concern the actions of vector fields on ordinary
functions. The descended map to the normal bundles is independent of the
equation used on the overlap. In particular no overlap map on normal
modules has to be provided.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Log

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] normalSum_qc

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {T : X.Modules} {U V : X.affineOpens} {i : ι}

abbrev DerivationAction (K : Type u) [Field K] (T : X.Modules) (W : X.Opens)
    [Algebra K Γ(X,W)] :=
  Γ(T,W) →ₗ[Γ(X,W)] Derivation K Γ(X,W) Γ(X,W)

theorem NormalChart.normal_res [(structureModule X).IsCoherent]
    [Algebra K Γ(X,U.val)] [Algebra K Γ(X,V.val)]
    (G : NormalChart Y E U) (G' : NormalChart Y E V) (C : CartierConfiguration Y E M)
    (h : V.val ≤ U.val) (δ : DerivationAction K T U.val) (ε : DerivationAction K T V.val)
    (compat : ActionRestricts h δ ε) (v : Γ(T,U.val)) :
    res (normalSum Y M) h ((G.affine C δ).normal v) =
      (G'.affine C ε).normal (res T h v) := by
  let a := G.coefficients C ((G.affine C δ).jacobian v)
  let b := G'.coefficients C ((G'.affine C ε).jacobian (res T h v))
  refine NormalAssembly.natural Y M U.val h (NormalAssembly.indices ι) a b ?_
  intro k
  change res ((Y k).push (M.entry k k)) h (δ v (G.eqn k).x • G.gen C k) =
    ε (res T h v) (G'.eqn k).x • G'.gen C k
  refine Eq.trans ?_ ((G.restrictTo (V := V) h).derivative_independent C G' k (ε (res T h v)))
  rw [← G.gen_res C (V := V) h k]
  unfold res
  rw [Scheme.Modules.map_smul,compat v (G.eqn k).x] <;> rfl

namespace LineOpens

attribute [local instance] MvPolynomial.gradedAlgebra

variable {B : Cover X} (b : LineOpens Y E B)

include b in
theorem in_left (i : ι) : (Y i).InChart B.U :=
  ⟨⟨MvPolynomial.X (0 : Fin 2),Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one K 1 0⟩,
    (b.left i).le⟩

include b in
theorem in_right (i : ι) : (Y i).InChart B.V :=
  ⟨⟨MvPolynomial.X (1 : Fin 2),Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one K 1 1⟩,
    (b.right i).le⟩

end LineOpens

variable {B : Cover X} [Algebra K Γ(X,B.U)] [Algebra K Γ(X,B.V)]
    [Algebra K Γ(X,B.over)]

/-- Ordinary equations and vector fields before forming any normal
quotients. No comparison for the normal derivative is assumed. -/
structure AmbientData (Y : ι → EmbeddedLine ρ f) (E : ι → X.IdealSheafData)
    (M : Intersection ι) (T : X.Modules) (B : Cover X)
    [Algebra K Γ(X,B.U)] [Algebra K Γ(X,B.V)] [Algebra K Γ(X,B.over)] where
  divisors : CartierConfiguration Y E M
  opens : LineCover Y E B
  affineOver : IsAffineOpen B.over
  onU : ∀ i, ComponentEquation E i ⟨B.U,B.affineU⟩
  onV : ∀ i, ComponentEquation E i ⟨B.V,B.affineV⟩
  left : DerivationAction K T B.U
  right : DerivationAction K T B.V
  common : DerivationAction K T B.over
  left_res : ActionRestricts B.l left common
  right_res : ActionRestricts B.r right common

namespace AmbientData

variable (D : AmbientData Y E M T B)

def first : NormalChart Y E ⟨B.U,B.affineU⟩ :=
  ⟨D.onU,D.opens.toLineOpens.in_left⟩

def second : NormalChart Y E ⟨B.V,B.affineV⟩ :=
  ⟨D.onV,D.opens.toLineOpens.in_right⟩

def both : NormalChart Y E ⟨B.over,D.affineOver⟩ :=
  D.first.restrictTo (V := ⟨B.over,D.affineOver⟩) B.l

variable [(structureModule X).IsCoherent]

/-- These are precisely the original local transversality tests.
They only inspect the equations and their derivatives. -/
structure SNC (D : AmbientData Y E M T B) : Prop where
  left : (D.first.affine D.divisors D.left).Transverse
  right : (D.second.affine D.divisors D.right).Transverse

def equations (h : D.SNC) : NormalEquations Y M T B where
  affineOver := D.affineOver
  left := D.first.affine D.divisors D.left
  right := D.second.affine D.divisors D.right
  left_snc := h.left
  right_snc := h.right
  overlap := (D.both.affine D.divisors D.common).normal
  left_res := D.first.normal_res D.both D.divisors B.l D.left D.common D.left_res
  right_res := D.second.normal_res D.both D.divisors B.r D.right D.common D.right_res

variable [T.IsQuasicoherent]

theorem log_on_U (h : D.SNC) (v : Γ(T,B.U)) :
    (D.equations h).presentation.derivative.app B.U v = 0 ↔
      ∀ i, (D.onU i).x ∣ D.left v (D.onU i).x :=
  (D.equations h).left_log v

theorem log_on_V (h : D.SNC) (v : Γ(T,B.V)) :
    (D.equations h).presentation.derivative.app B.V v = 0 ↔
      ∀ i, (D.onV i).x ∣ D.right v (D.onV i).x :=
  (D.equations h).right_log v

end AmbientData
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.NormalChart.normal_res
#print axioms QHD.StacksBridge.OpenCech.AmbientData.equations
#print axioms QHD.StacksBridge.OpenCech.AmbientData.log_on_U
#print axioms QHD.StacksBridge.OpenCech.AmbientData.log_on_V
