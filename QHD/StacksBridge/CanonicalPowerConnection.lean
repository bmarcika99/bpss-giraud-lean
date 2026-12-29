import QHD.CanonicalResolution

/-!
# The power connection on a canonical ABC resolution

`CanonicalGeometry` already contains the global rational coordinates, the
nonzero rational power, and its logarithmic atlas.  This file exposes the
resulting flat generic connection, its local gauge transformations, and
the actual two-open compatibility of the integral twists of the
logarithmic determinant line.

The rational logarithmic Chern cycle is `logClass G.z`.  The branch orders
in the atlas clear its denominators: the integer cycle `clearedLogCycle`
is `n * logClass G.z`.  No independent power datum or local frame is
postulated here.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w'

namespace QHD.Log

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {P : Plane K F}

/-- Local connection forms obtained from two rational frames differ by
the logarithmic derivative of their transition function. -/
theorem Frame.localForm_transition (L₁ L₂ : Frame P) (k : ℤ)
    (X : Derivation K F F) :
    L₁.localForm k X - L₂.localForm k X =
      dlog X (L₂.scale k / L₁.scale k) := by
  have h₁ := L₁.change_frame k X
  have h₂ := L₂.change_frame k X
  have e₁ : L₁.localForm k X = P.form X - dlog X (L₁.scale k) := by
    rw [h₁]
    ring
  have e₂ : L₂.localForm k X = P.form X - dlog X (L₂.scale k) := by
    rw [h₂]
    ring
  calc
    _ = (P.form X - dlog X (L₁.scale k)) -
          (P.form X - dlog X (L₂.scale k)) := by
      rw [e₁, e₂]
    _ = dlog X (L₂.scale k / L₁.scale k) := by
      rw [div_eq_mul_inv,
        dlog_mul X (L₂.scale_ne k) (inv_ne_zero (L₁.scale_ne k)),
        dlog_inv X (L₁.scale_ne k)]
      ring

end QHD.Log

namespace QHD.StacksBridge

open QHD.Numerical QHD.Numerical.Intersection QHD.Geometry
open QHD.Log
open QHD.StacksBridge.OpenCech

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
    {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] [Algebra ℚ K]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData}
    {O S L : X.Modules}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {H : Type w'} [Field H] [Algebra K H]
    [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]

namespace CanonicalGeometry

variable (G : CanonicalGeometry ρ f E M O S L H)

/-- The global rational plane determined by the actual canonical geometry. -/
def powerPlane : Plane K H :=
  G.coordinates.plane G.n G.hn G.value G.nonzero

/-- The EV connection on the generic rank-one module, with its global
rational power trivialization supplied by `G.value`. -/
def powerConnection (X : Derivation K H H) : H →ₗ[K] H :=
  G.powerPlane.nabla X

@[simp]
theorem powerConnection_apply (X : Derivation K H H) (s : H) :
    G.powerConnection X s = X s + G.powerPlane.form X * s := rfl

theorem powerConnection_closed :
    G.powerPlane.D (G.powerPlane.form G.powerPlane.E) =
      G.powerPlane.E (G.powerPlane.form G.powerPlane.D) :=
  G.powerPlane.closed

theorem powerConnection_flat (s : H) :
    G.powerPlane.second (G.powerPlane.first s) = 0 :=
  G.powerPlane.flat s

/-- The rational logarithmic Chern cycle encoded by the canonical atlas. -/
def logChernCycle : RCycle ι :=
  Intersection.logClass G.z

/-- The rational cycle has exactly the component degrees of the actual
logarithmic determinant line `L`. -/
theorem logChernCycle_degree (i : ι) :
    M.row G.logChernCycle i = (logDegree M i : ℚ) := by
  simpa [logChernCycle, logDegree] using M.logClass_row G.adjunction i

/-- The atlas orders give an integral denominator-clearing multiple of
the rational logarithmic Chern cycle. -/
def clearedLogCycle : ICycle ι :=
  fun i => - (G.atlas.branch i).m

/-- The atlas divisor identity, normalized to the named global plane.
This explicit normalization is important: the atlas stores the plane as
`coordinates.plane ...`, while downstream connection statements use the
`powerPlane` abbreviation. -/
theorem branch_divisor (i : ι) :
    ((G.atlas.branch i).m : ℚ) =
      -(G.powerPlane.n : ℚ) * G.logChernCycle i := by
  simpa [powerPlane, logChernCycle] using G.atlas.divisor i

theorem clearedLogCycle_cast (i : ι) :
    (G.clearedLogCycle i : ℚ) =
      (G.powerPlane.n : ℚ) * G.logChernCycle i := by
  simp only [clearedLogCycle, Int.cast_neg]
  rw [G.branch_divisor i]
  ring

theorem branch_order (i : ι) :
    ((G.atlas.branch i).m : ℚ) / (G.powerPlane.n : ℚ) =
      - G.logChernCycle i := by
  have hnNat : G.powerPlane.n ≠ 0 := by
    intro h
    apply G.powerPlane.hn
    simp [h]
  have hn : (G.powerPlane.n : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hnNat
  rw [G.branch_divisor i]
  field_simp [hn]
  <;> ring_nf

/-- The global rational power has the required local factorization at
every exceptional component. -/
theorem branch_power_factor (i : ι) :
    G.powerPlane.f =
      (G.atlas.branch i).toFrame.g ^ G.n *
        (G.atlas.branch i).toFrame.u *
        (G.atlas.branch i).toFrame.x ^ (G.atlas.branch i).toFrame.m :=
  (G.atlas.branch i).toFrame.factor

/-- The same rational power factorization holds on every ordinary chart. -/
theorem ordinary_power_factor (C : Chart G.powerPlane) :
    G.powerPlane.f =
      C.toFrame.g ^ G.n * C.toFrame.u * C.toFrame.x ^ C.toFrame.m :=
  C.toFrame.factor

/-- The componentwise residue is exactly `D_i - a_i`, where
`a = logClass G.z`. -/
theorem branch_residue (D : ICycle ι) (i : ι) :
    (G.atlas.branch i).toFrame.weight (D i) =
      algebraMap K H
        (algebraMap ℚ K ((D i : ℚ) - G.logChernCycle i)) := by
  simpa [logChernCycle, Intersection.residue] using
    G.atlas.weight D i

/-- Twisting the local line frame by `D_i` gives exactly the
`Frame.scale D_i` used by the logarithmic connection. -/
theorem branch_line_frame_scale (i : ι) (D : ICycle ι) (s : H) :
    ((G.atlas.branch i).toFrame.x ^ D i)⁻¹ *
        ((G.atlas.branch i).toFrame.scale 0) * s =
      (G.atlas.branch i).toFrame.scale (D i) * s := by
  simp only [Frame.scale, zpow_zero, inv_one, mul_one]
  ring

/-- The local operator in the twisted frame transports the global EV
connection.  This is the connection on the componentwise twist `L(-D)`. -/
theorem branch_connection_transport (i : ι) (D : ICycle ι)
    (X : Derivation K H H) (s : H) :
    (G.atlas.branch i).toFrame.localOp (D i) X
        ((G.atlas.branch i).toFrame.scale (D i) * s) =
      (G.atlas.branch i).toFrame.scale (D i) * G.powerConnection X s :=
  (G.atlas.branch i).toFrame.transport (D i) X s

/-- The local connection form in an exceptional frame is the gauge
transform of the global EV connection form. -/
theorem branch_connection_form (i : ι) (k : ℤ)
    (X : Derivation K H H) :
    G.powerPlane.form X =
      dlog X ((G.atlas.branch i).toFrame.scale k) +
        (G.atlas.branch i).toFrame.localForm k X :=
  (G.atlas.branch i).toFrame.change_frame k X

/-- Exceptional and ordinary local connection forms obey the same
transition law on their common function field. -/
theorem branch_ordinary_transition (i : ι) (C : Chart G.powerPlane)
    (k : ℤ) (X : Derivation K H H) :
    (G.atlas.branch i).toFrame.localForm k X - C.toFrame.localForm k X =
      dlog X
        (C.toFrame.scale k / (G.atlas.branch i).toFrame.scale k) :=
  Frame.localForm_transition (G.atlas.branch i).toFrame C.toFrame k X

/-- Two exceptional local forms have the usual logarithmic transition. -/
theorem branch_branch_transition (i j : ι) (k : ℤ)
    (X : Derivation K H H) :
    (G.atlas.branch i).toFrame.localForm k X -
        (G.atlas.branch j).toFrame.localForm k X =
      dlog X
        ((G.atlas.branch j).toFrame.scale k /
          (G.atlas.branch i).toFrame.scale k) :=
  Frame.localForm_transition (G.atlas.branch i).toFrame
    (G.atlas.branch j).toFrame k X

/-- The integral twist `L(-D)` used in the Giraud computation. -/
abbrev lineTwist (D : ICycle ι) : X.Modules :=
  twisted E L D

/-- The left affine frame of `L(-D)` agrees with the overlap frame.
This is the actual sheaf restriction compatibility, not just equality
of rational connection forms. -/
theorem left_line_twist_compatible (D : ICycle ι)
    (x : fieldSections ρ f (twisted E L D) G.cover.opens.U) :
    G.cover.overlap.line.rep D
        (restrict ρ f (twisted E L D) G.cover.opens.l x) =
      G.cover.left.line.rep D x :=
  G.cover.left_res.line.twist D x

/-- The right affine frame of `L(-D)` agrees with the overlap frame. -/
theorem right_line_twist_compatible (D : ICycle ι)
    (x : fieldSections ρ f (twisted E L D) G.cover.opens.V) :
    G.cover.overlap.line.rep D
        (restrict ρ f (twisted E L D) G.cover.opens.r x) =
      G.cover.right.line.rep D x :=
  G.cover.right_res.line.twist D x

end CanonicalGeometry
end QHD.StacksBridge

end
