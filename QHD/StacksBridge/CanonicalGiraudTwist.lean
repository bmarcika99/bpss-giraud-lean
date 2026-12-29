import QHD.StacksBridge.CanonicalPowerConnection

/-! # The distinguished Giraud twist of the logarithmic determinant line

The Giraud divisor is the least feasible integral cycle for the actual
rational Chern class of the logarithmic determinant line.  The shift by
`innerCycle` is used only for the ordered-residue computation; it is not the
divisor in the line-bundle twist.  This file constructs the divisor, its
actual sheaf twist, its rational Lipman class, and the corresponding local
logarithmic connection data from `CanonicalGeometry`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w'

namespace QHD.Log

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {P : Plane K F}

/-- Gauge compatibility when the two local frames carry different
integral divisor exponents.  This is the form needed when comparing an
exceptional frame of `L(-Z_L)` with an ordinary frame, or two exceptional
frames with different component coefficients. -/
theorem Frame.localForm_transition_int (L₁ L₂ : Frame P) (k₁ k₂ : ℤ)
    (X : Derivation K F F) :
    L₁.localForm k₁ X - L₂.localForm k₂ X =
      dlog X (L₂.scale k₂ / L₁.scale k₁) := by
  have h₁ := L₁.change_frame k₁ X
  have h₂ := L₂.change_frame k₂ X
  have e₁ : L₁.localForm k₁ X = P.form X - dlog X (L₁.scale k₁) := by
    rw [h₁]
    ring
  have e₂ : L₂.localForm k₂ X = P.form X - dlog X (L₂.scale k₂) := by
    rw [h₂]
    ring
  calc
    _ = (P.form X - dlog X (L₁.scale k₁)) -
          (P.form X - dlog X (L₂.scale k₂)) := by rw [e₁, e₂]
    _ = dlog X (L₂.scale k₂ / L₁.scale k₁) := by
      rw [div_eq_mul_inv,
        dlog_mul X (L₂.scale_ne k₂) (inv_ne_zero (L₁.scale_ne k₁)),
        dlog_inv X (L₁.scale_ne k₁)]
      ring

end QHD.Log

namespace QHD.StacksBridge

open QHD.Numerical QHD.Numerical.Intersection QHD.Geometry QHD.Lattice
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

/-- The actual Giraud divisor `Z_L`: the least feasible integral cycle for
the rational Chern class of the logarithmic determinant line. -/
noncomputable def giraudCycle : ICycle ι :=
  Classical.choose (M.giraud_exists G.logChernCycle)

/-- `Z_L` satisfies the Giraud inequalities and is least among all
integral cycles satisfying them. -/
theorem giraudCycle_isLeastFeasible :
    M.LeastFeasible G.logChernCycle G.giraudCycle :=
  (Classical.choose_spec (M.giraud_exists G.logChernCycle)).1

/-- The canonical unit-addition computation of `Z_L` starts at the
coefficientwise ceiling of the rational Chern class. -/
theorem giraudCycle_unitPath :
    UnitPath (M.Permitted G.logChernCycle) (ceilCycle G.logChernCycle)
      G.giraudCycle :=
  (Classical.choose_spec (M.giraud_exists G.logChernCycle)).2

/-- The chosen divisor is independent of the witness used by the
existence theorem. -/
theorem giraudCycle_unique {W : ICycle ι}
    (hW : M.LeastFeasible G.logChernCycle W) : W = G.giraudCycle :=
  M.giraud_unique hW G.giraudCycle_isLeastFeasible

/-- The translated cycle used by the ordered-residue sequence.  It is
not the divisor used in the sheaf twist. -/
def shiftedGiraudCycle : ICycle ι := G.giraudCycle - M.innerCycle

theorem shiftedGiraudCycle_isLeastFeasible :
    M.LeastFeasible (G.logChernCycle - castCycle M.innerCycle)
      G.shiftedGiraudCycle := by
  exact M.least_translate G.giraudCycle_isLeastFeasible M.innerCycle

/-- Translating both the Chern class and the cycle by `E'` leaves every
component residue unchanged. -/
theorem shiftedGiraudCycle_residue (i : ι) :
    residue (G.logChernCycle - castCycle M.innerCycle)
      G.shiftedGiraudCycle i =
    residue G.logChernCycle G.giraudCycle i := by
  change ((G.giraudCycle i - M.innerCycle i : ℤ) : ℚ) -
      (G.logChernCycle i - (M.innerCycle i : ℚ)) =
    (G.giraudCycle i : ℚ) - G.logChernCycle i
  push_cast
  ring

/-- The actual sheaf `L(-Z_L)` in the existing cycle-twist implementation.
Its affine frame compatibility is proved below. -/
abbrev giraudLineSheaf : X.Modules := twisted E L G.giraudCycle

/-- The numerical first Chern cycle of `L(-Z_L)`, using the divisor-twist
identity `c₁(L(-D)) = c₁(L) - D`. -/
def giraudChernCycle : RCycle ι :=
  G.logChernCycle - castCycle G.giraudCycle

/-- The negative numerical first Chern cycle of `L(-Z_L)`. -/
def giraudLipmanCycle : RCycle ι :=
  castCycle G.giraudCycle - G.logChernCycle

theorem giraudLipmanCycle_eq_neg_giraudChernCycle :
    G.giraudLipmanCycle = - G.giraudChernCycle := by
  funext i
  change (G.giraudCycle i : ℚ) - G.logChernCycle i =
    -(G.logChernCycle i - (G.giraudCycle i : ℚ))
  ring

/-- The negative Chern class of the distinguished twist is anti-nef. -/
theorem giraudLipmanCycle_antinef :
    ∀ i, M.row G.giraudLipmanCycle i ≤ 0 := by
  change ∀ i, M.row (castCycle G.giraudCycle - G.logChernCycle) i ≤ 0
  exact G.giraudCycle_isLeastFeasible.1

/-- For a negative-definite intersection matrix, anti-nef rational cycles
are effective.  Thus the negative Chern class lies in the rational
Lipman cone, not merely in its anti-nef half-space. -/
theorem giraudLipmanCycle_effective :
    ∀ i, 0 ≤ G.giraudLipmanCycle i :=
  M.cone_nonneg G.giraudLipmanCycle G.giraudLipmanCycle_antinef

/-- The integral degree of `L(-Z_L)` on each exceptional component. -/
def giraudTwistDegree : ICycle ι :=
  fun i => logDegree M i - M.irow G.giraudCycle i

/-- The component degree of the actual sheaf twist is the intersection
of its numerical first Chern cycle with that component. -/
theorem giraudLine_component_c1_degree (i : ι) :
    ((G.giraudTwistDegree i : ℤ) : ℚ) = M.row G.giraudChernCycle i := by
  change ((logDegree M i - M.irow G.giraudCycle i : ℤ) : ℚ) =
    M.row (G.logChernCycle - castCycle G.giraudCycle) i
  rw [M.row_sub, M.row_cast, G.logChernCycle_degree]
  push_cast
  ring

/-- The component degree vector determines the numerical Chern cycle
uniquely, by injectivity of the intersection-matrix row map. -/
theorem giraudChernCycle_unique_from_degrees {c : RCycle ι}
    (hc : ∀ i, M.row c i = (G.giraudTwistDegree i : ℚ)) :
    c = G.giraudChernCycle := by
  apply M.rowLinear_injective
  funext i
  exact (hc i).trans (G.giraudLine_component_c1_degree i)

/-- After embedding the integral component degree into `ℚ`, it is the
negative intersection of the rational negative Chern class with that
component. -/
theorem giraudLine_component_degree (i : ι) :
    ((G.giraudTwistDegree i : ℤ) : ℚ) =
      - M.row G.giraudLipmanCycle i := by
  change ((logDegree M i - M.irow G.giraudCycle i : ℤ) : ℚ) =
    - M.row (castCycle G.giraudCycle - G.logChernCycle) i
  rw [M.row_sub, M.row_cast, G.logChernCycle_degree]
  push_cast
  ring

/-- The actual component degrees of `L(-Z_L)` are nonnegative, as required
by the rational Lipman-cone condition. -/
theorem giraudTwistDegree_nonneg (i : ι) : 0 ≤ G.giraudTwistDegree i := by
  have hq : (0 : ℚ) ≤ (G.giraudTwistDegree i : ℤ) := by
    rw [G.giraudLine_component_degree i]
    exact neg_nonneg.mpr (G.giraudLipmanCycle_antinef i)
  exact_mod_cast hq

/-- Positivity of the anticanonical rational cycle follows from the ABC
matrix diagonal bounds and connectedness of the exceptional graph. -/
theorem anticanonical_positive
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    ∀ i, 0 < G.z i := by
  obtain ⟨hd, hs⟩ := abc_diagonal_bounds b R
  exact M.anticanonical_pos G.adjunction
    (M.cutConnected_of_connected G.connected) hd hs

/-- The Giraud divisor is effective for an ABC resolution. -/
theorem giraudCycle_effective
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    0 ≤ G.giraudCycle := by
  have hfeasible : M.Feasible (logClass G.z) G.giraudCycle := by
    simpa [logChernCycle] using G.giraudCycle_isLeastFeasible.1
  exact M.log_feasible_nonneg (G.anticanonical_positive b R) hfeasible

/-- The componentwise two-open charts for the effective divisor `Z_L`. -/
theorem giraudLayerCharts
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    G.cover.LayerCharts (G.giraudCycle_effective b R) :=
  G.pairs.layers (G.giraudCycle_effective b R)

/-- The actual two-open section model of `L(-Z_L)` on the rational
Čech cover. -/
def giraudLineModel
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M) := by
  let hW := G.giraudCycle_effective b R
  let s := G.pairs.layers hW
  exact G.cover.lineModel hW s

/-- The v16 starting cycle `E'` is contained in `Z_L`; consequently the
translated computation cycle `Z_L-E'` is effective. -/
theorem giraudCycle_ge_inner
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    M.innerCycle ≤ G.giraudCycle := by
  have hc : M.CutConnected := M.cutConnected_of_connected G.connected
  obtain ⟨hd, hs⟩ := abc_diagonal_bounds b R
  have hp := M.anticanonical_pos G.adjunction hc hd hs
  obtain ⟨i, _, _, hi, _⟩ := G.nodes
  have hnode : ∃ j, 3 ≤ M.valency j := ⟨i, hi⟩
  have hfeasible : M.Feasible (logClass G.z) G.giraudCycle := by
    simpa [logChernCycle] using G.giraudCycle_isLeastFeasible.1
  exact M.log_feasible_ge_inner hc G.adjunction hp hnode hfeasible

theorem shiftedGiraudCycle_effective
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    0 ≤ G.shiftedGiraudCycle := by
  exact sub_nonneg.mpr (G.giraudCycle_ge_inner b R)

/-- The actual restriction of `L(-Z_L)` to each exceptional component
has the degree prescribed by the rational Lipman class. -/
theorem giraudLine_component
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M) (i : ι) :
    Nonempty (onComponent E L G.giraudCycle i ≅
      (G.component i).push (G.giraudTwistDegree i)) := by
  obtain ⟨e⟩ := G.logTwists G.giraudCycle i (G.giraudCycle_effective b R)
  exact ⟨e⟩

/-- The global EV operator is a connection on the generic rank-one
module: it satisfies the Leibniz rule. -/
theorem powerConnection_leibniz (X : Derivation K H H) (a s : H) :
    G.powerConnection X (a * s) = X a * s + a * G.powerConnection X s := by
  change X (a * s) + G.powerPlane.form X * (a * s) =
    X a * s + a * (X s + G.powerPlane.form X * s)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- On every chart the local covariant derivative preserves the regular
coefficient ring.  The proof uses the regularity of the coordinate
vector field and of the logarithmic differential of the boundary equation. -/
theorem chart_localOp_X_mem (C : Chart G.powerPlane) (k : ℤ) {a : H}
    (ha : a ∈ C.R) : C.toFrame.localOp k C.X a ∈ C.R := by
  unfold Frame.localOp
  exact C.R.add_mem (C.regX a ha)
    (C.R.mul_mem (C.form_mem k C.X C.regX C.logX) ha)

theorem chart_localOp_Y_mem (C : Chart G.powerPlane) (k : ℤ) {a : H}
    (ha : a ∈ C.R) : C.toFrame.localOp k C.Y a ∈ C.R := by
  unfold Frame.localOp
  exact C.R.add_mem (C.regY a ha)
    (C.R.mul_mem (C.form_mem k C.Y C.regY C.logY) ha)

/-- In particular, the local operators in the exceptional frames of
`L(-Z_L)` preserve regular coefficients. -/
theorem giraudBranch_localOp_X_mem (i : ι) {a : H}
    (ha : a ∈ (G.atlas.branch i).chart.R) :
    (G.atlas.branch i).chart.toFrame.localOp (G.giraudCycle i)
      (G.atlas.branch i).chart.X a ∈ (G.atlas.branch i).chart.R :=
  G.chart_localOp_X_mem (G.atlas.branch i).chart (G.giraudCycle i) ha

theorem giraudBranch_localOp_Y_mem (i : ι) {a : H}
    (ha : a ∈ (G.atlas.branch i).chart.R) :
    (G.atlas.branch i).chart.toFrame.localOp (G.giraudCycle i)
      (G.atlas.branch i).chart.Y a ∈ (G.atlas.branch i).chart.R :=
  G.chart_localOp_Y_mem (G.atlas.branch i).chart (G.giraudCycle i) ha

/-- The residue of the EV connection on the distinguished twist is the
coefficient of the rational Lipman cycle. -/
theorem giraudBranch_residue (i : ι) :
    (G.atlas.branch i).toFrame.weight (G.giraudCycle i) =
      algebraMap K H (algebraMap ℚ K (G.giraudLipmanCycle i)) := by
  simpa [giraudLipmanCycle] using G.branch_residue G.giraudCycle i

/-- The exceptional local frame used by the sheaf twist is exactly the
`Frame.scale` appearing in the connection transport formula. -/
theorem giraudBranch_line_frame_scale (i : ι) (s : H) :
    ((G.atlas.branch i).toFrame.x ^ G.giraudCycle i)⁻¹ *
        (G.atlas.branch i).toFrame.scale 0 * s =
      (G.atlas.branch i).toFrame.scale (G.giraudCycle i) * s :=
  G.branch_line_frame_scale i G.giraudCycle s

/-- The local operator in the exceptional frame is the global EV
connection expressed in the frame of `L(-Z_L)`. -/
theorem giraudBranch_connection_transport (i : ι)
    (X : Derivation K H H) (s : H) :
    (G.atlas.branch i).toFrame.localOp (G.giraudCycle i) X
        ((G.atlas.branch i).toFrame.scale (G.giraudCycle i) * s) =
      (G.atlas.branch i).toFrame.scale (G.giraudCycle i) *
        G.powerConnection X s :=
  G.branch_connection_transport i G.giraudCycle X s

/-- Gauge compatibility between an exceptional frame of `L(-Z_L)` and
an ordinary-atlas frame, whose divisor exponent is zero. -/
theorem giraudBranch_ordinary_transition (i : ι)
    (C : Chart G.powerPlane) (_hC : C ∈ G.atlas.ordinary)
    (X : Derivation K H H) :
    (G.atlas.branch i).toFrame.localForm (G.giraudCycle i) X -
        C.toFrame.localForm 0 X =
      dlog X (C.toFrame.scale 0 /
        (G.atlas.branch i).toFrame.scale (G.giraudCycle i)) :=
  Frame.localForm_transition_int (G.atlas.branch i).toFrame C.toFrame
    (G.giraudCycle i) 0 X

/-- Gauge compatibility between two exceptional frames, with the two
component coefficients of `Z_L` kept distinct. -/
theorem giraudBranch_branch_transition (i j : ι)
    (X : Derivation K H H) :
    (G.atlas.branch i).toFrame.localForm (G.giraudCycle i) X -
        (G.atlas.branch j).toFrame.localForm (G.giraudCycle j) X =
      dlog X
        ((G.atlas.branch j).toFrame.scale (G.giraudCycle j) /
          (G.atlas.branch i).toFrame.scale (G.giraudCycle i)) :=
  Frame.localForm_transition_int (G.atlas.branch i).toFrame
    (G.atlas.branch j).toFrame (G.giraudCycle i) (G.giraudCycle j) X

/-- The left affine restriction of the actual sheaf `L(-Z_L)` agrees
with the common overlap frame. -/
theorem giraudLine_left_compatible
    (x : fieldSections ρ f G.giraudLineSheaf G.cover.opens.U) :
    G.cover.overlap.line.rep G.giraudCycle
        (restrict ρ f G.giraudLineSheaf G.cover.opens.l x) =
      G.cover.left.line.rep G.giraudCycle x :=
  G.left_line_twist_compatible G.giraudCycle x

/-- The right affine restriction of the actual sheaf `L(-Z_L)` agrees
with the common overlap frame. -/
theorem giraudLine_right_compatible
    (x : fieldSections ρ f G.giraudLineSheaf G.cover.opens.V) :
    G.cover.overlap.line.rep G.giraudCycle
        (restrict ρ f G.giraudLineSheaf G.cover.opens.r x) =
      G.cover.right.line.rep G.giraudCycle x :=
  G.right_line_twist_compatible G.giraudCycle x


end CanonicalGeometry
end QHD.StacksBridge

end
