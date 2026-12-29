import QHD.StacksBridge.ProjectiveComponents
import QHD.StacksBridge.ZeroNormalization
import QHD.Geometry.TerminalFiltration
import QHD.Algebra.GraphBridge

/-!
The geometric boundary of the proof. In an application O is the structure
sheaf, S the logarithmic tangent sheaf and L its determinant. This file
does not construct these identifications from a resolution. It specifies
exactly which local coordinates, morphisms and Čech presentations are used.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge
open QHD.Numerical QHD.Numerical.Intersection QHD.Geometry QHD.Lattice

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {A K : Type u} [CommRing A] [Field K] {X : Scheme.{u}}
variable (ρ : K →+* A) (f : X ⟶ Spec (.of A)) (E : ι → X.IdealSheafData)
variable (M : Intersection ι) (O S L : X.Modules)

/-- The restriction of a global logarithmic field is detected by its
Euler coefficients on the internal edges. -/
def CoreCoordinates : Prop :=
  ∀ x : fieldH ρ f 0 (twisted E S 0), ∃ a : ι → ι → K,
    CoreMatching M a ∧ ((∀ i j, CoreEdge M i j → a i j = 0) →
      restriction ρ f E S 0 M.innerCycle x = 0)

def UnitSection : Prop :=
  ∀ i, ∃ x : fieldH ρ f 0 (twisted E O 0), restriction ρ f E O 0 (basisCycle i) x ≠ 0

variable [Algebra ℚ K]

/-- Orient the second differential so that its normal scalar is +ρᵢ.
Simultaneous negation of the two vertical maps changes the sign. -/
def ResidueSquares (t : ComponentSequences E O S L) : Prop :=
  ∀ z, M.IsAnticanonical z → ∀ B i, M.innerCycle ≤ B →
    M.Permitted (logClass z) B i → residue (logClass z) B i ≠ 0 →
    ∀ hB : 0 ≤ B,
    ∃ (g : fieldH ρ f 0 (twisted E S B) →ₗ[K] fieldH ρ f 0 (twisted E O B))
      (v : fieldH ρ f 0 (onComponent E S B i) →ₗ[K] fieldH ρ f 0 (onComponent E O B i)),
      (∀ x, v (restriction ρ f E S B (basisCycle i) x) =
        restriction ρ f E O B (basisCycle i) (g x)) ∧
      ∀ y, v (fieldMap ρ f 0 (t B i hB).normal y) =
        algebraMap ℚ K (residue (logClass z) B i) • y

def ZeroCharts (t : ComponentSequences E O S L) : Prop :=
  ∀ z, M.IsAnticanonical z →
    ∃ Z : ZeroCoordinates M z K (zeroSections ρ f E M z S),
      Nonempty (ZeroNormalization ρ f t M z Z)

def TerminalCharts : Prop :=
  ∀ z W, M.IsAnticanonical z → M.LeastFeasible (logClass z) W →
    (∀ i, 0 < residue (logClass z) W i) → ∀ n : ℕ, 0 < n →
    HasNormalCharts (residue (logClass z) W)
      (fieldH ρ f 1 (onCycle E L W (uniformCycle ι n)))
      (fieldH ρ f 1 (onCycle E S W (uniformCycle ι n)))
      (fieldH ρ f 1 (onCycle E O W (uniformCycle ι n)))

structure LogGeometry where
  connected : M.supportGraph.Connected
  acyclic : M.supportGraph.IsAcyclic
  nodes : TwoNodes M
  rational : Subsingleton (fieldH ρ f 1 O)
  unit : UnitSection ρ f E O
  component : ι → EmbeddedLine ρ f
  structureTwists : ComponentTwists component E M O 0
  logTwists : ComponentTwists component E M L (logDegree M)
  normal : ComponentSequences E O S L
  core : CoreCoordinates ρ f E M S
  squares : ResidueSquares ρ f E M O S L normal
  zero : ZeroCharts ρ f E M O S L normal
  terminal : TerminalCharts ρ f E M O S L

variable {ρ f E M O S L}

theorem LogGeometry.trivialLine (G : LogGeometry ρ f E M O S L) :
    ProjectiveLineRestrictions ρ f E M O 0 := G.structureTwists.restrictions

theorem LogGeometry.determinant (G : LogGeometry ρ f E M O S L) :
    ProjectiveLineRestrictions ρ f E M L (logDegree M) := G.logTwists.restrictions

theorem LogGeometry.finiteS (G : LogGeometry ρ f E M O S L) :
    ComponentsFinite ρ f E S :=
  components_finite_of_normal ρ f E (components_finite_of_p1 ρ f E G.trivialLine)
    (components_finite_of_p1 ρ f E G.determinant) G.normal

theorem LogGeometry.initial [CharZero K] (G : LogGeometry ρ f E M O S L)
    (hd : ∀ i, M.entry i i ≤ -2) : (dimensions ρ f E S).im 0 M.innerCycle = 0 := by
  apply image_zero (restriction ρ f E S 0 M.innerCycle)
  intro x
  obtain ⟨a,t,h⟩ := G.core x
  exact h (t.vanish (M.cutConnected_of_connected G.connected) hd G.nodes)

theorem LogGeometry.units [O.IsCoherent] (G : LogGeometry ρ f E M O S L) :
    (dimensions ρ f E O).Constants := by
  intro D hD hn
  have a := layers_finite_of_components ρ f E O (components_finite_of_p1 ρ f E G.trivialLine)
  letI := (block_finite ρ f E O a (B := 0) le_rfl hD).1
  exact image_pos (restriction ρ f E O 0 D)
    (restriction_witness ρ f E O G.unit D hD hn)

theorem LogGeometry.images (G : LogGeometry ρ f E M O S L)
    (z : RCycle ι) (hz : M.IsAnticanonical z) :
    CycleDimensions.NonzeroImages M z (dimensions ρ f E S) (dimensions ρ f E O) := by
  intro B i hi hp hn
  have hB := (inner_nonneg M).trans hi
  let t := G.normal B i hB
  have hdeg : ∀ j, M.row (logClass z) j = (logDegree M j : ℚ) := by
    intro j
    rw [M.logClass_row hz]
    simp [logDegree]
  have hneg := CycleCohomologyData.permitted_negative_degree (M := M) (deg := logDegree M)
    (logClass z) B i hdeg hp
  have hdim := (dimensions_of_p1 ρ f E G.determinant hB i).1
  have h₀ : Module.finrank K (fieldH ρ f 0 (onComponent E L B i)) = 0 := by
    unfold hDim at hdim
    omega
  letI hL := (components_finite_of_p1 ρ f E G.determinant B i hB).1
  letI hO := (components_finite_of_p1 ρ f E G.trivialLine B i hB).1
  letI hS := (G.finiteS B i hB).1
  letI : Subsingleton (fieldH ρ f 0 (onComponent E L B i)) := Module.finrank_zero_iff.mp h₀
  have hsurj : Function.Surjective (fieldMap ρ f 0 t.normal) := by
    intro y
    have he : ExactAt (fieldMap ρ f 0 t.normal) (fieldMap ρ f 0 t.tangent) :=
      field_exact ρ f (ShortComplex.mk t.normal t.tangent t.zero) t.exactness 0
    unfold ExactAt at he
    refine LinearMap.mem_range.mp (show y ∈ LinearMap.range (fieldMap ρ f 0 t.normal) from ?_)
    rw [he, LinearMap.mem_ker]
    exact Subsingleton.elim _ _
  obtain ⟨u,v,comm,act⟩ := G.squares z hz B i hi hp hn hB
  have hc : algebraMap ℚ K (residue (logClass z) B i) ≠ 0 := by
    intro he
    exact hn ((algebraMap ℚ K).injective (he.trans (map_zero _).symm))
  exact Int.ofNat_le.mpr (residue_image_bound (restriction ρ f E S B (basisCycle i))
    (restriction ρ f E O B (basisCycle i)) (fieldMap ρ f 0 t.normal) hsurj u v _ hc comm act)

theorem LogGeometry.conormal [O.IsCoherent] [S.IsCoherent]
    (G : LogGeometry ρ f E M O S L) (simple : ∀ i j, M.Adjacent i j → M.entry i j = 1)
    (z : RCycle ι) (hz : M.IsAnticanonical z) :
    (dimensions ρ f E S).q0 (beforeZeros M z) (zeroBlock M z) ≤
    (dimensions ρ f E O).q0 (beforeZeros M z) (zeroBlock M z) := by
  have a := layers_finite_of_components ρ f E O (components_finite_of_p1 ρ f E G.trivialLine)
  have b := layers_finite_of_components ρ f E S G.finiteS
  have hB := beforeZeros_nonneg M z
  have hD := zeroBlock_nonneg M z
  letI hO := (block_finite ρ f E O a hB hD).1
  letI hS := (block_finite ρ f E S b hB hD).1
  obtain ⟨Z,⟨A₀⟩⟩ := G.zero z hz
  exact A₀.bound simple (M.leafPeelable_of_support_acyclic G.acyclic)

section Proper

variable [IsLocalRing A] [IsNoetherianRing A] [IsProper f] [O.IsCoherent] [S.IsCoherent]
  [L.IsCoherent] (r : ExceptionalFamily f E)

include r

theorem terminal_bound (G : LogGeometry ρ f E M O S L)
    (z : RCycle ι) (W : ICycle ι) (hz : M.IsAnticanonical z)
    (hw : M.LeastFeasible (logClass z) W) (hp : ∀ i, 0 < residue (logClass z) W i)
    (hW : 0 ≤ W) :
    (dimensions ρ f E S).h W ≤ (dimensions ρ f E L).h W + (dimensions ρ f E O).h W := by
  obtain ⟨l,hl⟩ := stable_equiv ρ f E L r W
  obtain ⟨s,hs⟩ := stable_equiv ρ f E S r W
  obtain ⟨o,ho⟩ := stable_equiv ρ f E O r W
  let n := l + s + o + 1
  obtain ⟨el⟩ := hl n (by unfold n; omega)
  obtain ⟨es⟩ := hs n (by unfold n; omega)
  obtain ⟨eo⟩ := ho n (by unfold n; omega)
  letI hL := (block_finite ρ f E L
    (layers_finite_of_components ρ f E L (components_finite_of_p1 ρ f E G.determinant))
    hW (uniform_nonneg n)).2
  letI hS := (block_finite ρ f E S (layers_finite_of_components ρ f E S G.finiteS)
    hW (uniform_nonneg n)).2
  letI hO := (block_finite ρ f E O
    (layers_finite_of_components ρ f E O (components_finite_of_p1 ρ f E G.trivialLine))
    hW (uniform_nonneg n)).2
  have h := terminal_dimension hp (G.terminal z W hz hw hp n (by unfold n; omega))
  rw [← el.finrank_eq, ← es.finrank_eq, ← eo.finrank_eq] at h
  change (Module.finrank K (fieldH ρ f 1 (twisted E S W)) : ℤ) ≤
    (Module.finrank K (fieldH ρ f 1 (twisted E L W)) : ℤ) +
      (Module.finrank K (fieldH ρ f 1 (twisted E O W)) : ℤ)
  exact_mod_cast h

/-- The technical inequality for the actual H¹ of S, conditional on
the indicated geometric data. No input is a bound on that dimension. -/
theorem logarithmic_bound [CharZero K] {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (G : LogGeometry ρ f E M O S L) :
    (hDim ρ f 1 S : ℤ) + M.matrixFramingSum ≤ 0 := by
  have a := components_finite_of_p1 ρ f E G.trivialLine
  have c := components_finite_of_p1 ρ f E G.determinant
  have o := dimensions_valid ρ f E O r (layers_finite_of_components ρ f E O a)
  have l := dimensions_valid ρ f E L r (layers_finite_of_components ρ f E L c)
  have s := dimensions_valid ρ f E S r (layers_finite_of_components ρ f E S G.finiteS)
  have rat : (dimensions ρ f E O).h 0 = 0 := by
    rw [dimensions_origin]
    letI : Subsingleton (fieldH ρ f 1 O) := G.rational
    letI : Finite (fieldH ρ f 1 O) := Finite.of_subsingleton
    unfold hDim
    rw [Module.finrank_zero_iff.mpr G.rational, Int.ofNat_zero]
  have simple : ∀ i j, M.Adjacent i j → M.entry i j = 1 := by
    intro i j h
    simpa only [offWeight, if_neg h.1] using R.simple i j h
  have hnode : ∃ i, 3 ≤ M.valency i := by
    obtain ⟨i,_,_,hi,_⟩ := G.nodes
    exact ⟨i,hi⟩
  have hc := M.cutConnected_of_connected G.connected
  obtain ⟨hd,hs⟩ := abc_diagonal_bounds b R
  rw [← dimensions_origin ρ f E S]
  apply CycleDimensions.abc_obstruction_bound b R s l o (dimensions_additive ρ f E r a c G.normal)
    (dimensions_line ρ f E r G.trivialLine) (dimensions_line ρ f E r G.determinant)
    rat G.units hc hnode (G.initial hd) G.images (G.conormal simple)
  intro z W hz hw hp
  exact terminal_bound r G z W hz hw hp
    (M.log_feasible_nonneg (M.anticanonical_pos hz hc hd hs) hw.1)

end Proper
end QHD.StacksBridge

#print axioms QHD.StacksBridge.LogGeometry.images
#print axioms QHD.StacksBridge.LogGeometry.conormal
#print axioms QHD.StacksBridge.terminal_bound
#print axioms QHD.StacksBridge.logarithmic_bound
