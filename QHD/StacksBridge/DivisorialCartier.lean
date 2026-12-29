import QHD.StacksBridge.DivisorialPlaces

/-! # Component equations in the scalar test

At its own generic point the equation on any of the three opens
differs from the chosen parameter by a unit. At every other place
the equation itself is a unit.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech.CodimOne
open QHD.Numerical QHD.Log QHD.Log.Divisorial

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 300000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {V : Cover X} {U W : X.affineOpens}
    [IsProper f] [IsIntegral X] [Algebra ℚ K] [CharZero K] [Algebra K X.functionField]
    {d : PowerData K X.functionField M} {B : ParameterAtlas d}

variable {D : TangentCharts Y E M V} {h : Coefficients ρ f}

variable [Nonempty U.val] [(structureModule X).IsCoherent]

theorem equation_nonzero (h : Coefficients ρ f) (snc : D.transverse)
    (l : V.over ≤ U.val) (G : ∀ i, ComponentEquation E i U) (i : ι) :
    generic X U.val (G i).x ≠ 0 := by
  obtain ⟨_,_,b,_,_,eb⟩ := equation_ratios D h l G i i
  intro e
  apply parameter_ne D snc i
  rw [eb,e,mul_zero]

theorem exceptional_scale (snc : D.transverse) (Z : Centered D h B)
    (C : Centers E (center D) U) (l : V.over ≤ U.val)
    (G : ∀ i, ComponentEquation E i U) (i k : ι) :
    let T := (B.atlas.branch k).chart
    let y := (T.x ^ basisCycle i k)⁻¹ * generic X U.val (G i).x
    y ∈ T.R ∧ y⁻¹ ∈ T.R := by
  dsimp only
  rw [Z.branch,Z.equation]
  obtain ⟨a,ha,b,hb,ea,eb⟩ := equation_ratios D h l G i k
  have nr := parameter_ne D snc i
  have ny := equation_nonzero h snc l G i
  by_cases same : k = i
  · subst k
    rw [basisCycle_same,zpow_one]
    constructor
    · rw [ea,mul_comm a,inv_mul_cancel_left₀ nr]
      exact ha
    · rw [mul_inv_rev,inv_inv,eb,mul_comm b,inv_mul_cancel_left₀ ny]
      exact hb
  · simp only [basisCycle,if_neg same,zpow_zero,inv_one,one_mul]
    refine ⟨(at_center D h C k).regular _,?_⟩
    letI : Nonempty V.U := ⟨⟨center D k,(first_centers D).mem k⟩⟩
    have hu : (parameter D i)⁻¹ ∈ ring h (center D k) := by
      rw [parameter_eq]
      exact (((at_center D h (first_centers D) k).units (D.onU i).x).mpr
        (other_equation D snc (Ne.symm same))).2
    have e : (generic X U.val (G i).x)⁻¹ = (parameter D i)⁻¹ * b := by
      apply mul_right_cancel₀ ny
      rw [inv_mul_cancel₀ ny,mul_assoc,← eb,inv_mul_cancel₀ nr]
    rw [e]
    exact (ring h (center D k)).mul_mem hu hb

theorem ordinary_scale (G : ∀ i, ComponentEquation E i U) (i : ι)
    (b : Chart d.plane) (hb : b ∈ (places E h B U).other) :
    generic X U.val (G i).x ∈ b.R ∧ (generic X U.val (G i).x)⁻¹ ∈ b.R := by
  obtain ⟨x,hx,e⟩ := hb.2
  rw [e]
  let z : U.val := ⟨x.val,hx⟩
  have loc := atPoint h U.property z
  have ne : (G i).x ∉ (U.property.primeIdealOf z).asIdeal := by
    intro hi
    apply x.property.2 i
    apply (support_iff (E i) U z).mpr
    intro t ht
    obtain ⟨r,rfl⟩ := ((G i).ideal t).mp ht
    exact Ideal.mul_mem_right r _ hi
  exact ⟨loc.regular _,((loc.units _).mpr ne).2⟩

def componentCartier (snc : D.transverse) (Z : Centered D h B)
    (C : Centers E (center D) U) (l : V.over ≤ U.val)
    (G : ∀ i, ComponentEquation E i U) (i : ι) :
    (places E h B U).Cartier (generic X U.val) i ((E i).ideal U) := by
  refine Divisorial.cartier (U := places E h B U) (j := generic X U.val)
    i _ (G i).x (G i).ideal (equation_nonzero h snc l G i) (regular Z C) ?_
  rintro (k|b)
  · exact exceptional_scale snc Z C l G i k.val
  · simp only [Places.factor,Places.order,Places.chart,zpow_zero,inv_one,one_mul]
    exact ordinary_scale (B := B) (h := h) G i b.val b.property

def ringData [IsLocallyNoetherian X] (snc : D.transverse)
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (Z : Centered D h B) (C : Centers E (center D) U)
    (l : V.over ≤ U.val) (G : ∀ i, ComponentEquation E i U) :
    AffineRingData E B.atlas U where
  places := places E h B U
  visible i := ⟨fun _ => C.visible i,fun _ => trivial⟩
  j := generic X U.val
  normal := normalPlaces snc normal Z C
  cartier := componentCartier snc Z C l G

end QHD.StacksBridge.OpenCech.CodimOne
