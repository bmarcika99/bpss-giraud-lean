import QHD.StacksBridge.ExceptionalCenters
import QHD.StacksBridge.DifferentialFrames
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! # Equations at the generic points

Transversality forces a primitive differential and separates the
component primes. The two affine equations generate the same ideal on
the actual intersection, so they differ by a unit there.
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
    [IsProper f] [IsIntegral X]

variable (D : TangentCharts Y E M V)

def parameter (i : ι) : X.functionField :=
  letI : Nonempty V.U := ⟨⟨center D i,(first_centers D).mem i⟩⟩
  generic X V.U (D.onU i).x

theorem parameter_eq [Nonempty V.U] (i : ι) :
    parameter D i = generic X V.U (D.onU i).x := rfl

theorem equation_mem (i : ι) :
    (D.onU i).x ∈ (E i).ideal (firstOpen V) :=
  ((D.onU i).ideal _).mpr (dvd_refl _)

section

variable [(structureModule X).IsCoherent] (snc : D.transverse)
include snc

theorem primitive_equation (i : ι) :
    letI : Algebra K Γ(X,V.U) := sectionAlgebra ρ f V.U
    ∃ δ : Derivation K Γ(X,V.U) Γ(X,V.U), δ (D.onU i).x ∉ (E i).ideal (firstOpen V) := by
  letI : Algebra K Γ(X,V.U) := sectionAlgebra ρ f V.U
  letI : Algebra K Γ(X,V.V) := sectionAlgebra ρ f V.V
  letI : Algebra K Γ(X,V.over) := sectionAlgebra ρ f V.over
  exact Divisorial.Transverse.derivative snc.left _ ((first_centers D).isPrime i).ne_top i
    (equation_mem D i)

theorem other_equation {i k : ι} (ne : k ≠ i) :
    (D.onU k).x ∉ (E i).ideal (firstOpen V) := by
  letI : Algebra K Γ(X,V.U) := sectionAlgebra ρ f V.U
  letI : Algebra K Γ(X,V.V) := sectionAlgebra ρ f V.V
  letI : Algebra K Γ(X,V.over) := sectionAlgebra ρ f V.over
  intro h
  exact Divisorial.Transverse.separate snc.left _ ((first_centers D).isPrime i).ne_top
    (i := i) (k := k) (equation_mem D i) ne (((D.onU i).ideal _).mp h)

theorem equation_ne (i : ι) : (D.onU i).x ≠ 0 := by
  letI : Algebra K Γ(X,V.U) := sectionAlgebra ρ f V.U
  obtain ⟨δ,hδ⟩ := primitive_equation D snc i
  intro e
  apply hδ
  rw [e,map_zero]
  exact Ideal.zero_mem _

theorem parameter_ne (i : ι) : parameter D i ≠ 0 := by
  letI : Nonempty V.U := ⟨⟨center D i,(first_centers D).mem i⟩⟩
  rw [parameter_eq D i]
  exact fun h => equation_ne D snc i (generic_injective V.U (h.trans (map_zero _).symm))

theorem center_dimension [IsLocallyNoetherian X] (i : ι) :
    ringKrullDim (X.presheaf.stalk (center D i)) = 1 := by
  let u := firstOpen V
  letI : Nonempty V.U := ⟨⟨center D i,(first_centers D).mem i⟩⟩
  letI : IsNoetherianRing Γ(X,V.U) := IsLocallyNoetherian.component_noetherian u
  have h : (E i).ideal u = Ideal.span {(D.onU i).x} := by
    ext z
    exact ((D.onU i).ideal z).trans Ideal.mem_span_singleton.symm
  have nu : ¬ IsUnit (D.onU i).x :=
    fun hu => ((first_centers D).isPrime i).ne_top
      (Ideal.eq_top_of_isUnit_mem _ (equation_mem D i) hu)
  have he := Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr (equation_ne D snc i)) nu
  have ex := stalk_dimension u.property ⟨center D i,(first_centers D).mem i⟩
  rw [(first_centers D).prime i,h,he] at ex
  exact ex

end

variable [Algebra K X.functionField] (h : Coefficients ρ f)

theorem at_center [Nonempty U.val] (C : Centers E (center D) U) (i : ι) :
    AtPrime (generic X U.val) ((E i).ideal U) (ring h (center D i)) := by
  rw [← C.prime i]
  exact atPoint h U.property ⟨center D i,C.mem i⟩

theorem parameter_nonunit [(structureModule X).IsCoherent] (snc : D.transverse) (i : ι) :
    (parameter D i)⁻¹ ∉ ring h (center D i) := by
  letI : Nonempty V.U := ⟨⟨center D i,(first_centers D).mem i⟩⟩
  have e := (at_center D h (first_centers D) i).units (D.onU i).x
  intro hi
  rw [← parameter_eq D i] at e
  exact e.mp ⟨parameter_ne D snc i,hi⟩ (equation_mem D i)

theorem equation_ratios [Nonempty U.val] (l : V.over ≤ U.val)
    (G : ∀ i, ComponentEquation E i U) (i k : ι) :
    ∃ a ∈ ring h (center D k), ∃ b ∈ ring h (center D k), generic X U.val (G i).x = a * parameter D i ∧
      parameter D i = b * generic X U.val (G i).x := by
  letI : Nonempty V.U := ⟨⟨center D i,(first_centers D).mem i⟩⟩
  letI : Nonempty V.over := ⟨centerPoint D i⟩
  let e := (D.onU i).restrictTo (V := commonOpen f V) V.l
  let g := (G i).restrictTo (V := commonOpen f V) l
  obtain ⟨a,ha⟩ := e.multiple g
  obtain ⟨b,hb⟩ := g.multiple e
  have he : generic X V.over e.x = parameter D i :=
    generic_res V.l (D.onU i).x
  have hg : generic X V.over g.x = generic X U.val (G i).x :=
    generic_res l (G i).x
  have reg := (at_center D h (common_centers D) k).regular
  refine ⟨generic X V.over a,reg a,generic X V.over b,reg b,?_,?_⟩
  · rw [← hg,ha,map_mul,he]
  · rw [← he,hb,map_mul,hg]

end QHD.StacksBridge.OpenCech.CodimOne
