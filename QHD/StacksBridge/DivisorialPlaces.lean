import QHD.StacksBridge.DivisorialAtlas

/-! # The codimension-one test on each affine

Use the same ordinary charts on all opens containing their centers.
At a height-one prime on the boundary, containment of the component
ideal is equality by the principal ideal theorem.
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

def places (E : ι → X.IdealSheafData) (h : Coefficients ρ f)
    (B : ParameterAtlas d) (U : X.affineOpens) : Places B.atlas where
  meets _ := True
  other := {b | b ∈ B.atlas.ordinary ∧ ∃ x : Ordinary E, x.val ∈ U.val ∧ b.R = ring h x.val}
  ordinary := fun _ hb => hb.1

theorem places_mono (l : W.val ≤ U.val) :
    (places E h B W).other ⊆ (places E h B U).other := by
  rintro b ⟨hb,x,hx,e⟩
  exact ⟨hb,x,l hx,e⟩

theorem covers_ordinary (Z : Centered D h B) :
    B.atlas.ordinary ⊆ (places E h B (firstOpen V)).other ∪
      (places E h B (secondOpen V)).other := by
  intro b hb
  obtain ⟨x,e⟩ := Z.location b hb
  rcases covers_point V x.val with hx|hx
  · exact Or.inl ⟨hb,x,hx,e⟩
  · exact Or.inr ⟨hb,x,hx,e⟩

variable [Nonempty U.val]

theorem regular (Z : Centered D h B) (C : Centers E (center D) U)
    (t : Γ(X,U.val)) (p : (places E h B U).Point) :
    generic X U.val t ∈ ((places E h B U).chart p).R := by
  rcases p with i|b
  · change generic X U.val t ∈ (B.atlas.branch i.val).chart.R
    rw [Z.branch]
    exact (at_center D h C i.val).regular t
  · obtain ⟨x,hx,e⟩ := b.property.2
    change generic X U.val t ∈ b.val.R
    rw [e]
    exact (atPoint h U.property ⟨x.val,hx⟩).regular t

theorem ordinary_values (b : Chart d.plane) (hb : b ∈ (places E h B U).other) :
    b.LocalValues (generic X U.val) := by
  obtain ⟨x,hx,e⟩ := hb.2
  exact (atPoint h U.property ⟨x.val,hx⟩).localValues b e

variable [IsLocallyNoetherian X] [(structureModule X).IsCoherent]

theorem center_height (snc : D.transverse) (C : Centers E (center D) U) (i : ι) :
    ((E i).ideal U).height = 1 := by
  have e := stalk_dimension U.property ⟨center D i,C.mem i⟩
  rw [C.prime i] at e
  apply WithBot.coe_inj.mp
  exact e.symm.trans (center_dimension D snc i)

theorem detects (snc : D.transverse) (Z : Centered D h B) (C : Centers E (center D) U)
    (q : PrimeSpectrum Γ(X,U.val)) (hq : q.asIdeal.height = 1) :
    ∃ p : (places E h B U).Point, ∀ y ∈ ((places E h B U).chart p).R,
      ∃ a s : Γ(X,U.val), s ∉ q.asIdeal ∧ y = generic X U.val a * (generic X U.val s)⁻¹ := by
  obtain ⟨x,hx⟩ := point_of_prime U.property q
  by_cases onE : ∃ i, x.val ∈ (E i).support
  · obtain ⟨i,hi⟩ := onE
    have le := (support_iff (E i) U x).mp hi
    rw [hx] at le
    have eq : (E i).ideal U = q.asIdeal := by
      by_contra hn
      letI := C.isPrime i
      have he := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne le hn)
      rw [center_height snc C i,hq] at he
      exact (not_le_of_gt (show (1 : ℕ∞) < 1 + 1 by norm_num)) he
    refine ⟨.inl ⟨i,trivial⟩,?_⟩
    intro y hy
    change y ∈ (B.atlas.branch i).chart.R at hy
    rw [Z.branch] at hy
    rw [← eq]
    exact (at_center D h C i).detects y hy
  · have hd : ringKrullDim (X.presheaf.stalk x.val) = 1 := by
      have e := stalk_dimension U.property x
      rw [hx,hq] at e
      exact e
    let x' : Ordinary E := ⟨x.val,hd,fun i hi => onE ⟨i,hi⟩⟩
    obtain ⟨b,hb,e⟩ := Z.chart x'
    refine ⟨.inr ⟨b,hb,x',x.property,e⟩,?_⟩
    intro y hy
    change y ∈ b.R at hy
    rw [e] at hy
    rw [← hx]
    exact (atPoint h U.property x).detects y hy

theorem normalPlaces (snc : D.transverse)
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (Z : Centered D h B) (C : Centers E (center D) U) :
    NormalPlaces (places E h B U) (generic X U.val) where
  domain := inferInstance
  noetherian := IsLocallyNoetherian.component_noetherian U
  normal := affine_normal normal U.property
  fraction := generic_fraction U.property
  regular := regular Z C
  detects := detects snc Z C

end QHD.StacksBridge.OpenCech.CodimOne
