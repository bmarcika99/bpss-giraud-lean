import QHD.StacksBridge.AnalyticSurfacePoints

/-! # The two pencils on the surface

For s = a take the second pencil (b,c). For s = b − za take (a,c).
A common zero is in one of the three specified affine opens, whichever
direction of the second pencil is used.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open Stacks.Ample Stacks.ProjectiveFromSections
open Stacks.Cohomology.FormalFunctions (baseRingHom)

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 420000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

variable {Y : Scheme.{0}} {L : Y.Modules} [IsInvertibleModule Y L]

theorem section_nonzero_sub [AlgebraicGeometry.IsIntegral Y] (a b : Γ(L,⊤)) (hb : IsAffineOpen (nvOpen L b))
    (t : Γ(Y,⊤)) {x : Y} (h : x ∈ nvOpen L b) (h' : x ∉ nvOpen L a) :
    x ∈ nvOpen L (b - t • a) := by
  let U := nvOpen L b
  let R (s : Γ(L,⊤)) : Γ(Y,U) := ratio (id : Γ(L,⊤) → Γ(L,⊤)) b s
  have mul (s : Γ(L,⊤)) : R s • resT U b = resT U s :=
    ratio_smul (id : Γ(L,⊤) → Γ(L,⊤)) b s
  have test (s : Γ(L,⊤)) : Y.basicOpen (R s) = nvOpen L s ⊓ U :=
    Noether.ratio_open (id : Γ(L,⊤) → Γ(L,⊤)) b s
  let u := resO (le_top : U ≤ ⊤) t
  have e : R (b - t • a) = 1 - u * R a := by
    apply eq_of_smul_eq_smul b (le_refl U)
    rw [mul,sub_smul,one_smul,mul_smul,mul]
    exact (map_sub ((L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom) b (t • a)).trans
      (congrArg (fun y : Γ(L,U) => resT U b - y) (resM_smul le_top t a))
  let p := hb.primeIdealOf ⟨x,h⟩
  have ha : R a ∈ p.asIdeal := by
    by_contra hn
    have hm : x ∈ Y.basicOpen (R a) :=
      (hb.mem_basicOpen_iff_notMem_primeIdealOf ⟨x,h⟩ _).mpr hn
    rw [test] at hm
    exact h' hm.1
  have hu : u * R a ∈ p.asIdeal := p.asIdeal.mul_mem_left u ha
  have hz : R (b - t • a) ∉ p.asIdeal := by
    rw [e]
    intro hn
    have h1 := p.asIdeal.add_mem hn hu
    rw [sub_add_cancel] at h1
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have hm : x ∈ Y.basicOpen (R (b - t • a)) :=
    (hb.mem_basicOpen_iff_notMem_primeIdealOf ⟨x,h⟩ _).mpr hz
  rw [test] at hm
  exact hm.1

variable (r : Y ⟶ complexSpec)

def sectionDirection (a b : Γ(L,⊤)) (z : Option ℂ) : Γ(L,⊤) :=
  match z with
  | none => a
  | some t => b - baseRingHom ℂ r t • a

def ZeroPair (u v : Γ(L,⊤)) : Set (Point r (𝟙 complexSpec)) :=
  {x | center x ∉ nvOpen L u ∧ center x ∉ nvOpen L v}

theorem finite_second_directions [IsProper r] [AlgebraicGeometry.IsIntegral Y] (s d c : Γ(L,⊤))
    (hd : IsAffineOpen (nvOpen L d)) (hc : IsAffineOpen (nvOpen L c))
    (cover : ∀ x : Y, x ∈ nvOpen L s ∨ x ∈ nvOpen L d ∨ x ∈ nvOpen L c)
    (w : Option ℂ) : (ZeroPair r s (sectionDirection r d c w)).Finite := by
  have cl (t : Γ(L,⊤)) :
      IsClosed ((nvOpen L s : Set Y)ᶜ ∩ (nvOpen L t : Set Y)ᶜ) :=
    (nvOpen L s).isOpen.isClosed_compl.inter (nvOpen L t).isOpen.isClosed_compl
  cases w with
  | none =>
    apply finite_centers_in_affine r hc (cl d)
    intro x hx
    exact ((cover x).resolve_left hx.1).resolve_left hx.2
  | some t =>
    apply finite_centers_in_affine r hd (cl (c - baseRingHom ℂ r t • d))
    intro x hx
    by_contra hn
    have he := ((cover x).resolve_left hx.1).resolve_left hn
    exact hx.2 (section_nonzero_sub d c hc _ he hn)

theorem triple_directions [IsProper r] [AlgebraicGeometry.IsIntegral Y] (a b c : Γ(L,⊤))
    (h : AffineTriple (nvOpen L a) (nvOpen L b) (nvOpen L c)) (z : Option ℂ) :
    (∃ x : Y, x ∈ nvOpen L (sectionDirection r a b z)) ∧
    ∃ d : Γ(L,⊤), ∀ w : Option ℂ,
      (ZeroPair r (sectionDirection r a b z) (sectionDirection r d c w)).Finite := by
  obtain ⟨ha,hb,hc,hu,⟨v,hva,hvb⟩,_,cov⟩ := h
  cases z with
  | none => exact ⟨hu,b,finite_second_directions r a b c hb hc cov⟩
  | some t =>
    refine ⟨⟨v,section_nonzero_sub a b hb _ hvb hva⟩,a,?_⟩
    apply finite_second_directions r _ a c ha hc
    intro x
    by_cases hxa : x ∈ nvOpen L a
    · exact Or.inr (Or.inl hxa)
    rcases (cov x).resolve_left hxa with hxb | hxc
    · exact Or.inl (section_nonzero_sub a b hb _ hxb hxa)
    · exact Or.inr (Or.inr hxc)

end QHD.StacksBridge.Analytification
