import QHD.StacksBridge.ProjectiveComponents

/-! The quotient of the tangent sheaf by log fields has a filtration
by the normal bundles on the embedded lines. It suffices to specify
this filtration on X. Its cohomology and the correction term in the
tangent dimension formula are computed here. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace QHD.StacksBridge
open QHD.Numerical

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
variable {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
variable {ρ : K →+* A} {f : X ⟶ Spec (.of A)}

theorem EmbeddedLine.normal_cohomology (C : EmbeddedLine ρ f) (d : ℤ) (hd : d ≤ -2) :
    finite01 ρ f (C.push d) ∧ hDim ρ f 0 (C.push d) = 0 ∧
    (hDim ρ f 1 (C.push d) : ℤ) = -d-1 ∧ Subsingleton (fieldH ρ f 2 (C.push d)) := by
  let e₀ := (C.cohomology d 0).toLinearEquiv
  let e₁ := (C.cohomology d 1).toLinearEquiv
  let e₂ := (C.cohomology d 2).toLinearEquiv
  refine ⟨⟨((p1H0Basis K d).map e₀.symm).finiteDimensional_of_finite,
    ((p1H1Basis K d).map e₁.symm).finiteDimensional_of_finite⟩, ?_, ?_, ?_⟩
  · unfold hDim
    rw [e₀.finrank_eq, p1_h0_finrank]
    omega
  · unfold hDim
    rw [e₁.finrank_eq, p1_h1_finrank]
    omega
  · have hz : Subsingleton (P1Coh K d 2) :=
      ModuleCat.subsingleton_of_isZero (p1_higher_isZero K d 0)
    exact ⟨fun x y => e₂.injective (hz.elim _ _)⟩

/-- Only the sheaf filtration is required. No compatibility of a choice
of splitting with restriction maps or derived functors is used. -/
inductive NormalLayers (C : ι → EmbeddedLine ρ f) (M : Intersection ι) :
    List ι → X.Modules → Prop where
  | empty (N : X.Modules) (h : IsZero N) : NormalLayers C M [] N
  | step (i : ι) (l : List ι) (N P : X.Modules)
      (seq : NormalSequence ((C i).push (M.entry i i)) N P)
      (prev : NormalLayers C M l P) : NormalLayers C M (i :: l) N

variable {C : ι → EmbeddedLine ρ f} {S T N : X.Modules}

theorem NormalLayers.dimensions {l : List ι} (h : NormalLayers C M l N)
    (hd : ∀ i, M.entry i i ≤ -2) :
    finite01 ρ f N ∧ hDim ρ f 0 N = 0 ∧
    (hDim ρ f 1 N : ℤ) = (l.map (fun i => -M.entry i i - 1)).sum := by
  induction h with
  | empty N z =>
    obtain ⟨a,b,c⟩ := finite01_zero ρ f z
    exact ⟨a,b,by simp [c]⟩
  | step i l N P seq _ ih =>
    obtain ⟨fp,p₀,p₁⟩ := ih
    obtain ⟨fa,a₀,a₁,a₂⟩ := (C i).normal_cohomology _ (hd i)
    let T := ShortComplex.mk seq.normal seq.tangent seq.zero
    have fn : finite01 ρ f N := field_finite_middle ρ f T seq.exactness fa fp
    have hdim := field_dimensions ρ f T seq.exactness fa fn fp
      (field_surjective ρ f T seq.exactness 1 a₂)
    have h₀ : hDim ρ f 0 N ≤ hDim ρ f 0 ((C i).push (M.entry i i)) + hDim ρ f 0 P :=
      hdim.2.1
    have he : fieldEuler ρ f N =
        fieldEuler ρ f ((C i).push (M.entry i i)) + fieldEuler ρ f P := hdim.1
    unfold fieldEuler at he
    rw [List.map_cons, List.sum_cons]
    exact ⟨fn,by omega,by omega⟩

structure TangentRestriction (C : ι → EmbeddedLine ρ f) (M : Intersection ι)
    (S T N : X.Modules) where
  seq : NormalSequence S T N
  layers : NormalLayers C M (Finset.univ : Finset ι).toList N

theorem TangentRestriction.normal_dimensions (D : TangentRestriction C M S T N)
    (hd : ∀ i, M.entry i i ≤ -2) :
    Subsingleton (fieldH ρ f 0 N) ∧ FiniteDimensional K (fieldH ρ f 1 N) ∧
    (hDim ρ f 1 N : ℤ) = ∑ i, (-M.entry i i - 1) := by
  obtain ⟨⟨h₀,h₁⟩,a,b⟩ := D.layers.dimensions hd
  rw [Finset.sum_map_toList] at b
  unfold hDim at a
  exact ⟨Module.finrank_zero_iff.mp a,h₁,b⟩

end QHD.StacksBridge

#print axioms QHD.StacksBridge.EmbeddedLine.normal_cohomology
#print axioms QHD.StacksBridge.NormalLayers.dimensions
#print axioms QHD.StacksBridge.TangentRestriction.normal_dimensions
