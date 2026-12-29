import QHD.Deformation.DifferentialCover
import QHD.Deformation.GenericDirection

/-! A chart over the parameter complement supplies du,dv modulo dt
and a functional picking out dt. All identities are written after
clearing denominators. The existence of such charts is an input. -/

noncomputable section

namespace QHD.Deformation

variable {K B A : Type*} [Field K] [CommRing B] [CommRing A] [Algebra K B] [Algebra K A]
    {t : B} {π : B →ₐ[K] A}

def parameterValues (K : Type*) [Field K] {B : Type*} [CommRing B] [Algebra K B]
    (t : B) : Ideal B where
  carrier := {s | ∃ d : Derivation K B B, d t = s}
  zero_mem' := ⟨0,rfl⟩
  add_mem' := by
    rintro a b ⟨d,rfl⟩ ⟨e,rfl⟩
    exact ⟨d+e,rfl⟩
  smul_mem' := by
    rintro a b ⟨d,rfl⟩
    exact ⟨a • d,rfl⟩

/-- On D(s) we require generation by du,dv,dt and a splitting along dt.
The functional is defined on Ω[B/K] before localization. -/
def smoothDenominators (K : Type*) [Field K] {B : Type*} [CommRing B] [Algebra K B]
    (t : B) : Set B :=
  {s | (∃ u v, DifferentialChart K t s u v) ∧
    ∃ ℓ : KaehlerDifferential K B →ₗ[B] B, ℓ (KaehlerDifferential.D K B t) = s}

def SmoothCover (K : Type*) [Field K] {B : Type*} [CommRing B] [Algebra K B]
    (t : B) : Prop :=
  t ∈ (Ideal.span (smoothDenominators K t)).radical

theorem SmoothCover.consequences (h : SmoothCover K t) :
    DifferentialCover K t ∧ ∃ (n : ℕ) (D : Derivation K B B), D t = t ^ n := by
  obtain ⟨n,hn⟩ := h
  have hc : Ideal.span (smoothDenominators K t) ≤
      Ideal.span {s : B | ∃ u v, DifferentialChart K t s u v} := by
    apply Ideal.span_le.mpr
    rintro s ⟨hs,_⟩
    exact Ideal.subset_span hs
  have hd : Ideal.span (smoothDenominators K t) ≤ parameterValues K t := by
    apply Ideal.span_le.mpr
    rintro s ⟨_,ℓ,hℓ⟩
    exact ⟨ℓ.compDer (KaehlerDifferential.D K B),hℓ⟩
  exact ⟨⟨n,hc hn⟩,n,hd hn⟩

theorem SpecialFibre.nontrivial_of_cover [CharZero K] (P : SpecialFibre π t)
    (F : SingularFrame K A) (h : SmoothCover K t) :
    Nontrivial (liftingQuotient π t) := by
  obtain ⟨hc,hd⟩ := h.consequences
  exact P.defect_nontrivial (P.surfaceRank F hc) hd

/-- A separate splitting on the parameter localization also suffices.
Here no chartwise functional on absolute differentials is required. -/
theorem SpecialFibre.nontrivial_of_localization [CharZero K] (P : SpecialFibre π t)
    (F : SingularFrame K A) (h : DifferentialCover K t)
    {C : Type*} [CommRing C] [Algebra K C] (G : GenericDirection K t C) :
    Nontrivial (liftingQuotient π t) :=
  P.defect_nontrivial (P.surfaceRank F h) G.power

end QHD.Deformation

#print axioms QHD.Deformation.SmoothCover.consequences
#print axioms QHD.Deformation.SpecialFibre.nontrivial_of_cover
#print axioms QHD.Deformation.SpecialFibre.nontrivial_of_localization
