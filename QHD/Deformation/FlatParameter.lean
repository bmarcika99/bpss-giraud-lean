import QHD.Deformation.LocalizedCoordinates
import QHD.Deformation.CotangentFrame
import Mathlib.RingTheory.Flat.Basic

/-! # The lifting defect over a flat one-parameter base -/

noncomputable section

namespace QHD.Deformation

variable {K A B R : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [CommRing R] [IsDomain R]
    [Algebra R B] [Module.Flat R B] {π : B →ₐ[K] A} {t : B}

/-- A special fibre cut out by the image of a nonzero parameter
on an integral base. -/
theorem SpecialFibre.of_flat (s : R) (hs : s ≠ 0) (ht : t = algebraMap R B s)
    (onto : Function.Surjective π) (cut : RingHom.ker π.toRingHom = Ideal.span {t}) :
    SpecialFibre π t where
  onto := onto
  kernel b := by
    change b ∈ RingHom.ker π.toRingHom ↔ _
    rw [cut,Ideal.mem_span_singleton] <;> rfl
  regular := by
    have reg : IsSMulRegular R s := fun _ _ h => mul_left_cancel₀ hs h
    rw [ht]
    exact IsSMulRegular.of_flat (S := B) reg

theorem nontrivial_lifting_of_flat [CharZero K] [IsNoetherianRing B] [Algebra.EssFiniteType K B]
    (s : R) (hs : s ≠ 0) (ht : t = algebraMap R B s)
    (onto : Function.Surjective π) (cut : RingHom.ker π.toRingHom = Ideal.span {t})
    (q : A →ₐ[K] K) (sing : 3 ≤ Module.finrank K (Point.ideal q).Cotangent)
    (smooth : LocalCoordinates K t) : Nontrivial (liftingQuotient π t) :=
  (SpecialFibre.of_flat s hs ht onto cut).nontrivial_of_cover
    (Point.singularFrame q sing) smooth.cover_of_essFiniteType

end QHD.Deformation

#print axioms QHD.Deformation.SpecialFibre.of_flat
#print axioms QHD.Deformation.nontrivial_lifting_of_flat
