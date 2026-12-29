import QHD.Deformation.LiftingDefect

/-!
# Lifting derivations on a principal special fibre

Let π : B → A be reduction modulo a regular parameter t. We work
directly with K-derivations. If D(t) = t^(n+1), D reduces to a derivation
of A. A vertical lift E of that derivation would make (D-E)/t another
derivation, taking t to t^n. This gives a nonliftable derivation as soon
as some power occurs and 1 does not. No finiteness of a Jacobian module
or presentation by equations is needed.
-/

noncomputable section

namespace QHD.Deformation

variable {K B A : Type*} [Field K] [CommRing B] [CommRing A]
  [Algebra K B] [Algebra K A]

structure SpecialFibre (π : B →ₐ[K] A) (t : B) : Prop where
  onto : Function.Surjective π
  kernel : ∀ b, π b = 0 ↔ ∃ c, b = t * c
  regular : Function.Injective (fun b : B => t * b)

variable {π : B →ₐ[K] A} {t : B}

theorem SpecialFibre.closed (F : SpecialFibre π t) : π t = 0 :=
  (F.kernel t).mpr ⟨1,(mul_one t).symm⟩

/-- Only tangency to the special fibre is needed for reduction. -/
theorem SpecialFibre.reduce (F : SpecialFibre π t) (D : Derivation K B B)
    (ht : π (D t) = 0) :
    ∃ d : Derivation K A A, ∀ b, d (π b) = π (D b) := by
  let q := π.toLinearMap
  let v : B →ₗ[K] A := q.comp D.toLinearMap
  have hs : Function.Surjective q := F.onto
  have hk : LinearMap.ker q ≤ LinearMap.ker v := by
    intro b hb
    obtain ⟨c,rfl⟩ := (F.kernel b).mp (LinearMap.mem_ker.mp hb)
    apply LinearMap.mem_ker.mpr
    change π (D (t * c)) = 0
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      F.closed, ht, zero_mul, mul_zero, add_zero]
  let d : A →ₗ[K] A := (LinearMap.liftOfSurjective (f := q) hs) ⟨v,hk⟩
  have hd : ∀ b, d (π b) = π (D b) :=
    fun b => LinearMap.equivOfSurjective_apply (f := q) hs hk (m := b)
  have he : ∀ a b, d (a*b) = a • d b + b • d a := by
    intro a b
    obtain ⟨x,rfl⟩ := F.onto a
    obtain ⟨y,rfl⟩ := F.onto b
    rw [← map_mul, hd, hd, hd, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul]
  exact ⟨Derivation.mk' d he, hd⟩

/-- Division here takes place in B, even when B has zero divisors. -/
theorem SpecialFibre.divide (F : SpecialFibre π t) (D : Derivation K B B)
    (h : ∀ b, π (D b) = 0) :
    ∃ E : Derivation K B B, ∀ b, t * E b = D b := by
  choose e he using fun b => (F.kernel (D b)).mp (h b)
  have hm : ∀ b, t * e b = D b := fun b => (he b).symm
  let v : B →ₗ[K] B :=
    { toFun := e
      map_add' := by
        intro a b
        apply F.regular
        change t * e (a+b) = t * (e a + e b)
        rw [mul_add, hm, hm, hm, map_add]
      map_smul' := by
        intro k a
        apply F.regular
        change t * e (k • a) = t * (k • e a)
        rw [mul_smul_comm, hm, hm, Derivation.map_smul] }
  have hv : ∀ a b, v (a*b) = a • v b + b • v a := by
    intro a b
    apply F.regular
    change t * e (a*b) = t * (a • e b + b • e a)
    simp only [smul_eq_mul, mul_add, mul_left_comm t a, mul_left_comm t b,
      hm, Derivation.leibniz]
  exact ⟨Derivation.mk' v hv, hm⟩

/-- The subspace of special derivations admitting a lift with D(t) = 0. -/
def verticalImage (π : B →ₐ[K] A) (t : B) : Submodule K (Derivation K A A) where
  carrier := {d | ∃ D : Derivation K B B, D t = 0 ∧ ∀ b, d (π b) = π (D b)}
  zero_mem' := by
    refine ⟨0,rfl,?_⟩
    intro b
    exact (map_zero π).symm
  add_mem' := by
    rintro d e ⟨D,hD,rD⟩ ⟨E,hE,rE⟩
    refine ⟨D+E,?_,?_⟩
    · change D t + E t = 0
      rw [hD,hE,add_zero]
    · intro b
      change d (π b) + e (π b) = π (D b + E b)
      rw [map_add, rD, rE]
  smul_mem' := by
    rintro k d ⟨D,hD,rD⟩
    refine ⟨k • D,?_,?_⟩
    · change k • D t = 0
      rw [hD,smul_zero]
    · intro b
      change k • d (π b) = π (k • D b)
      rw [rD, map_smul]

abbrev liftingQuotient (π : B →ₐ[K] A) (t : B) :=
  Derivation K A A ⧸ verticalImage π t

theorem SpecialFibre.lower (F : SpecialFibre π t) {s : B}
    (D : Derivation K B B) (hD : D t = t * s)
    (d : Derivation K A A) (hd : ∀ b, d (π b) = π (D b))
    (hl : d ∈ verticalImage π t) : ∃ U : Derivation K B B, U t = s := by
  obtain ⟨E,hE,h⟩ := hl
  have hz : ∀ b, π ((D - E) b) = 0 := by
    intro b
    change π (D b - E b) = 0
    rw [map_sub, ← hd, ← h, sub_self]
  obtain ⟨U,hu⟩ := F.divide (D-E) hz
  refine ⟨U,F.regular ?_⟩
  change t * U t = t * s
  rw [hu]
  change D t - E t = t * s
  rw [hD,hE,sub_zero]

theorem SpecialFibre.nonliftable (F : SpecialFibre π t)
    (noUnit : ∀ D : Derivation K B B, D t ≠ 1)
    (power : ∃ (n : ℕ) (D : Derivation K B B), D t = t ^ n) :
    ∃ d : Derivation K A A, d ∉ verticalImage π t := by
  obtain ⟨n,D,hD⟩ := power
  induction n generalizing D with
  | zero => exact (noUnit D (hD.trans (pow_zero t))).elim
  | succ n ih =>
    rw [pow_succ'] at hD
    obtain ⟨d,hd⟩ := F.reduce D (by rw [hD,map_mul,F.closed,zero_mul])
    by_cases h : d ∈ verticalImage π t
    · obtain ⟨U,hU⟩ := F.lower D hD d hd h
      exact ih U hU
    · exact ⟨d,h⟩

theorem SpecialFibre.defect_nontrivial [CharZero K] (F : SpecialFibre π t)
    (rank : SurfaceRank K t)
    (power : ∃ (n : ℕ) (D : Derivation K B B), D t = t ^ n) :
    Nontrivial (liftingQuotient π t) := by
  have hu : ∀ D : Derivation K B B, D t ≠ 1 := fun D h =>
    no_horizontal_derivation t (volumeIdeal K t) rank.proper rank.generic D h
      (volumeIdeal_stable D h)
  obtain ⟨d,hd⟩ := F.nonliftable hu power
  refine ⟨⟨(verticalImage π t).mkQ d, 0, fun h => hd ?_⟩⟩
  simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using h

end QHD.Deformation

#print axioms QHD.Deformation.SpecialFibre.reduce
#print axioms QHD.Deformation.SpecialFibre.divide
#print axioms QHD.Deformation.SpecialFibre.nonliftable
#print axioms QHD.Deformation.SpecialFibre.defect_nontrivial
