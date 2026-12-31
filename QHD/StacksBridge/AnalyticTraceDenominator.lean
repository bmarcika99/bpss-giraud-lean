import QHD.StacksBridge.AnalyticFibreTrace
import QHD.StacksBridge.FibreTraceMatrix

/-! # A common regular denominator for all functions of polynomial growth

For a fixed family of local sheets, use the traces of pairwise products
of regular functions. Multiplying the trace matrix by the square of the
branch polynomial makes its entries regular. Its determinant is nonzero
at the fibre on which the evaluation matrix was chosen to be the identity.
-/

noncomputable section

open scoped Matrix

namespace QHD.StacksBridge.Analytification

set_option maxHeartbeats 1600000

variable {ι σ A : Type} [Fintype σ] [CommRing A] {m : ℕ}
    (π : ι → σ → ℂ) (v : ι → A →+* ℂ)

/-- Clear traces of products with a fixed set of regular functions. -/
theorem regular_weighted_traces (g : MvPolynomial σ ℂ →+* A)
    (he : ∀ x P, MvPolynomial.eval (π x) P = v x (g P))
    {D : MvPolynomial σ ℂ} {S : Subring (ι → ℂ)}
    (hs : HasLocalSheets π D m S)
    (hv : ∀ a, (fun x => v x a) ∈ S)
    (hg : ∀ a, HasPowerGrowth (fun x => projectionHeight (π x)) (fun x => v x a))
    (u : Fin m → A) {z : ι → ℂ} (hz : z ∈ S)
    (hb : HasPowerGrowth (fun x => projectionHeight (π x)) z) :
    ∃ r : Fin m → A, ∀ (x : ι) (e : Fin m → ι), ListsFibre π (π x) e →
      v x ∘ r = ((v x (g D) ^ 2) • (fibreMatrix v e u)ᵀ) *ᵥ (z ∘ e) := by
  classical
  have ht (i : Fin m) : ∃ P : MvPolynomial σ ℂ, ∀ y, MvPolynomial.eval y P =
      MvPolynomial.eval y D ^ 2 * fibreTrace π m (fun w => v w (u i) * z w) y :=
    fibreTrace_polynomial π hs (S.mul_mem (hv (u i)) hz) (power_growth_mul (hg _) hb)
  choose P hP using ht
  refine ⟨fun i => g (P i), ?_⟩
  intro x e h
  funext i
  change v x (g (P i)) = _
  rw [← he x (P i), hP, he x D, fibreTrace_eq π h, Matrix.smul_mulVec] <;> rfl

theorem regular_trace_matrix (g : MvPolynomial σ ℂ →+* A)
    (he : ∀ x P, MvPolynomial.eval (π x) P = v x (g P))
    {D : MvPolynomial σ ℂ} {S : Subring (ι → ℂ)}
    (hs : HasLocalSheets π D m S)
    (hv : ∀ a, (fun x => v x a) ∈ S)
    (hg : ∀ a, HasPowerGrowth (fun x => projectionHeight (π x)) (fun x => v x a))
    (u : Fin m → A) :
    ∃ M : Matrix (Fin m) (Fin m) A, ∀ (x : ι) (e : Fin m → ι), ListsFibre π (π x) e →
      (v x).mapMatrix M = ((v x (g D) ^ 2) • (fibreMatrix v e u)ᵀ) * fibreMatrix v e u := by
  classical
  choose r hr using fun j => regular_weighted_traces π v g he hs hv hg u (hv (u j)) (hg (u j))
  refine ⟨Matrix.of fun i j => r j i, ?_⟩
  intro x e h
  apply Matrix.ext
  intro i j
  exact congrFun (hr j x e h) i

theorem common_trace_denominator (g : MvPolynomial σ ℂ →+* A)
    (he : ∀ x P, MvPolynomial.eval (π x) P = v x (g P))
    {D : MvPolynomial σ ℂ} {S : Subring (ι → ℂ)}
    (hs : HasLocalSheets π D m S) (hx : ∃ x, v x (g D) ≠ 0)
    (hc : ∀ c : ℂ, ∃ a : A, ∀ x, v x a = c)
    (hsep : ∀ x y, x ≠ y → ∃ a, v x a ≠ v y a)
    (hv : ∀ a, (fun x => v x a) ∈ S)
    (hg : ∀ a, HasPowerGrowth (fun x => projectionHeight (π x)) (fun x => v x a)) :
    ∃ d : A, d ≠ 0 ∧ ∀ z : ι → ℂ, z ∈ S →
      HasPowerGrowth (fun x => projectionHeight (π x)) z →
        ∃ a : A, ∀ x, v x a = v x d * z x := by
  classical
  obtain ⟨w, hw⟩ := hx
  obtain ⟨e, he₀⟩ := list_of_local_sheets π hs (π w) (by rwa [he])
  obtain ⟨u, hu⟩ := identity_fibreMatrix v hc hsep e he₀.1
  obtain ⟨M, hM⟩ := regular_trace_matrix π v g he hs hv hg u
  have hd : v w M.det ≠ 0 := by
    rw [RingHom.map_det, hM w e he₀, hu, Matrix.transpose_one, Matrix.mul_one,
      Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (pow_ne_zero _ hw)
  refine ⟨g D * M.det, ?_, ?_⟩
  · intro h
    exact mul_ne_zero hw hd ((map_mul (v w) _ _).symm.trans
      ((congrArg (v w) h).trans (map_zero _)))
  intro z hz hb
  obtain ⟨r, hr⟩ := regular_weighted_traces π v g he hs hv hg u hz hb
  refine ⟨g D * ∑ i, u i * (M.adjugate *ᵥ r) i, ?_⟩
  intro x
  rw [map_mul, map_mul, mul_assoc (v x (g D)) (v x M.det) (z x)]
  by_cases hn : v x (g D) = 0
  · rw [hn, zero_mul, zero_mul]
  obtain ⟨b, hb'⟩ := list_of_local_sheets π hs (π x) (by rwa [he])
  obtain ⟨k, hk⟩ := hb'.2.2 x rfl
  subst x
  exact congrArg (fun t => v (b k) (g D) * t)
    (evaluate_reconstruction v u r M b k _ (z ∘ b) (hM _ b hb') (hr _ b hb'))

end QHD.StacksBridge.Analytification
