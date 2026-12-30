import QHD.Algebra.Principal
import QHD.Algebra.Interpolation

/-! The polynomial matching part of BPSS's zero-residue argument.
The interior set `s` consists of components with beta_i = 0. For every
interior component, a_i lists all its intersection points, including
those with exterior components. Exterior tangential parts are zero.
No polynomial or node-injectivity conditions are imposed away from s.
The local geometric derivation of the matching equations remains to
be proved separately. -/

namespace QHD.Numerical.Intersection

open QHD.Algebra
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : Type*} [Field K]

noncomputable def neighbors (M : Intersection ι) (i : ι) : Finset ι := by
  classical
  exact Finset.univ.filter (M.Adjacent i)

@[simp] theorem mem_neighbors (M : Intersection ι) (i j : ι) :
    j ∈ M.neighbors i ↔ M.Adjacent i j := by
  classical
  simp [neighbors]

/-- The diagonal conjugation weights induced by the two normal
trivializations and the derivatives of the node polynomials. -/
noncomputable def matchingWeight (p γ : ι → ι → K) (i j : ι) : K :=
  if i = j then 1 else -(γ i j * p j i / p i j)

@[simp] theorem matchingWeight_self (p γ : ι → ι → K) (i : ι) :
    matchingWeight p γ i i = 1 := by simp [matchingWeight]

theorem matchingWeight_recip (p γ : ι → ι → K) {i j : ι} (hij : i ≠ j)
    (hp : p i j ≠ 0) (hq : p j i ≠ 0) (hγ : γ i j * γ j i = 1) :
    matchingWeight p γ i j * matchingWeight p γ j i = 1 := by
  simp only [matchingWeight, if_neg hij, if_neg (Ne.symm hij)]
  calc
    -(γ i j * p j i / p i j) * -(γ j i * p i j / p j i) =
        (γ i j * γ j i) * ((p i j * p j i) / (p i j * p j i)) := by
      field_simp [hp,hq] <;> ring
    _ = 1 := by rw [hγ, one_mul, div_self (mul_ne_zero hp hq)]

/-- A row of the twisted intersection matrix follows from interpolation
and the matching conditions at the marked points.  This lemma separates
all polynomial geometry from the finite matrix kernel argument. -/
theorem row_of_matching (M : Intersection ι) (s : Finset ι)
    (simple : ∀ i j, M.Adjacent i j → M.entry i j = 1)
    (a p γ : ι → ι → K) (B : ι → Polynomial K) (τ : ι → K)
    {i : ι} (hi : i ∈ s)
    (hcoeff : (B i).coeff ((M.neighbors i).card - 1) =
        ∑ j ∈ M.neighbors i, (B i).eval (a i j) / p i j)
    (hlead : (B i).coeff ((M.neighbors i).card - 1) = (M.entry i i : K) * τ i)
    (hmatch : ∀ j, M.Adjacent i j →
        (B i).eval (a i j) = if j ∈ s then γ i j * p j i * τ j else 0) :
    (∑ j ∈ s, (M.entry i j : K) * matchingWeight p γ i j * τ j) = 0 := by
  classical
  let t := (M.neighbors i).filter (fun j => j ∈ s)
  have ht : ∀ j, j ∈ t ↔ M.Adjacent i j ∧ j ∈ s := by
    intro j
    simp [t]
  have hsub₁ : t ⊆ M.neighbors i := fun j hj => (M.mem_neighbors i j).mpr ((ht j).mp hj).1
  have hsub₂ : t ⊆ s.erase i := by
    intro j hj
    have hh := (ht j).mp hj
    exact Finset.mem_erase.mpr ⟨Ne.symm hh.1.1, hh.2⟩
  have hsum₁ : (∑ j ∈ t, (B i).eval (a i j) / p i j) =
      ∑ j ∈ M.neighbors i, (B i).eval (a i j) / p i j := by
    apply Finset.sum_subset hsub₁
    intro j hj hnot
    have hadj := (M.mem_neighbors i j).mp hj
    have hs : j ∉ s := fun hs => hnot ((ht j).mpr ⟨hadj,hs⟩)
    rw [hmatch j hadj, if_neg hs, zero_div]
  have hsum₂ : (∑ j ∈ t, -((M.entry i j : K) * matchingWeight p γ i j * τ j)) =
      ∑ j ∈ s.erase i, -((M.entry i j : K) * matchingWeight p γ i j * τ j) := by
    apply Finset.sum_subset hsub₂
    intro j hj hnot
    have hh := Finset.mem_erase.mp hj
    have hn : ¬ M.Adjacent i j := fun ha => hnot ((ht j).mpr ⟨ha,hh.2⟩)
    have he : M.entry i j = 0 := by
      exact le_antisymm (le_of_not_gt (fun hp => hn ⟨Ne.symm hh.1,hp⟩))
        (M.offdiag i j (Ne.symm hh.1))
    simp [he]
  have hsum₃ : (∑ j ∈ t, (B i).eval (a i j) / p i j) =
      ∑ j ∈ t, -((M.entry i j : K) * matchingWeight p γ i j * τ j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hh := (ht j).mp hj
    rw [hmatch j hh.1, if_pos hh.2, simple i j hh.1]
    simp only [Int.cast_one, one_mul, matchingWeight, if_neg hh.1.1, neg_mul, neg_neg]
    -- Division here is multiplication by an inverse, so no additional
    -- nonvanishing hypothesis is needed for this identity.
    simp only [div_eq_mul_inv]
    ring
  have heq : (M.entry i i : K) * τ i =
      -(∑ j ∈ s.erase i, (M.entry i j : K) * matchingWeight p γ i j * τ j) := by
    calc
      (M.entry i i : K) * τ i = (B i).coeff ((M.neighbors i).card - 1) := hlead.symm
      _ = ∑ j ∈ M.neighbors i, (B i).eval (a i j) / p i j := hcoeff
      _ = ∑ j ∈ t, (B i).eval (a i j) / p i j := hsum₁.symm
      _ = ∑ j ∈ t, -((M.entry i j : K) * matchingWeight p γ i j * τ j) := hsum₃
      _ = ∑ j ∈ s.erase i, -((M.entry i j : K) * matchingWeight p γ i j * τ j) := hsum₂
      _ = _ := by rw [Finset.sum_neg_distrib]
  rw [← Finset.add_sum_erase s (fun j => (M.entry i j : K) * matchingWeight p γ i j * τ j) hi]
  rw [matchingWeight_self, mul_one, heq, neg_add_cancel]

/-- The full algebraic implication from the polynomial matching equations
in BPSS to vanishing of every tangential coefficient on the interior.
The hypotheses are exactly the local polynomial description, not a
pre-assumed linear system or nondegeneracy of a twisted matrix. -/
theorem tangential_matching_rows (M : Intersection ι) (s : Finset ι)
    (simple : ∀ i j, M.Adjacent i j → M.entry i j = 1)
    (a γ : ι → ι → K) (B : ι → Polynomial K) (τ : ι → K)
    (distinct : ∀ i ∈ s, Set.InjOn (a i) (↑(M.neighbors i) : Set ι))
    (deg : ∀ i ∈ s, (B i).degree < ((M.neighbors i).card : WithBot ℕ))
    (lead : ∀ i ∈ s, (B i).coeff ((M.neighbors i).card - 1) = (M.entry i i : K) * τ i)
    (recip : ∀ i ∈ s, ∀ j ∈ s, M.Adjacent i j → γ i j * γ j i = 1)
    (matchAt : ∀ i ∈ s, ∀ j, M.Adjacent i j →
        (B i).eval (a i j) = if j ∈ s then
          γ i j * ((nodePolynomial (M.neighbors j) (a j)).derivative.eval (a j i)) * τ j
          else 0) : ∃ lam : ι → ι → K,
      (∀ i ∈ s, lam i i = 1) ∧
      (∀ i ∈ s, ∀ j ∈ s, M.Adjacent i j → lam i j * lam j i = 1) ∧
      (∀ i ∈ s, (∑ j ∈ s, (M.entry i j : K) * lam i j * τ j) = 0) := by
  classical
  let p : ι → ι → K := fun i j => nodeProduct (M.neighbors i) (a i) j
  have hrecip : ∀ i ∈ s, ∀ j ∈ s, M.Adjacent i j →
      matchingWeight p γ i j * matchingWeight p γ j i = 1 := by
    intro i hi j hj hij
    apply matchingWeight_recip p γ hij.1
    · exact nodeProduct_ne_zero _ _ (distinct i hi) ((M.mem_neighbors i j).mpr hij)
    · exact nodeProduct_ne_zero _ _ (distinct j hj) ((M.mem_neighbors j i).mpr (M.adjacent_symm hij))
    · exact recip i hi j hj hij
  have hrow : ∀ i ∈ s, (∑ j ∈ s, (M.entry i j : K) * matchingWeight p γ i j * τ j) = 0 := by
    intro i hi
    apply M.row_of_matching s simple a p γ B τ hi
    · exact coefficient_eq_node_sum _ _ (distinct i hi) (B i) (deg i hi)
    · exact lead i hi
    · intro j hij
      have hm := matchAt i hi j hij
      rw [eval_derivative_nodePolynomial _ _ ((M.mem_neighbors j i).mpr (M.adjacent_symm hij))] at hm
      exact hm
  exact ⟨matchingWeight p γ, fun i _ => matchingWeight_self p γ i, hrecip, hrow⟩

theorem tangential_vanishing [Algebra ℚ K] (M : Intersection ι) (s : Finset ι)
    (simple : ∀ i j, M.Adjacent i j → M.entry i j = 1)
    (forest : LeafPeelable M.Adjacent)
    (a γ : ι → ι → K) (B : ι → Polynomial K) (τ : ι → K)
    (distinct : ∀ i ∈ s, Set.InjOn (a i) (↑(M.neighbors i) : Set ι))
    (deg : ∀ i ∈ s, (B i).degree < ((M.neighbors i).card : WithBot ℕ))
    (lead : ∀ i ∈ s, (B i).coeff ((M.neighbors i).card - 1) = (M.entry i i : K) * τ i)
    (recip : ∀ i ∈ s, ∀ j ∈ s, M.Adjacent i j → γ i j * γ j i = 1)
    (matchAt : ∀ i ∈ s, ∀ j, M.Adjacent i j →
        (B i).eval (a i j) = if j ∈ s then
          γ i j * ((nodePolynomial (M.neighbors j) (a j)).derivative.eval (a j i)) * τ j
          else 0) : ∀ i ∈ s, τ i = 0 := by
  obtain ⟨lam,hdiag,hrecip,hrow⟩ := M.tangential_matching_rows s simple a γ B τ
    distinct deg lead recip matchAt
  exact M.principal_twisted_kernel s lam τ hdiag hrecip forest hrow

end QHD.Numerical.Intersection

#print axioms QHD.Numerical.Intersection.row_of_matching
#print axioms QHD.Numerical.Intersection.tangential_vanishing
