import QHD.Log.PairedResidues

/-! # Scaling an untwisted normal field by a twisted function -/

noncomputable section

namespace QHD.Log.Chart

variable {K H : Type*} [Field K] [Field H] [Algebra K H] {P : Plane K H}
    {C : Chart P} {k : ℤ} {n : H × H} {b : H}

theorem scaled_regular (hd : C.top 0 1 = 1) (hn : C.regular 0 n)
    (hb : C.top k b ∈ C.R) : C.regular k (b • n) := by
  have hz : C.top k 0 ∈ C.R := by
    rw [top,mul_zero,mul_zero]
    exact C.R.zero_mem
  simpa only [zero_smul,add_zero] using combine hd hn hn hb hz

theorem scaled_residue (hd : C.top 0 1 = 1) (hb : C.top k b ∈ C.R)
    (hl : C.vanishes (C.left 0 n)) (hr : C.vanishes (C.right 0 n - 1)) :
    C.vanishes (C.left k (b • n)) ∧ C.vanishes (C.right k (b • n) - C.top k b) := by
  have he (Z : Derivation K H H) :
      C.scalar k (coeff P Z (b • n)) = C.scalar 0 (coeff P Z n) * C.top k b := by
    rw [← scalar_product hd]
    change C.toFrame.scale k * (Z P.ξ * (b*n.1) + Z P.η * (b*n.2)) = _
    unfold scalar coeff
    ring
  change C.vanishes (C.scalar k (coeff P C.X (b • n))) ∧
    C.vanishes (C.scalar k (coeff P C.Y (b • n)) - C.top k b)
  rw [he,he]
  refine ⟨hl.mul hb,?_⟩
  have h := hr.mul hb
  rw [sub_mul,one_mul] at h
  exact h

end QHD.Log.Chart

#print axioms QHD.Log.Chart.scaled_regular
#print axioms QHD.Log.Chart.scaled_residue
