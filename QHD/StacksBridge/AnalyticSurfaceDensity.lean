import QHD.StacksBridge.AnalyticSurfacePoints

/-! # Zariski density of analytic open subsets of a smooth integral surface

A regular chart coordinate has finite fibres on a proper closed subset
outside finitely many values. An open bidisc contains infinitely many
points on each of infinitely many parallel slices. This argument uses
only the algebraic irreducibility of the surface.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open scoped Topology

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 420000

variable {Y : Scheme.{0}} (r : Y ⟶ complexSpec)

include r in
private theorem chart_dimension [Nonempty Y] [SmoothOfRelativeDimension 2 r] :
    topologicalKrullDim Y = ((2 : ℕ) : WithBot ℕ∞) := by
  letI : Subsingleton complexSpec := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  have loc (y : Y) : localKrullDim Y y = ((2 : ℕ) : WithBot ℕ∞) := by
    rw [← topologicalKrullDimAt_eq_localKrullDim]
    have e : r ⁻¹' {r y} = Set.univ := by
      ext z
      exact ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
    let a : r.fiber (r y) ≃ₜ Y :=
      (r.fiberHomeo (r y)).trans ((Homeomorph.setCongr e).trans (Homeomorph.Set.univ _))
    have ha : a (r.asFiber y) = y := by
      simp [a,Scheme.Hom.asFiber] <;> rfl
    have d := topologicalKrullDimAt_eq_of_homeomorph a (r.asFiber y)
    rw [ha] at d
    exact d.symm.trans (fiberDimensionAt_eq_of_smoothOfRelativeDimension r 2 y)
  rw [topologicalKrullDim_eq_iSup_localKrullDim, iSup_congr loc, iSup_const]

variable [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian Y] [SmoothOfRelativeDimension 2 r]

/-- At each of the finitely many test points for the second cut there
is at most one forbidden scalar, even at a non-closed point. -/
theorem finite_coordinate_slices (U W : Y.Opens) [Nonempty U] [Nonempty W]
    (hW : IsAffineOpen W) (a : Γ(Y,W)) :
    ∃ B : Set ℂ, B.Finite ∧ ∀ c ∉ B,
      {x : Point r (𝟙 complexSpec) | center x ∉ U ∧
        ∃ h : center x ∈ W, value x.hom h a = c}.Finite := by
  letI : Nonempty W.toScheme := ‹Nonempty W›
  letI : AlgebraicGeometry.IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  letI : IsLocallyNoetherian W.toScheme := isLocallyNoetherian_of_isOpenImmersion W.ι
  letI : CompactSpace W.toScheme := isCompact_iff_compactSpace.mp hW.isCompact
  letI : IsNoetherian W.toScheme := {}
  letI : SmoothOfRelativeDimension 2 (W.ι ≫ r) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 2) (W.ι ≫ r))
  have eta (T : Y.Opens) [Nonempty T] : genericPoint Y ∈ T :=
    ((genericPoint_spec Y).mem_open_set_iff T.isOpen).mpr (by simpa using ‹Nonempty T›)
  let w : W.toScheme := ⟨genericPoint Y, eta W⟩
  obtain ⟨E,hE,cut⟩ := finite_second_cut (chart_dimension (W.ι ≫ r))
    (W.ι ⁻¹ᵁ U) w (eta U)
  let C : ℂ →+* Γ(Y,W) :=
    (r.appLE ⊤ W le_top).hom.comp (Scheme.ΓSpecIso (.of ℂ)).inv.hom
  let V (c : ℂ) : W.toScheme.Opens := W.ι ⁻¹ᵁ Y.basicOpen (a - C c)
  let bad (t : W.toScheme) : Set ℂ := {c | t ∉ V c}
  have small (t : W.toScheme) : (bad t).Subsingleton := by
    let P := hW.primeIdealOf t
    letI : P.asIdeal.IsPrime := P.isPrime
    let q := Ideal.Quotient.mk P.asIdeal
    have eq (c : ℂ) (hc : c ∈ bad t) : (q.comp C) c = q a := by
      have hm : a - C c ∈ P.asIdeal := by
        by_contra hn
        exact hc ((hW.mem_basicOpen_iff_notMem_primeIdealOf t _).mpr hn)
      have hz : q (a - C c) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
      rw [map_sub,sub_eq_zero] at hz
      exact hz.symm
    intro b hb c hc
    exact (q.comp C).injective ((eq b hb).trans (eq c hc).symm)
  refine ⟨⋃ t ∈ E, bad t, hE.biUnion (fun t _ => (small t).finite), ?_⟩
  intro c hc
  have hcut := cut (V c) (by
    intro t ht
    by_contra hn
    exact hc (Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht, hn⟩⟩))
  refine ((hcut.image W.ι).preimage (complex_center_injective r).injOn).subset ?_
  rintro x ⟨hx,hw,he⟩
  refine ⟨⟨center x,hw⟩, ⟨hx,?_⟩, rfl⟩
  change center x ∉ Y.basicOpen (a - C c)
  intro h
  apply (value_basic x.hom hw (a - C c)).mp h
  have hv : value x.hom hw (C c) = c :=
    (value_base x hw ((Scheme.ΓSpecIso (.of ℂ)).inv c)).trans (constants_identity c)
  rw [map_sub,he,hv,sub_self]

/-- Every nonempty analytic open meets each nonempty algebraic open. -/
theorem surface_chart_meets_open
    (charts : ∀ x : Point r (𝟙 complexSpec),
      ∃ e : OpenPartialHomeomorph (Point r (𝟙 complexSpec)) CPlane,
        x ∈ e.source ∧ IsSurfaceChart e)
    (U : Y.Opens) [Nonempty U] (S : Set (Point r (𝟙 complexSpec)))
    (ho : IsOpen S) (hs : S.Nonempty) :
    ∃ y ∈ S, center y ∈ U := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨e,he,hchart⟩ := charts x
  obtain ⟨u,v,huv⟩ := (hchart x he).1
  obtain ⟨W,hW,hxW,sub⟩ := exists_isAffineOpen_mem_and_subset u.1.property
  have i : W ≤ u.1.val := sub
  letI : Nonempty W := ⟨⟨center x,hxW⟩⟩
  let a : Γ(Y,W) := Y.presheaf.map (homOfLE i).op u.2
  obtain ⟨B,hB,hfinite⟩ := finite_coordinate_slices r U W hW a
  let good : Set CPlane := {z | e (e.symm z) = z ∧ e.symm z ∈ S ∧
    ∃ h : center (e.symm z) ∈ W, value (e.symm z).hom h a = z.1}
  have hgood : good ∈ 𝓝 (e x) := by
    have hloc : ∀ᶠ y in 𝓝 x, y ∈ S ∧ ∃ h : center y ∈ W, value y.hom h a = (e y).1 := by
      filter_upwards [ho.mem_nhds hx, (domain r (𝟙 complexSpec) W).isOpen.mem_nhds
        (show x ∈ domain r (𝟙 complexSpec) W from hxW), huv] with y hy hw hxy
      have hyW : center y ∈ W := hw
      refine ⟨hy,hyW,?_⟩
      exact (value_res y.hom hyW i u.2).trans
        ((readParameter_eq u y (i hyW)).symm.trans (congrArg Prod.fst hxy).symm)
    filter_upwards [e.open_target.mem_nhds (e.map_source he),
      (inverse_tendsto he).eventually hloc] with z hz h
    refine ⟨e.right_inv hz, h.1, ?_⟩
    obtain ⟨hw,hv⟩ := h.2
    exact ⟨hw,hv.trans (congrArg Prod.fst (e.right_inv hz))⟩
  obtain ⟨T,hT,ht,hxT⟩ := mem_nhds_iff.mp hgood
  let row : ℂ → CPlane := fun c => (c,(e x).2)
  have hr : Continuous row := continuous_id.prodMk continuous_const
  have hr' : row ⁻¹' T ∈ 𝓝 (e x).1 := (ht.preimage hr).mem_nhds hxT
  obtain ⟨c,hc,hcB⟩ := Set.not_subset.mp
    (show ¬ row ⁻¹' T ⊆ B from fun h => infinite_of_mem_nhds _ hr' (hB.subset h))
  let col : ℂ → CPlane := fun d => (c,d)
  have hv : Continuous col := continuous_const.prodMk continuous_id
  have hv' : col ⁻¹' T ∈ 𝓝 (e x).2 := (ht.preimage hv).mem_nhds hc
  by_contra hn
  refine infinite_of_mem_nhds _ hv' ?_
  apply ((hfinite c hcB).image (fun y => (e y).2)).subset
  intro d hd
  obtain ⟨heq,hy,hw,hval⟩ := hT (show col d ∈ T from hd)
  exact ⟨e.symm (col d), ⟨fun h => hn ⟨_,hy,h⟩,hw,hval⟩, congrArg Prod.snd heq⟩

end QHD.StacksBridge.Analytification
