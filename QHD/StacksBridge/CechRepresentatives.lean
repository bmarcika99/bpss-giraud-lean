import QHD.StacksBridge.SectionShift

/-!
# Representatives of the two-open boundary

For 0 → F → I → J → 0, represent a section z of F on U ∩ V by
sections of I on U and V with difference equal to the image of z.
Their images in J glue to a global section c. Its connecting class
is independent of both local choices.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace QHD.StacksBridge.OpenCech

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} (B : Cover X) (S : ShortComplex X.Modules)

abbrev Cover.over (B : Cover X) := B.U ⊓ B.V
abbrev Cover.l (B : Cover X) : B.over ≤ B.U := inf_le_left
abbrev Cover.r (B : Cover X) : B.over ≤ B.V := inf_le_right
abbrev Cover.u (B : Cover X) : B.U ≤ ⊤ := le_top
abbrev Cover.v (B : Cover X) : B.V ≤ ⊤ := le_top

def Represents (z : Γ(S.X₁, B.over)) (c : Γ(S.X₃, ⊤)) : Prop :=
  ∃ (a : Γ(S.X₂, B.U)) (b : Γ(S.X₂, B.V)),
    res S.X₂ B.l a - res S.X₂ B.r b = S.f.app B.over z ∧
    S.g.app B.U a = res S.X₃ B.u c ∧ S.g.app B.V b = res S.X₃ B.v c

def Difference (F : X.Modules) (z : Γ(F, B.over)) : Prop :=
  ∃ (x : Γ(F, B.U)) (y : Γ(F, B.V)), res F B.l x - res F B.r y = z

theorem represents_exists [Injective S.X₂] (z : Γ(S.X₁, B.over)) :
    ∃ c, Represents B S z c := by
  obtain ⟨a,ha⟩ := extend_injective S.X₂ B.l (S.f.app B.over z)
  have he : res S.X₃ B.l (S.g.app B.U a) = res S.X₃ B.r 0 := by
    rw [← app_res,ha,← comp_apply,S.zero,map_zero] <;> rfl
  obtain ⟨c,hc,hc'⟩ := glue S.X₃ B.covers _ _ he
  exact ⟨c,a,0,by rw [map_zero,sub_zero,ha],hc.symm,by rw [map_zero]; exact hc'.symm⟩

variable {B S} {T : ShortComplex X.Modules}
    {z z' : Γ(S.X₁, B.over)} {c c' : Γ(S.X₃, ⊤)}

namespace Represents

theorem add (h : Represents B S z c) (h' : Represents B S z' c') :
    Represents B S (z+z') (c+c') := by
  obtain ⟨a,b,e,f,g⟩ := h
  obtain ⟨a',b',e',f',g'⟩ := h'
  refine ⟨a+a',b+b',?_,?_,?_⟩
  · rw [map_add,map_add,map_add,← e,← e']
    abel
  · rw [map_add,map_add,f,f']
  · rw [map_add,map_add,g,g']

theorem sub (h : Represents B S z c) (h' : Represents B S z' c') :
    Represents B S (z-z') (c-c') := by
  obtain ⟨a,b,e,f,g⟩ := h
  obtain ⟨a',b',e',f',g'⟩ := h'
  refine ⟨a-a',b-b',?_,?_,?_⟩
  · rw [map_sub,map_sub,map_sub,← e,← e']
    abel
  · rw [map_sub,map_sub,f,f']
  · rw [map_sub,map_sub,g,g']

theorem map (h : Represents B S z c) (e : S ⟶ T) :
    Represents B T (e.τ₁.app B.over z) (e.τ₃.app ⊤ c) := by
  obtain ⟨a,b,d,f,g⟩ := h
  refine ⟨e.τ₂.app B.U a,e.τ₂.app B.V b,?_,?_,?_⟩
  · rw [← app_res,← app_res,← map_sub,d,← comp_apply,← e.comm₁₂,comp_apply]
  · rw [← comp_apply,e.comm₂₃,comp_apply,f,app_res]
  · rw [← comp_apply,e.comm₂₃,comp_apply,g,app_res]

theorem zero_class (h : Represents B S 0 c) (s : S.ShortExact) : shift s c = 0 := by
  obtain ⟨a,b,e,f,g⟩ := h
  rw [map_zero,sub_eq_zero] at e
  obtain ⟨y,hy,hy'⟩ := glue S.X₂ B.covers a b e
  refine (shift_kernel s c).mpr ⟨y,unique S.X₃ B.covers _ _ ?_ ?_⟩
  · rw [← app_res,hy,f]
  · rw [← app_res,hy',g]

theorem independent (h : Represents B S z c) (h' : Represents B S z c') (s : S.ShortExact) :
    shift s c = shift s c' := by
  have hd := h.sub h'
  rw [sub_self] at hd
  rw [← sub_eq_zero,← map_sub]
  exact hd.zero_class s

theorem kernel (h : Represents B S z c) (s : S.ShortExact) :
    shift s c = 0 ↔ Difference B S.X₁ z := by
  haveI : Mono S.f := s.mono_f
  constructor
  · intro hz
    obtain ⟨a,b,d,f,g⟩ := h
    obtain ⟨t,ht⟩ := (shift_kernel s c).mp hz
    have hu : S.g.app B.U (a - res S.X₂ B.u t) = 0 := by
      rw [map_sub,app_res,ht,f,sub_self]
    have hv : S.g.app B.V (b - res S.X₂ B.v t) = 0 := by
      rw [map_sub,app_res,ht,g,sub_self]
    obtain ⟨x,hx⟩ := (exact_app s B.U _).mp hu
    obtain ⟨y,hy⟩ := (exact_app s B.V _).mp hv
    refine ⟨x,y,inj_app S.f B.over ?_⟩
    rw [map_sub,app_res,app_res,hx,hy,map_sub,map_sub,res_res,res_res,← d]
    abel
  · rintro ⟨x,y,rfl⟩
    have hz : Represents B S (res S.X₁ B.l x - res S.X₁ B.r y) 0 := by
      refine ⟨S.f.app B.U x,S.f.app B.V y,?_,?_,?_⟩
      · rw [map_sub,app_res,app_res]
      · rw [← comp_apply,S.zero,map_zero] <;> rfl
      · rw [← comp_apply,S.zero,map_zero] <;> rfl
    exact (h.independent hz s).trans (map_zero _)

end Represents

/-- A lift on each of the two affines represents the given global
section of the cokernel. This is the only use of affine acyclicity. -/
theorem represent_section (B : Cover X) (s : S.ShortExact)
    [S.X₁.IsQuasicoherent] (c : Γ(S.X₃, ⊤)) :
    ∃ z, Represents B S z c := by
  obtain ⟨a,ha⟩ := lift_affine s B.affineU (res S.X₃ B.u c)
  obtain ⟨b,hb⟩ := lift_affine s B.affineV (res S.X₃ B.v c)
  have hz : S.g.app B.over (res S.X₂ B.l a - res S.X₂ B.r b) = 0 := by
    rw [map_sub,app_res,app_res,ha,hb,res_res,res_res,sub_self]
  obtain ⟨z,hz'⟩ := (exact_app s B.over _).mp hz
  exact ⟨z,a,b,hz'.symm,ha,hb⟩

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.Represents.kernel
#print axioms QHD.StacksBridge.OpenCech.Represents.independent
#print axioms QHD.StacksBridge.OpenCech.represent_section
