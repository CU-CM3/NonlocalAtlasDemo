module

public import NonLocalLib.Kernel.SpectralOrdered
public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Symmetric operators on finite coordinates of a sampled form -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.VariationalSpectrum
open Filter Topology Set Module NormedSpace

open scoped RealInnerProductSpace ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y Z : Type*} {k : ℕ} {a b : ℝ}
variable {F : ℕ → Form H Y} {G : Form H Z} {r : ℕ → ℝ}
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {U : Form H Y} {P : Y → W} {T : W →ₗ[ℝ] W}

omit [InnerProductSpace ℝ H] in
theorem eq_of_sub_inner {u v : W} (h : ⟪u-v,u-v⟫ = 0) : u = v :=
  sub_eq_zero.mp (inner_self_eq_zero.mp h)

omit [InnerProductSpace ℝ H] in
theorem deviation {u v : W} (h₁ : ⟪u,u⟫ = ⟪u,v⟫) (h₂ : ⟪v,u⟫ = ⟪v,v⟫) : u = v :=
  eq_of_sub_inner (by rw [inner_sub_left,inner_sub_right,inner_sub_right,h₁,h₂]; ring)

def embed (f : W → H) (h : ∀ x y, ⟪f x,f y⟫ = ⟪x,y⟫) : W →ₗᵢ[ℝ] H where
  toFun := f
  map_add' := by
    intro u v
    apply eq_of_sub_inner
    simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,h]
    ring
  map_smul' := by
    intro c u
    apply eq_of_sub_inner
    simp only [RingHom.id_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,h]
    ring
  norm_map' := by
    intro u
    change ‖f u‖ = ‖u‖
    have he := h u u
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
    nlinarith [norm_nonneg (f u),norm_nonneg u]

theorem exists_embedding (hP : Function.Surjective P)
    (hi : ∀ y z, ⟪U.lift y,U.lift z⟫ = ⟪P y,P z⟫) :
    ∃ A : W →ₗᵢ[ℝ] H, ∀ y, U.lift y = A (P y) := by
  choose f hf using hP
  have h (x y : W) : ⟪U.lift (f x),U.lift (f y)⟫ = ⟪x,y⟫ := by rw [hi,hf,hf]
  refine ⟨embed (fun x => U.lift (f x)) h,fun y => ?_⟩
  change U.lift y = U.lift (f (P y))
  apply deviation <;> rw [hi,hi,hf]

#print axioms embed
#print axioms exists_embedding
end NonLocalLib.Kernel.VariationalSpectrum
