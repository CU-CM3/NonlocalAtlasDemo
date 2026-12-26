module

public import NonLocalLib.Application.H7ContinueGrid
public import NonLocalLib.Application.H7ContinueGalerkin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The normalized L1 equations on arbitrary grids

The row identity operates on a scalar test function and a scalar
load. We use it both for the auxiliary Hilbert-space grid and for
the Galerkin solution at arbitrary final time.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E →ₗ[ℝ] E} {u du : ℝ → E} {v : ℕ → E} {α τ T : ℝ} {N n : ℕ}

def factor (α τ : ℝ) := Gamma (1-α) * τ^α

theorem factor_pos (ha' : α < 1) (hτ : 0 < τ) : 0 < factor α τ :=
  mul_pos (Gamma_pos_of_pos (sub_pos.mpr ha')) (rpow_pos_of_pos hτ _)

theorem recurrence (ha' : α < 1) (τ : ℝ) (w : ℕ → ℝ) (z : ℝ) (j : ℕ) :
    L1 α w j + factor α τ * z = 0 ↔
    b α 0 * w (j+1) + τ^α * z =
      b α j * w 0 + ∑ i ∈ range j, (b α (j-(i+1))-b α (j-i)) * w (i+1) := by
  have hg := (Gamma_pos_of_pos (sub_pos.mpr ha')).ne'
  have hh := row_history α 0 w j
  rw [row,zero_mul,add_zero,add_zero] at hh
  rw [hh]
  conv_rhs =>
    rw [← mul_right_inj' hg,mul_add,← mul_assoc _ (b α 0),mass_b ha',
      mul_add,← mul_assoc _ (b α j),mass_b ha',mul_sum]
  have hs : (∑ i ∈ range j, Gamma (1-α) * ((b α (j-(i+1))-b α (j-i)) * w (i+1))) =
      ∑ i ∈ range j, (W α (j-(i+1))-W α (j-i)) * w (i+1) :=
    sum_congr rfl (fun i _ => by rw [← mul_assoc,mul_sub,mass_b ha',mass_b ha'])
  rw [hs,factor]
  constructor <;> intro h <;> linarith only [h]

theorem Evolution.test (h : Evolution α τ T N A u du v) (j : ℕ) (hj : j < N) (e : E) :
    L1 α (fun k => ⟪e,v k⟫) j + factor α τ * ⟪e,A (v (j+1))⟫ = 0 := by
  rw [recurrence h.subunit]
  simpa only [inner_add_right,real_inner_smul_right,inner_sum] using
    congrArg (fun w => ⟪e,w⟫) (h.l1 j hj)

theorem Galerkin.grid [FiniteDimensional ℝ E]
    {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {ι : E →ₗᵢ[ℝ] H} {grad : H → G}
    (g : Galerkin ι grad A) (ha : 0 < α) (ha' : α < 1) (hτ : 0 < τ) (x : E) :
    ∃ V : ℕ → E, V 0 = x ∧ ∀ j, b α 0 • V (j+1) + τ^α • A (V (j+1)) =
      b α j • V 0 + ∑ i ∈ range j, (b α (j-(i+1))-b α (j-i)) • V (i+1) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have hh (z : E) : W α 0 * ‖z‖ ^ 2 ≤ ⟪W α 0 • z + factor α τ • A z,z⟫ := by
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left (A z),real_inner_self_eq_norm_sq]
    exact le_add_of_nonneg_right (mul_nonneg (factor_pos ha' hτ).le (g.nonnegative _))
  obtain ⟨V,Z,h₀,hZ,he⟩ := grid_exists (L := A.toContinuousLinearMap)
    (F := ContinuousLinearMap.id ℝ E) (β := factor α τ) (α := α) (pos_W ha ha' 0) hh x
  refine ⟨V,h₀,fun j => ext_inner_left ℝ fun e => ?_⟩
  have hrow : L1 α (fun k => ⟪e,V k⟫) j + factor α τ * ⟪e,A (Z j)⟫ = 0 := he j e
  simp only [inner_add_right,real_inner_smul_right,inner_sum]
  rw [show V (j+1) = Z j from hZ j]
  have eh := (recurrence ha' τ (fun k => ⟪e,V k⟫) ⟪e,A (Z j)⟫ j).mp hrow
  rwa [show V (j+1) = Z j from hZ j] at eh

#print axioms Galerkin.grid

end NonLocalLib.Application.H7Continue
