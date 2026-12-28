module

public import NonLocalLib.Kernel.Trajectory
import Mathlib.Tactic.Linarith

/-!
# Pass an asymptotic initial energy comparison to a uniform trajectory estimate
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Trajectory
open Filter Set Topology
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ρ T C t : ℝ} {b u : ℝ → H} {p : ℕ → H → ℝ}
    {x w a g : ℕ → ℝ → H} {S : Set H}

variable {L : ℝ} {x₀ w₀ : H}

theorem initialWorkBound (hρ : 0 < ρ) (hb : ContinuousOn b (Icc 0 T))
    (hm : ∀ n, Motion ρ T b (p n) (x n) (w n) (a n) (g n))
    (h₀ : ∀ n, x n 0 = x₀) (hv : ∀ n, w n 0 = w₀)
    (hi : ∀ c > L, ∀ᶠ n in atTop, p n x₀ < c) :
    ∃ M : ℝ, 0 < M ∧ ∀ n, ∀ t ∈ Icc 0 T, total ρ (p n) (x n) (w n) t ≤ M := by
  obtain ⟨j,hj⟩ := eventually_atTop.1 (hi (L+1) (by linarith))
  obtain ⟨d,hd⟩ := ((finite_Iic j).image (fun n => p n x₀)).bddAbove
  apply uniform_energy (C := max d (L+1) + ρ/2*‖w₀‖^2) hρ hb hm
  intro n
  rw [total, h₀, hv]
  refine add_le_add ?_ le_rfl
  rcases le_total n j with h|h
  · exact le_max_of_le_left (hd (mem_image_of_mem _ (show n ∈ Iic j from h)))
  · exact le_max_of_le_right (hj n h).le

#print axioms initialWorkBound
end NonLocalLib.Kernel.Trajectory
