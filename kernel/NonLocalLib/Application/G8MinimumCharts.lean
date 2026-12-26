module

public import NonLocalLib.Application.G8MinimumSolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The inward motion supplied by a local graph description of the boundary
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}

/-- Local graph coordinates at a boundary point. For a Lipschitz
boundary one may take h to be the vertical height minus the graph
function, and d to be the inward vertical unit vector. A bound on the
Lipschitz constant is not needed in the argument. -/
def Charts (Ω : Set E) :=
  ∀ x ∈ frontier Ω, ∃ (d : E) (h : E → ℝ) (r : ℝ), 0 < r ∧ h x = 0 ∧
    (∀ y ∈ ball x r, y ∈ Ω ↔ 0 < h y) ∧ (∀ y t, h (y + t • d) = h y + t)

omit [MeasurableSpace E] in
theorem Charts.inward (ho : IsOpen Ω) (h : Charts Ω) : Inward Ω := by
  intro x hx
  by_cases hi : x ∈ Ω
  · refine ⟨x,hi,1,one_pos,fun z hz t _ => ?_⟩
    simpa only [sub_self,smul_zero,add_zero] using hz.1
  have hf : x ∈ frontier Ω := ⟨hx,by rwa [ho.interior_eq]⟩
  obtain ⟨d,f,r,hr,hx',hm,hd⟩ := h x hf
  have ht : Tendsto (fun s : ℝ => s • d) (𝓝[>] 0) (𝓝 0) := by
    have hh : Continuous (fun s : ℝ => s • d) := by fun_prop
    have ht := hh.continuousWithinAt (x := (0:ℝ)) (s := Ioi 0) |>.tendsto
    rw [zero_smul] at ht
    exact ht
  obtain ⟨s,hs,hs'⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioi 0 from self_mem_nhdsWithin).and
    (ht.norm.eventually (gt_mem_nhds (show ‖(0:E)‖ < r/2 by rw [norm_zero]; positivity)))).exists
  have he : x + s • d ∈ ball x r := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact lt_trans hs' (half_lt_self hr)
  refine ⟨x + s • d,(hm _ he).mpr ?_,r/2,half_pos hr,?_⟩
  · rw [hd,hx',zero_add]
    exact hs
  intro z hz t hT
  rw [add_sub_cancel_left]
  have hz' := (hm z (ball_subset_ball (half_le_self hr.le) hz.2)).mp hz.1
  rw [smul_smul]
  apply (hm _ ?_).mpr
  · rw [hd]
    exact add_pos_of_pos_of_nonneg hz' (mul_nonneg hT.1 (mem_Ioi.mp hs).le)
  rw [mem_ball,dist_eq_norm,← smul_smul,
    show z + t • s • d - x = (z-x) + t • s • d by abel]
  apply (norm_add_le _ _).trans_lt
  rw [norm_smul,Real.norm_of_nonneg hT.1,← dist_eq_norm]
  have hq : ‖s • d‖ < r / 2 := hs'
  linarith [mem_ball.mp hz.2,mul_le_of_le_one_left (norm_nonneg (s • d)) hT.2]

end NonLocalLib.Application.G8.Balls.Variational
