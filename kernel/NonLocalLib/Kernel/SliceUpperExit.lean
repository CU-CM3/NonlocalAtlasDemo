module

public import NonLocalLib.Kernel.SliceUpperInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # A finite integral budget for boundary bonds on lines meeting the body -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric

open scoped ENNReal RealInnerProductSpace

variable {f : ℝ → ℝ} {a b h x A B : ℝ} {D : Set ℝ} {u : ℝ → ℝ}
variable {R : Derivative D u}

variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
variable {d : ℕ} {e : ι → Body d} {r : ι → ℝ} {U : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
variable {K C : ℝ}


omit [MeasurableSpace ι] in
theorem window_connected (hv : Convex ℝ U) (e : ι → Body d) (p : ι × Body d) :
    (windowSet U e p).OrdConnected := by
  suffices Convex ℝ (windowSet U e p) from this.ordConnected
  intro x hx y hy s t hs ht hst
  change point e p (s*x+t*y) ∈ U
  have h₀ : point e p (s*x+t*y) = s • point e p x + t • point e p y := by
    unfold point
    rw [add_smul,mul_smul,mul_smul,smul_add,smul_add,add_add_add_comm,← add_smul,hst,one_smul]
  rw [h₀]
  exact hv hx hy hs ht hst

omit [MeasurableSpace ι] in
theorem window_limits (hU : ∀ x ∈ U, ‖x‖ ≤ K) (h : ∀ i, ‖e i‖ = 1)
    (p : ι × Body d) : windowSet U e p ⊆ Ioo (-(K+‖p.2‖+1)) (K+‖p.2‖+1) := by
  intro t ht
  have hs := (norm_sub_le (p.2+t • e p.1) p.2).trans (add_le_add (hU _ ht) le_rfl)
  rw [add_sub_cancel_left,norm_smul,h,mul_one,Real.norm_eq_abs] at hs
  exact abs_lt.mp (by linarith)

def exitCost (b K : ℝ) (e : ι → Body d) :=
  sectionSum (ball (0:Body d) (K+2)) e (fun _ => ENNReal.ofReal b)

omit [MeasurableSpace ι] in
theorem exit_lower (hU : ∀ x ∈ U, ‖x‖ ≤ K) (h : ∀ i, ‖e i‖ = 1)
    {p : ι × Body d} (hp : (windowSet U e p).Nonempty) (b : ℝ) :
    ENNReal.ofReal b ≤ exitCost b K e p := by
  obtain ⟨t,ht⟩ := hp
  have hi : Ioc t (t+1) ⊆ windowSet (ball (0:Body d) (K+2)) e p := by
    intro z hz
    have hx := hU _ ht
    change point e p z ∈ ball (0:Body d) (K+2)
    rw [mem_ball,dist_zero_right]
    have he : point e p z = point e p t + (z-t) • e p.1 := by
      rw [point,point,add_assoc,← add_smul,add_sub_cancel]
    rw [he]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul,h,mul_one,Real.norm_eq_abs,abs_of_nonneg (by linarith [hz.1])]
    linarith [hz.2]
  have hc := lintegral_mono_set (μ := volume) (f := fun _ => ENNReal.ofReal b) hi
  simpa [exitCost,sectionSum,Real.volume_Ioc] using hc

theorem exit_meas (he : Measurable e) (b K : ℝ) :
    Measurable (exitCost b K e) :=
  section_meas he isOpen_ball measurable_const

theorem exit_finite [IsFiniteMeasure μ] (he : Measurable e)
    (h : ∀ i, ‖e i‖ = 1) (b K : ℝ) :
    (∫⁻ p, exitCost b K e p ∂lineMeasure μ e) < ∞ := by
  rw [exitCost,section_change he h isOpen_ball measurable_const]
  simp only [lintegral_const,Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
    (measure_lt_top _ _)

#print axioms window_connected
#print axioms window_limits
#print axioms exit_lower
#print axioms exit_meas
#print axioms exit_finite
end NonLocalLib.Kernel.SliceLimit
