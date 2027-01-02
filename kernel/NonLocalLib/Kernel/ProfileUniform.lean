module

public import NonLocalLib.Kernel.ProfileProjection
public import NonLocalLib.Kernel.SquareLoad
public import NonLocalLib.Kernel.ProfileGenerator
public import NonLocalLib.Kernel.ProfileDiagonal
public import NonLocalLib.Kernel.ProfileRemainder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Uniform convergence across a strict gap to the loss
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ProfileFlow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Semigroup Jump.Square Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {k : Jump.Rate X} {d : X → ℝ} {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

variable {q : Lp ℝ 2 μ} {u : ℝ → Lp ℝ 2 μ} {b : ℝ}

def UniformLimit (u : ℝ → Lp ℝ 2 μ) (q : Lp ℝ 2 μ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ᵐ x ∂μ, |u t x - q x| ≤ ε

def BoundedAt (u : ℝ → Lp ℝ 2 μ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂μ, |u t x| ≤ M

theorem Acts.bounded_mode (h : Acts k d A)
    (ha : 0 < b) (hl : ∀ᵐ x ∂μ, b ≤ d x) (hq : A q = 0) :
    ∀ᵐ x ∂μ, |q x| ≤ SquareOrder.ceiling μ k * ‖q‖ / b := by
  filter_upwards [hl,h.mode hq] with x hx hy
  rw [le_div_iff₀ ha,mul_comm]
  refine (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans ?_
  have he := row_estimate k q x
  rwa [← hy,abs_mul,abs_of_pos (ha.trans_le hx)] at he

theorem Acts.uniform (h : Acts k d A) (hd : Loss μ d)
    (ha : 0 < b) (hl : ∀ᵐ x ∂μ, b ≤ d x) (hu : Orbit A u)
    (hq : A q = 0) (ht : Tendsto u atTop (𝓝 q)) (hm : BoundedAt u) :
    UniformLimit u q := by
  intro ε he
  obtain ⟨T,hT,hi⟩ := h.after hd ha.le hl hu hq ht (show 0 < ε/2*b by positivity)
  obtain ⟨M,_,hM⟩ := hm T hT
  let B := M + SquareOrder.ceiling μ k * ‖q‖ / b
  have htend : Tendsto (fun t : ℝ => exp (-b*(t-T))*B) atTop (𝓝 0) := by
    have hv := (tendsto_atTop_add_const_right atTop (-T) (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop))
    have hr := tendsto_exp_atBot.comp (hv.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
    simpa [Function.comp_def,sub_eq_add_neg] using hr.mul_const B
  filter_upwards [eventually_ge_atTop T,htend.eventually (gt_mem_nhds (half_pos he))] with t h₁ h₂
  have hp := hi (t-T) (sub_nonneg.mpr h₁)
  rw [add_sub_cancel] at hp
  filter_upwards [hl,hM,h.bounded_mode ha hl hq,hp] with x hx hy hz hw
  have hi' := hw.2 b ha le_rfl
  rw [mul_div_cancel_right₀ _ ha.ne'] at hi'
  have hj : |u T x - q x| ≤ B := (abs_sub _ _).trans (add_le_add hy hz)
  have hk : |exp (-d x*(t-T))*(u T x - q x)| ≤ ε/2 := by
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_mul (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hx) (sub_nonneg.mpr h₁))) hj
      (abs_nonneg _) (exp_pos _).le).trans h₂.le
  have hg := (abs_sub_le (u t x - q x) (exp (-d x*(t-T))*(u T x - q x)) 0)
  rw [sub_zero,sub_zero] at hg
  exact hg.trans ((add_le_add hi' hk).trans_eq (add_halves ε))

end NonLocalLib.Kernel.ProfileFlow
