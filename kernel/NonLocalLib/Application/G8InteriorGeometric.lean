module

public import NonLocalLib.Application.G8InteriorLocalBound
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing scale increments with a quantitative Hölder tail
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Interior
open MeasureTheory Filter Topology Set Metric
open Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E Y : Type*} [NormedAddCommGroup Y] {f : ℕ → E → Y} {u : E → Y} {Ω : Set E}
    {x y z : E} {R C σ t a b M L : ℝ} {i j : ℕ}

def limit (f : ℕ → E → Y) (x : E) := limUnder atTop (fun i => f i x)

def ratio (σ : ℝ) := ((1:ℝ)/2)^σ

theorem ratio_pos (σ : ℝ) : 0 < ratio σ := by unfold ratio; positivity

theorem ratio_small (ha : 0 < σ) : ratio σ < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) ha

theorem ratio_large (ha : σ < 1) : 1/2 < ratio σ := by
  have h := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0:ℝ)<1/2) (by norm_num) ha
  simpa [ratio] using h

theorem scale_power (hr : 0 < R) (σ : ℝ) (i : ℕ) :
    rad R i ^ σ = R^σ * ratio σ ^ i := by
  rw [rad,Real.mul_rpow hr.le (by positivity),ratio,← Real.rpow_natCast_mul (by norm_num),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤1/2),mul_comm σ]

def Decay (f : ℕ → E → Y) (Ω : Set E) (R C σ : ℝ) :=
  ∀ i x, x ∈ Ω → ‖f (i+1) x - f i x‖ ≤ C * rad R i ^ σ

theorem Decay.geometric (h : Decay f Ω R C σ) (hr : 0 < R)
    (hx : x ∈ Ω) (i : ℕ) :
    dist (f i x) (f (i+1) x) ≤ C*R^σ*ratio σ^i := by
  rw [dist_comm,dist_eq_norm,mul_assoc,← scale_power hr]
  exact h i _ hx

variable [CompleteSpace Y]

theorem Decay.tendsto (h : Decay f Ω R C σ) (hr : 0 < R) (ha : 0 < σ)
    (hx : x ∈ Ω) : Tendsto (fun i => f i x) atTop (𝓝 (limit f x)) := by
  obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ (ratio_small ha) (h.geometric hr hx))
  exact tendsto_nhds_limUnder ⟨l,hl⟩

theorem Decay.tail (h : Decay f Ω R C σ) (hr : 0 < R) (ha : 0 < σ)
    (hx : x ∈ Ω) (i : ℕ) :
    dist (f i x) (limit f x) ≤ C/(1-ratio σ) * rad R i ^ σ := by
  refine (dist_le_of_le_geometric_of_tendsto _ _ (ratio_small ha) (h.geometric hr hx)
    (h.tendsto hr ha hx) i).trans_eq ?_
  rw [scale_power hr]
  ring

theorem Decay.uniform (h : Decay f Ω R C σ) (hr : 0 < R) (ha : 0 < σ) :
    TendstoUniformlyOn f (limit f) atTop Ω := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht : Tendsto (fun i => C/(1-ratio σ)*rad R i ^ σ) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow ha.ne',mul_zero] using
      ((rad_lim R).rpow_const (Or.inr ha.le)).const_mul (C/(1-ratio σ))
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with i hi
  intro x hx
  rw [dist_comm]
  exact (h.tail hr ha hx i).trans_lt hi

end NonLocalLib.Application.G8.Interior
