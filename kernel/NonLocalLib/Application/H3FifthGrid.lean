module

public import NonLocalLib.Kernel.RandomTime
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Squared increments on a uniform time grid

For Meerschaert and Scheffler (2004), Theorem 3.1, we use a direct
argument on continuous paths. A decreasing path in the unit interval
has vanishing sum of squared increments over a refining partition.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Dependence
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open NonLocalLib.Kernel InverseClock

def point (T : ℝ) (n i : ℕ) := (i:ℝ) * (T / (n+1:ℝ))

variable {T : ℝ} {n i : ℕ}

theorem left (T : ℝ) (n : ℕ) : point T n 0 = 0 := by simp [point]

theorem right (T : ℝ) (n : ℕ) : point T n (n+1) = T := by
  have h : (n:ℝ)+1 ≠ 0 := by positivity
  simp only [point, Nat.cast_add, Nat.cast_one]
  field_simp

theorem step (T : ℝ) (n i : ℕ) :
    point T n (i+1) - point T n i = T / (n+1:ℝ) := by
  simp only [point, Nat.cast_add, Nat.cast_one]
  ring

theorem increasing (h : 0 ≤ T) (n : ℕ) : Monotone (point T n) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)

theorem point_mem (h : 0 ≤ T) (hi : i ≤ n+1) : point T n i ∈ Icc 0 T :=
  ⟨(left T n).ge.trans (increasing h n (Nat.zero_le _)),
    (increasing h n hi).trans (right T n).le⟩

def energy (T : ℝ) (n : ℕ) (x : ℝ → ℝ) :=
  ∑ i ∈ Finset.range (n+1), (x (point T n i) - x (point T n (i+1)))^2

theorem energy_nn (T : ℝ) (n : ℕ) (x : ℝ → ℝ) : 0 ≤ energy T n x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

variable {x : ℝ → ℝ}

theorem energy_le (h : 0 ≤ T) (hm : Antitone x) (hx : ∀ t, x t ∈ Icc (0:ℝ) 1)
    {ε : ℝ} (he : 0 ≤ ε)
    (hd : ∀ i < n+1, x (point T n i) - x (point T n (i+1)) ≤ ε) :
    energy T n x ≤ ε := by
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1),
        ε * (x (point T n i) - x (point T n (i+1))) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hd i (Finset.mem_range.mp hi))
            (sub_nonneg.mpr (hm (increasing h n (Nat.le_succ i))))
    _ = ε * (x 0 - x T) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub' (fun i => x (point T n i)),
        left, right]
    _ ≤ ε := mul_le_of_le_one_right he ((sub_le_self _ (hx T).1).trans (hx 0).2)

theorem energy_one (h : 0 ≤ T) (hm : Antitone x) (hx : ∀ t, x t ∈ Icc (0:ℝ) 1)
    (n : ℕ) : energy T n x ≤ 1 :=
  energy_le h hm hx zero_le_one fun _ _ =>
    (sub_le_self _ (hx _).1).trans (hx _).2

theorem energy_zero (h : 0 ≤ T) (hm : Antitone x) (hx : ∀ t, x t ∈ Icc (0:ℝ) 1)
    (hc : Continuous x) : Tendsto (fun n => energy T n x) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (energy_nn _ _ _), ?_⟩
  intro ε he
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (show ContinuousOn x (Icc 0 T) from hc.continuousOn)) (ε/2) (half_pos he)
  obtain ⟨N,hN⟩ := exists_nat_gt (T / δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine lt_of_le_of_lt (energy_le h hm hx (half_pos he).le ?_) (half_lt_self he)
  intro i hi
  have hD : T / (n+1:ℝ) < δ := by
    rw [div_lt_iff₀ (by positivity), mul_comm]
    apply (div_lt_iff₀ hδ).mp
    exact hN.trans_le ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))
  have hdist := hd _ (point_mem h hi.le) _ (point_mem h (Nat.succ_le_of_lt hi)) (by
    rw [dist_comm,Real.dist_eq,step,abs_of_nonneg (by positivity)]
    exact hD)
  rw [Real.dist_eq] at hdist
  exact (le_abs_self _).trans hdist.le

#print axioms energy_zero

end NonLocalLib.Application.H3.Dependence
