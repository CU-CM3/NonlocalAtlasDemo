module

public import NonLocalLib.Application.F5ChartChords
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power decay on arbitrary chords and a uniform cone at small scales
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Chart
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale Passage
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
variable {N k : ℕ} {v : ℕ → Space n}

theorem bracket (ht : 0 < t) (ht' : t < radius N) :
    ∃ i, N ≤ i ∧ t < radius i ∧ radius i ≤ 2*t := by
  have hz : Tendsto radius atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).inv_tendsto_atTop
  have ex : ∃ k, t ≥ radius (N+k+1) := by
    obtain ⟨k,hk⟩ := eventually_atTop.mp (hz.eventually (gt_mem_nhds ht))
    exact ⟨k,le_of_lt (hk (N+k+1) (by omega))⟩
  refine ⟨N+Nat.find ex,by omega,?_,?_⟩
  · generalize hk : Nat.find ex = k
    cases k with
    | zero => simpa using ht'
    | succ k =>
      rw [← Nat.add_assoc]
      exact lt_of_not_ge (Nat.find_min ex (show k < Nat.find ex by omega))
  have h := Nat.find_spec ex
  rw [rad_half] at h
  linarith

theorem power_amp (α : ℝ) (i : ℕ) : amplitude α i = radius i ^ α := by
  rw [amplitude,radius,Real.rpow_neg (by norm_num : (0:ℝ)≤2),
    Real.inv_rpow (by positivity),inv_pow,← Real.rpow_natCast_mul (by norm_num),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  rw [mul_comm α]

def error (α : ℝ) (N : ℕ) :=
  (2 + cost α) * (2:ℝ)^α + (radius N ^ α)⁻¹

theorem error_pos (ha : 0 < α) (N : ℕ) : 0 < error α N := by
  have := cost_pos ha
  have := rad_pos N
  unfold error
  positivity

structure Cone (E : Set X) (e w : X) (α r C : ℝ) : Prop where
  unit : ‖w‖ = 1
  transverse : 7/8 ≤ |⟪w,e⟫|
  localBound : ∀ x ∈ edge E, ‖x‖ < r → |⟪w,x⟫| ≤ ‖x‖/8
  power : ∀ x ∈ edge E, |⟪w,x⟫| ≤ C * ‖x‖^α * ‖x‖

theorem near_bound (ha : 0 < α) (hv : Tracks E v α)
    (hw : ∀ i, N ≤ i → ∀ x : X, |⟪w,x⟫| ≤ |⟪v i,x⟫| + cost α * amplitude α i * ‖x‖)
    (hx : x ∈ edge E) (hr : ‖x‖ < radius N) :
    |⟪w,x⟫| ≤ (2 + cost α) * amplitude α N * ‖x‖ ∧
    |⟪w,x⟫| ≤ (2 + cost α) * (2:ℝ)^α * ‖x‖^α * ‖x‖ := by
  by_cases h : x = 0
  · simp [h]
  obtain ⟨i,hi,h₁,h₂⟩ := bracket (norm_pos_iff.mpr h) hr
  have h₃ : |⟪w,x⟫| ≤ (2 + cost α) * amplitude α i * ‖x‖ := by
    refine (hw i hi x).trans ?_
    have h₄ := (hv i).2 _ hx h₁
    rw [width] at h₄
    linarith only [h₄,mul_le_mul_of_nonneg_right h₂ (amp_pos α i).le]
  have hh : 0 ≤ 2 + cost α := by linarith [cost_pos ha]
  constructor
  · exact h₃.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (amp_anti ha hi) hh) (norm_nonneg _))
  have hp := Real.rpow_le_rpow (rad_pos i).le h₂ ha.le
  rw [Real.mul_rpow (by norm_num) (norm_nonneg _),← power_amp] at hp
  rw [mul_assoc (2 + cost α) ((2:ℝ)^α)]
  exact h₃.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp hh) (norm_nonneg _))

end NonLocalLib.Application.F5.Chart
