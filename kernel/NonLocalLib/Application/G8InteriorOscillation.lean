module

public import NonLocalLib.Application.G8InteriorGeometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric summation at the radius of a pair of points
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Interior
open MeasureTheory Filter Topology Set Metric
open Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E Y : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup Y] {f : ℕ → E → Y} {u : E → Y} {Ω : Set E}
    {x y z : E} {R C σ t a b M L : ℝ} {i j : ℕ}

def Osc (u : E → Y) (Ω : Set E) (σ M : ℝ) :=
  ∀ x ∈ Ω, ∀ y ∈ Ω, ‖u y-u x‖ ≤ M * ‖y-x‖^σ

def Regular (u : E → Y) (Ω : Set E) (σ : ℝ) := ∃ M > (0:ℝ), Osc u Ω σ M

def LinearBound (u : E → Y) (Ω : Set E) (M : ℝ) :=
  ∀ x ∈ Ω, ∀ y ∈ Ω, ‖u y-u x‖ ≤ M * ‖y-x‖

theorem rate_succ (hr : 0 < R) (i : ℕ) (σ : ℝ) :
    rad R (i+1)^σ / rad R (i+1) = 2*ratio σ * (rad R i^σ / rad R i) := by
  rw [rad_succ,div_eq_mul_one_div _ (2:ℝ),Real.mul_rpow (rad_pos hr i).le (by norm_num)]
  unfold ratio
  ring

theorem growing (hr : 0 < R) (ha : σ < 1) (hm : 0 < M)
    (h₀ : LinearBound (f 0) Ω L)
    (h : ∀ i, LinearBound (fun z => f (i+1) z - f i z) Ω
      (M * (rad R i^σ / rad R i))) :
    ∃ D > (0:ℝ), ∀ i, LinearBound (f i) Ω (D * (rad R i^σ / rad R i)) := by
  have hq : 0 < 2*ratio σ - 1 := by linarith [ratio_large ha]
  have hv : 0 < R^σ/R := by positivity
  let D := max (L / (R^σ/R)) (M/(2*ratio σ-1))
  have h₁ : L ≤ D*(R^σ/R) := (div_le_iff₀ hv).mp (le_max_left _ _)
  have h₂ : M ≤ D*(2*ratio σ-1) := (div_le_iff₀ hq).mp (le_max_right _ _)
  refine ⟨D,(div_pos hm hq).trans_le (le_max_right _ _),?_⟩
  intro i
  induction i with
  | zero =>
    rw [rad_zero]
    exact fun x hx y hy => (h₀ _ hx _ hy).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  | succ i ih =>
    intro x hx y hy
    have he : f (i+1) y - f (i+1) x =
        (f i y - f i x) + ((f (i+1) y - f i y) - (f (i+1) x - f i x)) := by abel
    rw [he,rate_succ hr]
    refine (norm_add_le _ _).trans ((add_le_add (ih _ hx _ hy) (h i _ hx _ hy)).trans ?_)
    have hp := rad_pos hr i
    linarith only [mul_le_mul_of_nonneg_right h₂
      (show 0 ≤ rad R i^σ / rad R i * ‖y-x‖ by positivity)]

variable [CompleteSpace Y]

theorem oscillation (hr : 0 < R) (ha : 0 < σ) (hc : 0 < C)
    (h : Decay f (ball z (R/2)) R C σ)
    (hm : 0 < M) (ht : ∀ i, LinearBound (f i) (ball z (R/2)) (M*(rad R i^σ/rad R i))) :
    Regular (limit f) (ball z (R/2)) σ := by
  let B := C/(1-ratio σ)
  have hb : 0 < B := div_pos hc (sub_pos.mpr (ratio_small ha))
  refine ⟨(2*B+M)*(2:ℝ)^σ,by positivity,fun x hx y hy => ?_⟩
  by_cases he : y = x
  · simp [he,Real.zero_rpow ha.ne']
  have hd : ‖y-x‖ < R := by
    rw [← dist_eq_norm]
    linarith [mem_ball.mp hx,mem_ball.mp hy,dist_triangle_right y x z]
  obtain ⟨i,h₁,h₂⟩ := halves (norm_sub_pos_iff.mpr he) hd
  have hp := rad_pos hr i
  have h₃ : dist (f i y) (f i x) ≤ M * rad R i ^ σ := by
    rw [dist_eq_norm]
    exact ((ht i _ hx _ hy).trans (mul_le_mul_of_nonneg_left h₂.le
      (by positivity))).trans_eq (by field_simp)
  have h₄ : dist (limit f y) (limit f x) ≤ (2*B+M)*rad R i ^ σ := by
    unfold B
    linarith only [h₃,dist_triangle (limit f y) (f i y) (limit f x),
      dist_triangle (f i y) (f i x) (limit f x),dist_comm (limit f y) (f i y),
      h.tail hr ha hx i,h.tail hr ha hy i]
  rw [rad_succ] at h₁
  rw [← dist_eq_norm,mul_assoc,← Real.mul_rpow (by norm_num) (norm_nonneg _)]
  exact h₄.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hp.le (by linarith) ha.le) (by positivity))

end NonLocalLib.Application.G8.Interior
