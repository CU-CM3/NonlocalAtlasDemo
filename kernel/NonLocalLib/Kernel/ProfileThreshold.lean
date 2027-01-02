module

public import NonLocalLib.Kernel.ProfileProjection
public import NonLocalLib.Kernel.SquareLoad
public import NonLocalLib.Kernel.ProfileGenerator
public import NonLocalLib.Kernel.ProfileDiagonal
public import NonLocalLib.Kernel.ProfileUniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A first-order uniform expansion, including a threshold mode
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

def Leading (d : X → ℝ) (u : ℝ → Lp ℝ 2 μ) (q : Lp ℝ 2 μ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ᵐ x ∂μ,
    |u t x - (1 - exp (-d x*t)) * q x| ≤ ε*t

theorem cut_bounds {D t : ℝ} (hd : 0 ≤ D) (ht : 0 ≤ t) :
    0 ≤ 1-exp (-D*t) ∧ 1-exp (-D*t) ≤ 1 ∧ 1-exp (-D*t) ≤ D*t ∧
      D*t ≤ (1-exp (-D*t))*(1+D*t) := by
  have hp := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) ht)
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (D*t)) (exp_pos (-D*t)).le
  rw [← exp_add,neg_mul,neg_add_cancel,exp_zero] at h
  simp only [neg_mul] at *
  exact ⟨sub_nonneg.mpr hp,sub_le_self _ (exp_pos _).le,by linarith [add_one_le_exp (-(D*t))],
    by linarith⟩

theorem cut_point {D t z : ℝ} (hd : 0 ≤ D) (ht : 0 ≤ t) :
    |(1-exp (-D*t))*z| ≤ t*|D*z| ∧
    |(1-exp (-D*t))*z| ≤ |z| ∧
    t*|D*z| ≤ |(1-exp (-D*t))*z| * (1+D*t) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cut_bounds hd ht
  rw [abs_mul,abs_mul,abs_of_nonneg h₁,abs_of_nonneg hd]
  exact ⟨by convert mul_le_mul_of_nonneg_right h₃ (abs_nonneg z) using 1; ring,
    mul_le_of_le_one_left (abs_nonneg _) h₂,
    by convert mul_le_mul_of_nonneg_right h₄ (abs_nonneg z) using 1 <;> ring⟩

theorem Acts.leading (h : Acts k d A) (hd : Loss μ d)
    (hl : ∀ᵐ x ∂μ, 0 ≤ d x) (hu : Orbit A u)
    (hq : A q = 0) (ht : Tendsto u atTop (𝓝 q)) (hm : BoundedAt u) : Leading d u q := by
  intro ε he
  obtain ⟨T,hT,hi⟩ := h.after hd le_rfl hl hu hq ht (half_pos he)
  obtain ⟨M,_,hM⟩ := hm T hT
  let C := SquareOrder.ceiling μ k*‖q‖
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop ((M+T*C)/(ε/2))] with t h₁ h₂
  have hp := hi (t-T) (sub_nonneg.mpr h₁)
  rw [add_sub_cancel] at hp
  filter_upwards [hl,hM,h.mode hq,hp] with x hx hy hz hw
  have hl' : |d x*q x| ≤ C := by rw [hz]; exact row_estimate k q x
  have hj := (cut_point (z:=q x) hx hT).1.trans (mul_le_mul_of_nonneg_left hl' hT)
  have hk : |exp (-d x*(t-T))*(u T x - (1-exp (-d x*T))*q x)| ≤ M + T*C := by
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (sub_nonneg.mp (cut_bounds hx (sub_nonneg.mpr h₁)).1)).trans
      ((abs_sub _ _).trans (add_le_add hy hj))
  have hh := (abs_add_le _ _).trans (add_le_add hw.1 hk)
  rw [show u t x-q x-exp (-d x*(t-T))*(u T x-q x) +
      exp (-d x*(t-T))*(u T x - (1-exp (-d x*T))*q x) =
      u t x - (1-exp (-d x*t))*q x by
        have ha : exp (-d x*t) = exp (-d x*(t-T))*exp (-d x*T) := by
          rw [← exp_add]; congr 1; ring
        rw [ha]; ring] at hh
  exact hh.trans (by linarith [(div_le_iff₀ (half_pos he)).mp h₂,mul_nonneg he.le hT])

end NonLocalLib.Kernel.ProfileFlow
