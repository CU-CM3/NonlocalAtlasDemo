module

public import NonLocalLib.Application.F4CoverVolumes
public import NonLocalLib.Application.F4CoverVariation
public import NonLocalLib.Application.F4CoverMeasurable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, the supergradient estimate for a selected cube
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.ABP
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity Weak
open NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {α β A B C D E M R r d L a b s σ c ε δ F : ℝ}
  {u f q H : Space n → ℝ} {x y z w p v : Space n} {Ω : Set (Space n)}

namespace Cube

variable {Q P : Cube n}

def Eligible (u f : X → ℝ) (L R : ℝ) (Q : Cube n) :=
  ∃ x ∈ Q.lid, ∃ r ∈ Ioc (0:ℝ) R, Q.width = r/4 ∧ Good u f L r x

theorem lid_small (hx : x ∈ Q.lid) (hx' : x ∈ contacts u) (hw : Q.width ≤ 1/8) :
    Q.lid ⊆ ball (0:X) 2 := by
  intro y hy
  rw [mem_ball]
  linarith [dist_lid hy hx,dist_triangle y x 0,mem_ball.mp hx'.1]

theorem slope_inclusion (h : Touch u x p) (hu : Hyp a b σ u f)
    (hg : Abundant u x p (L*f x) r) (hL : 0 < L) (hf : 0 ≤ f x) (hF : f x ≤ F)
    (hr : r ∈ Ioc 0 (1/8)) (hw : Q.width = r/4) (hx : x ∈ Q.lid) :
    gradients u Q.body ⊆ closedBall p (32*L*Real.sqrt n*F*Q.half) := by
  rintro v ⟨y,hy,hv⟩
  rw [Q.closure_body] at hy
  have hd : dist y x ≤ r/4 := (dist_lid hy hx).trans_eq hw
  have hh := h.variation hu hg (mul_nonneg hL.le hf) ⟨hr.1,hr.2.trans (by norm_num)⟩ hd hv
  have he : r = 8*Real.sqrt n*Q.half := by unfold width at hw; linarith
  refine mem_closedBall.mpr (hh.trans ?_)
  have ht := mul_le_mul_of_nonneg_left hF (mul_nonneg hL.le hr.1.le)
  rw [he] at ht ⊢
  linarith

theorem slope_measure (h : Touch u x p) (hu : Hyp a b σ u f)
    (hg : Abundant u x p (L*f x) r) (hL : 0 < L) (hf : 0 ≤ f x) (hF : f x ≤ F)
    (hr : r ∈ Ioc 0 (1/8)) (hw : Q.width = r/4) (hx : x ∈ Q.lid)
    (hC : (32*L*Real.sqrt n)^n ≤ C) :
    IsCompact (gradients u Q.body) ∧
    volume.real (gradients u Q.body) ≤ C*F^n*volume.real Q.body := by
  have hs := slope_inclusion h hu hg hL hf hF hr hw hx
  refine ⟨hu.gradients_compact (by rw [Q.closure_body]; exact Q.compact_lid) ?_ hs,?_⟩
  · rw [Q.closure_body]
    exact (lid_small hx h.contact (by linarith [hr.1,hr.2])).trans
      (ball_subset_ball (by norm_num))
  have hp := Q.positive
  have hF' := hf.trans hF
  have hme := measureReal_mono (μ := vol) hs (isCompact_closedBall _ _).measure_lt_top.ne
  rw [closed_mass _ (by positivity),mul_pow,mul_pow, mul_assoc _ (Q.half^n)] at hme
  exact hme.trans (mul_le_mul (mul_le_mul_of_nonneg_right hC (by positivity)) Q.body_lower
    (by exact mul_nonneg (by positivity) (V_pos n).le)
    (mul_nonneg (le_trans (by positivity) hC) (by positivity)))

#print axioms slope_measure

end Cube

end NonLocalLib.Application.F4.ABP
