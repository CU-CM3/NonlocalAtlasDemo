module

public import NonLocalLib.Application.F5ScaleParabola
public import NonLocalLib.Application.F5ScaleSides
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Location of first contact below a translated boundary
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.FlatScale
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q : Space n} {i j k m : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "π₂" => Measure.prod vol vol


def bend (r d : ℝ) := d / r^2

theorem bend_pos (hr : 0 < r) (hd : 0 < d) : 0 < bend r d := by unfold bend; positivity

theorem bend_bound (hr : 0 < r) (hd : d ≤ ρ*r) (hρ : ρ ≤ 1/32) :
    bend r d * r ≤ 1/8 := by
  unfold bend
  have h := mul_le_mul_of_nonneg_right hρ hr.le
  field_simp
  linarith

theorem bend_size (hr : 0 < r) (d ρ : ℝ) :
    bend r d * (ρ*r)^2 = ρ^2*d := by unfold bend; field_simp

theorem slide (h : Below E x e r c d) (hr : 0 < r) (hd : 0 < d)
    (hp : 0 < ρ) (hp' : ρ ≤ 1/32)
    (hy : y ∈ edge E) (hy' : dist y x < ρ*r)
    (hl : ⟪e,y⟫ < c-d+ρ^2*d) :
    ∃ q ∈ Blowup.phase Eᶜ, dist q x ≤ 2*ρ*r ∧ ⟪e,q⟫ < c-d+2*ρ^2*d ∧
      IsMinOn (test x e (bend r d)) (closedBall x (r/2) ∩ Blowup.phase Eᶜ) q := by
  have ha := bend_pos hr hd
  have hd₀ : y ∈ closedBall x (r/2) := mem_closedBall.mpr
    (by linarith [mul_le_mul_of_nonneg_right hp' hr.le])
  have hc := (isCompact_closedBall x (r/2)).inter_right
    (show IsClosed (Blowup.phase Eᶜ) from Measure.isClosed_support)
  have ct : Continuous (test x e (bend r d)) := by unfold test; fun_prop
  have hy₀ := (on_edge hy).2
  obtain ⟨q,⟨hq,hq'⟩,hm⟩ := hc.exists_isMinOn ⟨y,hd₀,hy₀⟩ ct.continuousOn
  have ht : test x e (bend r d) q ≤ test x e (bend r d) y := hm ⟨hd₀,hy₀⟩
  unfold test at ht
  rw [← dist_eq_norm,← dist_eq_norm] at ht
  have h₁ : ⟪e,q⟫ + bend r d * dist q x ^ 2 < c-d+2*ρ^2*d := by
    have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hy'.le 2) ha.le
    rw [bend_size hr] at hb
    linarith only [hb,ht,hl]
  have h₂ := h.1 q hq' (by linarith [mem_closedBall.mp hq])
  refine ⟨q,hq',?_,by linarith only [h₁,mul_nonneg ha.le (sq_nonneg (dist q x))],hm⟩
  apply le_of_sq_le_sq _ (by positivity)
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [bend_size hr]
  linarith only [h₁,h₂,mul_pos (sq_pos_of_pos hp) hd]

end NonLocalLib.Application.F5.FlatScale
