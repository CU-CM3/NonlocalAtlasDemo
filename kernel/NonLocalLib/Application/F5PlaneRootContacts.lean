module

public import NonLocalLib.Application.F5PlaneMaximum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine tests at the two points of a positive excess
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}
    {L : ℝ}

def slope (L r : ℝ) := L/(4*Real.sqrt r^3)

theorem slope_pos (hL : 0 < L) (hr : 0 < r) : 0 < slope L r := by
  unfold slope; positivity

theorem High.upper (h : High f L x y) (hL : 0 < L) :
    Above f x ((2*slope L ‖x-y‖) • (x-y) + (128:ℝ) • x)
      (slope L ‖x-y‖+64) := by
  filter_upwards [ball_mem_nhds (0:H) (by norm_num : (0:ℝ)<1/2)] with w hw
  have m := h.peak w 0 (by simpa using hw) (by simp)
  rw [add_zero] at m
  have p := root_delta h.apart hL w
  unfold excess at m
  rw [show x+w-y=x-y+w by abel,norm_add_sq_real] at m
  simp only [inner_add_left,real_inner_smul_left,slope]
  linarith

theorem High.lower (h : High f L x y) (hL : 0 < L) :
    Above (-f) y ((-2*slope L ‖x-y‖) • (x-y)) (slope L ‖x-y‖) := by
  filter_upwards [ball_mem_nhds (0:H) (by norm_num : (0:ℝ)<1/2)] with w hw
  have m := h.peak 0 w (by simp) (by simpa using hw)
  rw [add_zero] at m
  have p := root_delta h.apart hL (-w)
  rw [inner_neg_right,norm_neg] at p
  unfold excess at m
  rw [show x-(y+w)=x-y + -w by abel] at m
  simp only [Pi.neg_apply,real_inner_smul_left,slope]
  linarith

variable [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

theorem High.lower_bound (h : High f L x y) (hL : 0 < L)
    (hf : Sub s f) (hg : Sub s (-f)) :
    ∃ t : ℝ, 0 < t ∧ t < ‖x-y‖/2 ∧ -1 ≤ tail s t f x - tail s t f y := by
  have hs := slope_pos hL h.apart
  have u := hf _ _ _ (by positivity) (h.upper hL) (1/2) (by norm_num)
  have v := hg _ _ _ hs (h.lower hL) (1/2) (by norm_num)
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hr : ∀ᶠ t in 𝓝[>] (0:ℝ), t < ‖x-y‖/2 :=
    (eventually_lt_nhds (half_pos h.apart)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,⟨u,v⟩,ht,hr⟩ := ((u.and v).and (ht.and hr)).exists
  rw [tail_neg] at v
  exact ⟨t,ht,hr,by linarith⟩

end NonLocalLib.Application.F5.Planar
