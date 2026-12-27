module

public import NonLocalLib.Application.F5LimitPoint
public import NonLocalLib.Application.F5LimitProbe
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two opposite heights give the second difference of the graph
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Passage
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
variable {u : Space n → ℝ}
variable {A : ℕ → Set (Space n)} {v : ℕ → Space n} {k : ℕ → ℕ}
variable {G : ℕ → Set (Space n)} {P Q Z : ℕ → Space n}

theorem Family.shift_sign (h : Family s α A v k e u)
    (hg : ∀ᶠ j in atTop, Oriented (A j) (G j) (v j) s D (C*amplitude α (k j)) (k j))
    (hq : Tendsto Q atTop (𝓝 x)) (hh : Tendsto (fun j => height (v j) α (k j) (Q j))
      atTop (𝓝 (u x)))
    (hz : Tendsto Z atTop (𝓝 z)) (ht : ∀ᶠ j in atTop, ⟪v j,Z j⟫ = amplitude α (k j)*l)
    (hd : ‖x‖+‖z‖+1 < D) (hx : ⟪e,x⟫ = 0) (hp : ⟪e,z⟫ = 0)
    (hl : l ≠ u (x+z) - u x) :
    ∀ᶠ j in atTop, signAt (G j) (Q j) (Z j) = stepAt (u (x+z) - u x) l := by
  have hv : Tendsto (fun j => height (v j) α (k j) (Q j+Z j)) atTop (𝓝 (u x + l)) := by
    apply (hh.add_const l).congr'
    filter_upwards [ht] with j hj
    rw [height,height,inner_add_right,hj,add_div,mul_div_cancel_left₀ _ (amp_pos _ _).ne']
  have hm := h.sign hg (P:=fun j => Q j + Z j) (hq.add hz) hv
    (by linarith [norm_add_le x z]) (by rw [inner_add_right,hx,hp,zero_add])
    (fun he => hl (by linarith))
  have he : u x + l < u (x+z) ↔ l < u (x+z) - u x := by constructor <;> intro h' <;> linarith
  simpa only [signAt,stepAt,he] using hm

theorem Family.symm_step (h : Family s α A v k e u)
    (hg : ∀ᶠ j in atTop, Oriented (A j) (G j) (v j) s D (C*amplitude α (k j)) (k j))
    (hq : Tendsto Q atTop (𝓝 x)) (hh : Tendsto (fun j => height (v j) α (k j) (Q j))
      atTop (𝓝 (u x)))
    (hz : Tendsto Z atTop (𝓝 z)) (ht : ∀ᶠ j in atTop, ⟪v j,Z j⟫ = amplitude α (k j)*l)
    (hd : ‖x‖+‖z‖+1 < D) (hx : ⟪e,x⟫ = 0) (hp : ⟪e,z⟫ = 0)
    (hl : l ≠ u (x+z) - u x) (hl' : l ≠ -(u (x-z) - u x)) :
    ∀ᶠ j in atTop, FlatScale.symm (G j) (Q j) (Z j) =
      stepAt (u (x+z) - u x) l - stepAt (-(u (x-z) - u x)) l := by
  have hm := h.shift_sign hg hq hh hz ht hd hx hp hl
  have ht' : ∀ᶠ j in atTop, ⟪v j,(-Z) j⟫ = amplitude α (k j)*(-l) := by
    filter_upwards [ht] with j hj
    rw [Pi.neg_apply,inner_neg_right,hj,mul_neg]
  have hv := h.shift_sign hg hq hh (Z:=-Z) hz.neg ht' (by simpa using hd) hx
    (by simpa using hp) (by rw [← sub_eq_add_neg]; exact fun h' => hl' (by linarith))
  filter_upwards [hm,hv] with j hj hj'
  rw [Pi.neg_apply,← sub_eq_add_neg,step_reflect hl'] at hj'
  rw [FlatScale.symm,hj,hj']
  exact (sub_eq_add_neg _ _).symm

end NonLocalLib.Application.F5.Passage
