module

public import NonLocalLib.Application.F5ScaleHarnack
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Keeping the same graph data when reversing the normal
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

structure Family (s α : ℝ) (A : ℕ → Set X) (v : ℕ → X) (k : ℕ → ℕ)
    (e : X) (u : X → ℝ) : Prop where
  positive : 0 < s
  below : s < 1
  exp_pos : 0 < α
  exp_lt : α < s
  indices : Tendsto k atTop atTop
  scaled : ∀ j, Rescaled (A j) s α (k j)
  slabs : ∀ j, slab (A j) (v j) 1 (amplitude α (k j))
  axes : Tendsto v atTop (𝓝 e)
  cont : Continuous u
  growth : Growth α u
  near : Near A v α k u

theorem height_neg (w : X) (α : ℝ) (j : ℕ) (x : X) :
    height (-w) α j x = - height w α j x := by
  rw [height,height,inner_neg_left,neg_div]

theorem shadow_neg (w p : X) : shadow (-w) p = shadow w p := by
  simp [shadow]

theorem Family.flip (h : Family s α A v k e u) : Family s α A (-v) k (-e) (-u) := by
  refine ⟨h.positive,h.below,h.exp_pos,h.exp_lt,h.indices,h.scaled,?_,h.axes.neg,
    h.cont.neg,?_,?_⟩
  · intro j
    refine ⟨by simpa using (h.slabs j).1,fun z hz ht => ?_⟩
    simpa using (h.slabs j).2 z hz ht
  · obtain ⟨K,hK,p⟩ := h.growth
    exact ⟨K,hK,fun z => by simpa using p z⟩
  intro R hR ε hε
  filter_upwards [h.near R hR ε hε] with j hj
  intro p hp hr
  simpa [height_neg,shadow_neg] using hj _ hp hr

theorem Family.unit (h : Family s α A v k e u) (j : ℕ) : ‖v j‖ = 1 :=
  (h.slabs j).1

theorem Family.small (h : Family s α A v k e u) :
    Tendsto (fun j => amplitude α (k j)) atTop (𝓝 0) :=
  (amp_vanish h.exp_pos).comp h.indices

theorem Family.shadow {p : ℕ → X} (h : Family s α A v k e u)
    (hp : Tendsto p atTop (𝓝 x)) (hx : ⟪e,x⟫=0) :
    Tendsto (fun j => Blowup.shadow (v j) (p j)) atTop (𝓝 x) := by
  have ht : Tendsto (fun j => ⟪v j,p j⟫) atTop (𝓝 0) := by
    rw [← hx]
    exact h.axes.inner hp
  simpa only [Blowup.shadow,zero_smul,sub_zero] using hp.sub (ht.smul h.axes)

end NonLocalLib.Application.F5.Passage
