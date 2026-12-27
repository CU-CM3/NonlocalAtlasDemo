module

public import NonLocalLib.Application.F5LimitOrientation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform height errors evaluated at the actual boundary points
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

variable [NeZero n]

theorem Family.collapse (h : Family s α A v k e u) (D : ℝ) (hb : 0 < b) :
    ∀ᶠ j in atTop, ∀ y ∈ edge (A j), ‖y‖ ≤ D →
      dist y (Blowup.shadow (v j) y) < b := by
  obtain ⟨l,hl,_⟩ := choose_radius D
  let K := (1+tilt α) * ((2:ℝ)^l)^(1+α)
  have hm := (h.small.const_mul K).eventually
    (eventually_lt_nhds (by simpa : K*0 < b))
  filter_upwards [hm,bound_dyadic h.positive h.below h.exp_pos h.indices h.scaled h.slabs l]
    with j hj hu
  intro y hy hD
  have hv := hu _ hy (by linarith)
  rw [height,abs_div,abs_of_pos (amp_pos _ _),div_le_iff₀ (amp_pos _ _)] at hv
  rw [Blowup.shadow,dist_self_sub_right,norm_smul,h.unit,mul_one,Real.norm_eq_abs]
  exact hv.trans_lt hj

theorem Family.approx (h : Family s α A v k e u) (hD : 0 < D) (hb : 0 < b) :
    ∀ᶠ j in atTop, ∀ y ∈ edge (A j), ‖y‖ ≤ D →
      dist (height (v j) α (k j) y) (u y) < b := by
  obtain ⟨d,hd,p⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:X) D).uniformContinuousOn_of_continuous h.cont.continuousOn)
    _ (half_pos hb)
  filter_upwards [h.collapse D hd,h.near D hD _ (half_pos hb)] with j hj hn
  intro y hy hr
  have u₁ := p y (mem_closedBall_zero_iff.mpr hr) _
    (mem_closedBall_zero_iff.mpr ((shadow_bound (h.unit j) y).trans hr)) (hj y hy hr)
  have u₂ := hn y hy hr
  exact (dist_triangle_right _ _ _).trans_lt ((add_lt_add u₂ u₁).trans_eq (add_halves b))

theorem Family.edge_limit (h : Family s α A v k e u)
    (hp : ∀ᶠ j in atTop, P j ∈ edge (A j)) (hx : Tendsto P atTop (𝓝 x)) :
    Tendsto (fun j => height (v j) α (k j) (P j)) atTop (𝓝 (u x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have h1 := (h.cont.tendsto _).comp hx
  have h2 := hx.norm.eventually (eventually_lt_nhds
    (by linarith : ‖x‖ < ‖x‖+1))
  filter_upwards [hp,h2,h.approx (by positivity : 0 < ‖x‖+1) (half_pos he),
    Metric.tendsto_nhds.mp h1 _ (half_pos he)] with j hj hr hu ht
  exact (dist_triangle _ (u (P j)) _).trans_lt
    ((add_lt_add (hu _ hj hr.le) ht).trans_eq (add_halves ε))

end NonLocalLib.Application.F5.Passage
