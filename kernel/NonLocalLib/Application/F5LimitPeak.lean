module

public import NonLocalLib.Application.F5LimitAnchor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximizers of the moving tests converge to the touching point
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

variable [NeZero n]

theorem Family.recovery (h : Family s α A v k e u) (hx : ⟪e,x⟫ = 0)
    (w : X) (B : ℝ) (hr : 0 < r) (hb : 0 < b) :
    ∀ᶠ j in atTop, ∃ z ∈ edge (A j) ∩ closedBall x r,
      u x - b < adjusted (height (v j) α (k j)) x w B z := by
  obtain ⟨P,hp,ht⟩ := h.anchor hx
  have hm := h.edge_limit hp ht
  have hl : Tendsto (fun j => adjusted (height (v j) α (k j)) x w B (P j))
      atTop (𝓝 (u x)) := by
    have hc : Tendsto (fun j => ⟪w,P j - x⟫) atTop (𝓝 ⟪w,x-x⟫) :=
      tendsto_const_nhds.inner (ht.sub_const x)
    simpa only [adjusted,sub_self,inner_zero_right,sub_zero,norm_zero,
      show (0:ℝ)^2=0 by norm_num,mul_zero,Pi.sub_apply] using
      (hm.sub hc).sub (((ht.sub_const x).norm.pow 2).const_mul (2*B))
  filter_upwards [hp,ht.eventually (closedBall_mem_nhds _ hr),
    hl.eventually (eventually_gt_nhds (by linarith : u x-b < u x))] with j hj hr' hu
  exact ⟨P j,⟨hj,hr'⟩,hu⟩

def Best (A : Set X) (v : X) (α : ℝ) (k : ℕ) (x w : X) (B r : ℝ) (q : X) :=
  q ∈ edge A ∩ closedBall x r ∧ ∀ y ∈ edge A ∩ closedBall x r,
    adjusted (height v α k) x w B y ≤ adjusted (height v α k) x w B q

theorem Family.contact_points (h : Family s α A v k e u)
    (hx : ⟪e,x⟫=0) (hb : 0 < B) (hr : 0 < r)
    (ha : ∀ z ∈ closedBall x r, adjusted u x w B z ≤ u x - B*‖z-x‖^2) :
    ∃ Q : ℕ → X, (∀ᶠ j in atTop, Best (A j) (v j) α (k j) x w B r (Q j)) ∧
      Tendsto Q atTop (𝓝 x) ∧
      Tendsto (fun j => height (v j) α (k j) (Q j)) atTop (𝓝 (u x)) := by
  obtain ⟨Q,hQ⟩ := h.peak_test hx w B hr
  have hl : Tendsto Q atTop (𝓝 x) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    let η := B*ε^2/2
    have hp : 0 < η := by unfold η; positivity
    filter_upwards [hQ,h.recovery hx w B hr hp,
      h.approx (by positivity : 0 < ‖x‖+r) hp] with j hj ht h'
    obtain ⟨z,hz,hz'⟩ := ht
    have hlo := hz'.trans_le (hj.2 z hz)
    have hq := ha _ hj.1.2
    have hzq := hj.1.2
    rw [mem_closedBall,dist_eq_norm] at hzq
    have hm := h' _ hj.1.1 (by linarith [norm_sub_norm_le (Q j) x])
    rw [Real.dist_eq] at hm
    rw [dist_eq_norm]
    by_contra! he'
    have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le he' 2) hb.le
    unfold adjusted at hlo hq
    unfold η at hlo hm
    linarith [(abs_lt.mp hm).2]
  exact ⟨Q,hQ,hl,h.edge_limit (hQ.mono fun _ hm => hm.1.1) hl⟩

end NonLocalLib.Application.F5.Passage
