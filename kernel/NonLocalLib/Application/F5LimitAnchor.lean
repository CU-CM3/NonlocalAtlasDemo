module

public import NonLocalLib.Application.F5LimitApproximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximating an arbitrary point of the graph by actual boundary points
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

theorem Family.anchor (h : Family s α A v k e u) (hx : ⟪e,x⟫=0) :
    ∃ P : ℕ → X, (∀ᶠ j in atTop, P j ∈ edge (A j)) ∧ Tendsto P atTop (𝓝 x) := by
  let P := fun j => sample (A j) (v j) x
  have hp : ∀ᶠ j in atTop, P j ∈ edge (A j) ∧
      Blowup.shadow (v j) (P j) = Blowup.shadow (v j) x ∧ ‖P j‖ ≤ ‖x‖+1 := by
    filter_upwards [lift_eventually h.positive h.below h.exp_pos
      h.indices h.scaled h.slabs (‖x‖+1) (by positivity)] with j hj
    exact sample_spec hj (x:=x) (by linarith)
  refine ⟨P,hp.mono fun _ hj => hj.1,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hs := h.shadow (p:=fun _ => x) tendsto_const_nhds hx
  filter_upwards [hp,h.collapse (‖x‖+1) (half_pos hε),
    Metric.tendsto_nhds.mp hs _ (half_pos hε)] with j hj hm hw
  have hu := hm _ hj.1 hj.2.2
  rw [hj.2.1] at hu
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hu hw).trans_eq (add_halves ε))

def adjusted (f : X → ℝ) (x w : X) (B : ℝ) (z : X) :=
  f z - ⟪w,z-x⟫ - 2*B*‖z-x‖^2

theorem Family.peak_test (h : Family s α A v k e u) (hx : ⟪e,x⟫=0)
    (w : X) (B : ℝ) (hr : 0 < r) :
    ∃ Q : ℕ → X, ∀ᶠ j in atTop,
      Q j ∈ edge (A j) ∩ closedBall x r ∧
      ∀ y ∈ edge (A j) ∩ closedBall x r,
        adjusted (height (v j) α (k j)) x w B y ≤ adjusted (height (v j) α (k j)) x w B (Q j) := by
  obtain ⟨P,hp,hq⟩ := h.anchor hx
  apply sequence_choice (P:=fun j q => q ∈ edge (A j) ∩ closedBall x r ∧
    ∀ y ∈ edge (A j) ∩ closedBall x r,
      adjusted (height (v j) α (k j)) x w B y ≤ adjusted (height (v j) α (k j)) x w B q)
  filter_upwards [hp,hq.eventually (closedBall_mem_nhds _ hr)] with j hj hr'
  have c : Continuous (adjusted (height (v j) α (k j)) x w B) := by
    unfold adjusted height
    simp only [div_eq_mul_inv]
    fun_prop
  obtain ⟨q,hq,m⟩ := ((isCompact_closedBall x r).inter_left (closed_edge (A j))).exists_isMaxOn
    ⟨P j,hj,hr'⟩ c.continuousOn
  exact ⟨q,hq,fun _ hy => m hy⟩

end NonLocalLib.Application.F5.Passage
