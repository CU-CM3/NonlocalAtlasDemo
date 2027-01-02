module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8RimTest
public import NonLocalLib.Application.G8RimEdge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · The continuum term stays bounded near the selected point
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Rim

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

def expected (x : Plane) := moment η (0:Fin 2) * Debias.continuum γ ρ line x

theorem bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ rim, |expected x| ≤ C := by
  have hp (x : Plane) (hx : x ∈ rim) : 0 < closest x := by linarith [(row hx).1]
  have hc : ContinuousOn (D γ) rim := by
    intro x hx
    have he : ContDiffAt ℝ 1 (D γ) x := (smooth (hp x hx)).fderiv_right (by norm_num)
    exact he.continuousAt.continuousWithinAt
  have ht : ContinuousOn (fun x => moment η (0:Fin 2) * (-density * D γ x axis)) rim :=
    continuousOn_const.mul (continuousOn_const.mul (hc.clm_apply continuousOn_const))
  have hs : IsCompact rim := isCompact_closedBall _ _
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn ht
  refine ⟨|C|,abs_nonneg _,fun x hx => ?_⟩
  rw [expected,classical_value (hp x hx),← Real.norm_eq_abs]
  exact (hC x hx).trans (le_abs_self _)

theorem line_size {h : ℝ} (ht : h ≤ 1/128) {x y : Plane} (hx : x ∈ Ω) (hy : dist y x < 2*h) :
    |line y| ≤ 2 := by
  rw [line,abs_neg,← Real.norm_eq_abs]
  have he := dist_triangle y x 0
  rw [dist_zero_right,dist_zero_right] at he
  have hv : ‖x‖ < 1 := by simpa [Ω] using hx
  exact (PiLp.norm_apply_le y 0).trans (by linarith)

def tolerance (h M : ℝ) := (h+h^2)/M^4 + h/M^3 + h/M^2

def constant := (1+(1:ℝ)^2)/(1/64)^4 + 1/(1/64)^3 + 1/(1/64)^2

theorem controlled {h M : ℝ} (hh : 0 < h) (ht : h ≤ 1/128) (hm : 1/64 ≤ M) :
    tolerance h M ≤ constant := by
  have hd : h+h^2 ≤ 1+1^2 := by nlinarith
  have h1 : h ≤ 1 := by linarith
  have aux {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (k : ℕ) : a/M^k ≤ b/(1/64)^k :=
    (div_le_div_of_nonneg_left ha (by positivity) (pow_le_pow_left₀ (by norm_num) hm k)).trans
      (div_le_div_of_nonneg_right hb (by positivity))
  exact add_le_add (add_le_add (aux (by positivity) hd 4) (aux hh.le h1 3)) (aux hh.le h1 2)

end NonLocalLib.Application.G8.Rim
