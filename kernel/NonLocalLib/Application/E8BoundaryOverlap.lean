module

public import NonLocalLib.Application.E8BoundaryArithmetic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A quadratic estimate for successive corrections on shrinking layers
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8.Boundary
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ContDiff
open C10 (Space)
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t δ ε K L : ℝ} {k m : ℕ}
local notation "X" => Space n

variable {u f g : Space n → ℝ} {x y v c h : Space n} {Ω S : Set (Space n)}

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {F G : Y → ℝ}

def excess (F G : Y → ℝ) (y : Y) := max ((F y + G y)^2 - F y^2 - 2 * G y^2) 0

omit [MeasurableSpace Y] in
theorem excess_bound (F G : Y → ℝ) (y : Y) : ‖excess F G y‖ ≤ F y^2 := by
  rw [excess,Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [sq_nonneg (F y-G y)]) (sq_nonneg _)

theorem excess_int (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    Integrable (excess F G) μ := by
  have h := ((sq_int (hF.add hG)).sub (sq_int hF)).sub ((sq_int hG).const_mul 2)
  exact (sq_int hF).mono' (h.1.sup aestronglyMeasurable_const) (ae_of_all _ (excess_bound F G))

theorem sq_excess (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    sq μ (F+G) ≤ sq μ F + 2*sq μ G + ∫ y, excess F G y ∂μ := by
  have hi := sq_int hF
  have hj := (sq_int hG).const_mul 2
  have hk := excess_int hF hG
  refine (integral_mono (sq_int (hF.add hG)) ((hi.add hj).add hk) ?_).trans_eq ?_
  · intro y
    simp only [Pi.add_apply,excess]
    linarith [le_max_left ((F y + G y)^2 - F y^2 - 2 * G y^2) 0]
  simp only [integral_add' (hi.add hj) hk,integral_add' hi hj,integral_const_mul,sq]

def Fades (μ : Measure Y) (G : ℕ → Y → ℝ) := ∀ᵐ y ∂μ, ∀ᶠ k in atTop, G k y = 0

theorem sq_eventually (hF : MemLp F 2 μ) {g : ℕ → Y → ℝ}
    (hg : ∀ k, MemLp (g k) 2 μ) (hf : Fades μ g) :
    ∀ᶠ k in atTop, sq μ (F+g k) ≤ sq μ F + 2*sq μ (g k) + 1 := by
  have hi := tendsto_integral_of_dominated_convergence (μ:=μ) (F:=fun k => excess F (g k))
    (f:=fun _ => (0:ℝ)) (fun y => F y^2) (fun k => (excess_int hF (hg k)).1) (sq_int hF)
    (fun k => ae_of_all _ (excess_bound F (g k))) (by
      filter_upwards [hf] with y hy
      apply tendsto_const_nhds.congr'
      filter_upwards [hy] with k hk
      simp [excess,hk])
  rw [integral_zero] at hi
  filter_upwards [hi.eventually (gt_mem_nhds one_pos)] with k hk
  exact (sq_excess hF (hg k)).trans (add_le_add_right hk.le _)

end NonLocalLib.Application.E8.Boundary
