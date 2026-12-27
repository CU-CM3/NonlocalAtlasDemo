module

public import NonLocalLib.Application.E4BoundTheorem
public import NonLocalLib.Application.E1Dirichlet
public import NonLocalLib.Application.E1OscThicker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Clipping the difference from a harmonic replacement
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Force
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

variable {c τ ρ U G W P X h z : ℝ}
open E4.Bound

variable {θ α T₀ M₀ : ℝ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff TestSplit E1.Osc


open NonLocalLib.Kernel.ImplicitFlow
variable {x y v w u a₀ a₁ b₀ b₁ z₀ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

variable {g : ℝ}

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}
def limitAt (t d x : ℝ) := min (max (x-t) 0) d

theorem limit_pos (hd : 0 < d) (t x : ℝ) : 0 ≤ limitAt t d x :=
  le_min (le_max_right _ _) hd.le

theorem limit_top (t d x : ℝ) : limitAt t d x ≤ d := min_le_right _ _

theorem limit_zero (hd : 0 < d) (hx : x ≤ t) : limitAt t d x = 0 := by
  rw [limitAt,max_eq_right (sub_nonpos.mpr hx),min_eq_left hd.le]

theorem limit_sat (hx : t+d ≤ x) : limitAt t d x = d :=
  min_eq_right ((show d ≤ x-t by linarith).trans (le_max_left _ _))

theorem limit_pair (t d : ℝ) (hx : y ≤ x) :
    limitAt t d y ≤ limitAt t d x ∧ limitAt t d x-limitAt t d y ≤ x-y := by
  refine ⟨min_le_min (max_le_max (by linarith) le_rfl) le_rfl,?_⟩
  unfold limitAt
  rcases le_total d (max (y-t) 0) with h|h
  · rw [min_eq_right h]
    linarith [min_le_right (max (x-t) 0) d]
  rw [min_eq_left h]
  have hi : max (x-t) 0 ≤ x-y+max (y-t) 0 :=
    max_le (by linarith [le_max_left (y-t) 0]) (by linarith [le_max_right (y-t) 0])
  linarith [min_le_left (max (x-t) 0) d]

theorem limit_lip (t d x y : ℝ) : |limitAt t d x-limitAt t d y| ≤ |x-y| := by
  rcases le_total y x with h|h
  · have hh := limit_pair t d h
    rw [abs_of_nonneg (sub_nonneg.mpr hh.1),abs_of_nonneg (sub_nonneg.mpr h)];exact hh.2
  have hh := limit_pair t d h
  rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr hh.1),
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact hh.2

end NonLocalLib.Application.E4.Force
