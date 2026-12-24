module

public import NonLocalLib.Application.N3EnergyFigureLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Figure 1 on the dyadic refinements starting at 16 cells

Tao, Tian and Du (2017), §5.4, p. 296. The source uses
the local target x²(1−x)². We solve the constant-element
Galerkin cell balances of (40) at r = 1, using a first-cell
anchor inferred from the figure. The limit differs from
the target even modulo an additive constant. The printed
marks themselves are compared separately by numerical
means. Their agreement is not a theorem about a PDF.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N3.Figure

open MeasureTheory Set Filter Topology Function
open NonLocalLib.Kernel NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic NonLocalLib.Kernel.ReflectedLoad
open scoped Classical

local notation "J" => Ioo (0 : ℝ) 1
local notation "μ" => volume.restrict J

def count (n : ℕ) := 2^(n+4)
def width (n : ℕ) : ℝ := (1/2)^(n+4)

theorem dyadic_mesh (n : ℕ) : Mesh (count n) (width n) := by
  constructor
  · unfold width
    positivity
  unfold count width
  push_cast
  rw [← mul_pow]
  norm_num

theorem widths_vanish : Tendsto width atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
  unfold width
  simpa only [pow_add,zero_mul] using h.mul_const ((1/2:ℝ)^4)

theorem dyadic_peak (n : ℕ) :
    IsGreatest (height (width n) '' Iio (count n)) (1/24 - (width n)^2/6) := by
  have e : count n = 2 * 2^(n+3) := by unfold count; exact pow_succ' _ (n+3)
  have m := dyadic_mesh n
  rw [e] at m ⊢
  exact peak m (balanced m) (initial _)

-- claim: N3-figure-1@1
/-- Figure 1, continuum limit of the r = 1 constant-element
solutions and their exact peaks along the dyadic sequence.
The proof starts at the cell integrals, includes both boundary
balances, and uses every mesh width from 2⁻⁴ down to zero. -/
theorem figure_one :
    (∀ n, Balance (count n) (width n) (height (width n)) ∧
      height (width n) 0 = 0 ∧
      IsGreatest (height (width n) '' Iio (count n)) (1/24 - (width n)^2/6)) ∧
    TendstoUniformlyOn (fun n => plot (count n) (width n) (height (width n)))
      (fun x => 2/3*target x) atTop (Icc (0:ℝ) 1) ∧
    Tendsto (fun n => 1/24 - (width n)^2/6) atTop (𝓝 (1/24)) ∧
    (¬ ∃ c : ℝ, EqOn (fun x => 2/3*target x + c) target (Icc (0:ℝ) 1)) := by
  refine ⟨fun n => ⟨balanced (dyadic_mesh n),initial _,dyadic_peak n⟩,
    profile_limit dyadic_mesh widths_vanish (fun n => balanced (dyadic_mesh n))
      (fun _ => initial _),?_,different_even_up_to_constant⟩
  have h := (tendsto_const_nhds (x := (1/24:ℝ))).sub ((widths_vanish.pow 2).div_const 6)
  simpa using h

#print axioms figure_one

end NonLocalLib.Application.N3.Figure
