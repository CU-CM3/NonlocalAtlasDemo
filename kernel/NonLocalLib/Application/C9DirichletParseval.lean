module

public import NonLocalLib.Application.C9DirichletChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total fractional gradient energy on the chart
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n


theorem symbol_sq (hs : 0 < s) (ξ : X) (z : ℂ) :
    ∑ j : Fin n, ‖derivSymbol s ξ j * z‖^2 = order s ξ^2 * ‖z‖^2 := by
  by_cases he : ξ = 0
  · simp [he,derivSymbol,unitCoord,order,Real.zero_rpow hs.ne']
  have ht : ∑ j : Fin n, unitCoord ξ j ^ 2 = 1 := by
    apply Complex.ofReal_injective
    push_cast
    exact sumUnit _ he
  have h (j : Fin n) :
      ‖derivSymbol s ξ j * z‖^2 = unitCoord ξ j ^ 2 * (order s ξ ^ 2 * ‖z‖^2) := by
    simp only [derivSymbol,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
      mul_pow,sq_abs,one_pow,order]
    ring
  simp_rw [h]
  rw [← Finset.sum_mul,ht,one_mul]

theorem energy (hs : 0 < s) {u : Field n} {V : VectorField n} (hg : Gradient s u V) :
    Integrable (fun ξ => order s ξ^2 * ‖trans n u ξ‖^2) ∧
    ‖V‖^2 = ∫ ξ, order s ξ^2 * ‖trans n u ξ‖^2 := by
  let F := fun j ξ => ‖trans n (get j V) ξ‖^2
  have hi (j : Fin n) : Integrable (F j) := (Lp.memLp _).integrable_norm_pow (by norm_num)
  have he : (fun ξ => ∑ j, F j ξ) =ᵐ[volume] fun ξ => order s ξ^2 * ‖trans n u ξ‖^2 := by
    filter_upwards [ae_all_iff.mpr hg] with ξ hx
    simp only [F,hx,symbol_sq hs]
  refine ⟨(integrable_finsetSum _ (fun j _ => hi j)).congr he,?_⟩
  rw [vector_norm,← integral_congr_ae he,integral_finsetSum _ (fun j _ => hi j)]
  exact Finset.sum_congr rfl fun j _ =>
    (trans_sq (get j V)).symm.trans (sq_real _)

end NonLocalLib.Application.C9.Dirichlet
