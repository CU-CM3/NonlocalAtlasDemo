module

public import NonLocalLib.Application.H4FifthSeriesContinuity
public import NonLocalLib.Application.H4FifthDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The absolute uniform expansion of Lf as continuous ℓ¹ data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real
namespace Modes
variable {D : Type*} [TopologicalSpace D] {x : D → V} {μ : ℕ → ℝ}
    {f : ℕ → D → ℝ} {u : D → ℝ}

/-- Write fₙ(z) for the coefficient times the n-th eigenfunction.
The last field is uniform convergence of the partial sums of |Lfₙ|,
without interchanging the supremum and the infinite sum. -/
structure Data (μ : ℕ → ℝ) (f : ℕ → D → ℝ) : Prop where
  gap : ∃ c > 0, ∀ n, c ≤ μ n
  continuous : ∀ n, Continuous (f n)
  absolute : ∃ A : D → ℝ, TendstoUniformly
    (fun k z => ∑ n ∈ Finset.range k, |-μ n * f n z|) A atTop

namespace Data

variable (h : Data μ f)
include h

theorem pos (n : ℕ) : 0 < μ n := by
  obtain ⟨c,hc,hμ⟩ := h.gap
  exact hc.trans_le (hμ n)

theorem nonneg (n : ℕ) : 0 ≤ μ n := (h.pos n).le

theorem absolute_sum (z : D) : Summable (fun n => |-μ n * f n z|) := by
  obtain ⟨A,hA⟩ := h.absolute
  exact ⟨A z,(hasSum_iff_tendsto_nat_of_nonneg (fun _ => abs_nonneg _) _).mpr
    (hA.tendsto_at z)⟩

theorem value_sum (z : D) : Summable (fun n => |f n z|) := by
  obtain ⟨c,hc,hμ⟩ := h.gap
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_ ((h.absolute_sum z).mul_left c⁻¹)
  intro n
  rw [abs_mul,abs_neg,abs_of_pos (h.pos n),← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _) (by rw [← div_eq_inv_mul,one_le_div hc]; exact hμ n)

def field (h : Data μ f) : D → V := packet (fun n z => -μ n * f n z) h.absolute_sum

def value (h : Data μ f) : D → V := packet f h.value_sum

theorem field_cont : Continuous h.field := by
  obtain ⟨A,hA⟩ := h.absolute
  have hc : Continuous A := hA.continuous
    (Eventually.frequently (Eventually.of_forall fun k =>
      continuous_finsetSum _ (fun n _ => (continuous_const.mul (h.continuous n)).abs)))
  have he (z : D) : ∑' n, |-μ n * f n z| = A z :=
    ((hasSum_iff_tendsto_nat_of_nonneg (fun n => abs_nonneg (-μ n * f n z)) _).mpr
      (hA.tendsto_at z)).tsum_eq
  exact packet_cont (fun n => continuous_const.mul (h.continuous n)) h.absolute_sum
    ((funext he).symm ▸ hc)

theorem value_cont : Continuous h.value := by
  obtain ⟨c,hc,hμ⟩ := h.gap
  have hm (n : ℕ) : |-c / μ n| ≤ 1 := by
    rw [abs_div,abs_neg,abs_of_pos hc,abs_of_pos (h.pos n),div_le_one (h.pos n)]
    exact hμ n
  have he : h.value = fun z => c⁻¹ • multiply (fun n => -c / μ n) hm (h.field z) := by
    funext z
    apply lp.ext
    funext n
    change f n z = c⁻¹ * (-c / μ n * (-μ n * f n z))
    have h₀ := h.pos n
    field_simp
  rw [he]
  exact ((multiply _ hm).continuous.comp h.field_cont).const_smul c⁻¹

theorem graph_at (z : D) : graph (heatFlow μ h.nonneg) (h.value z) (h.field z) :=
  (generator h.nonneg _ _).mpr fun _ => rfl

#print axioms graph_at

end Data
end Modes

end NonLocalLib.Application.H4.Fifth
