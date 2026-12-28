module

public import NonLocalLib.Application.H4FifthBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Testing a uniformly convergent deterministic heat kernel
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β a t : ℝ}
open Real Modes
namespace Unique
variable {D : Type*} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D] [CompactSpace D]
    {ν : Measure D} [IsFiniteMeasure ν]
    {B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)} {φ : ℕ → C(D,ℝ)}
    {u v d e : ℝ × D → ℝ} {β t : ℝ} {μ : ℕ → ℝ} {f : ℕ → D → ℝ}
variable {g : C(D,ℝ)}

theorem limit_integral {k : C(D,ℝ)} {F : ℕ → D → ℝ} (hF : ∀ n, Continuous (F n))
    (hc : TendstoUniformly F k atTop) :
    Tendsto (fun N => ∫ z, F N z * g z ∂ν) atTop (𝓝 (∫ z, k z * g z ∂ν)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1+‖k‖)*‖g‖)
    (Eventually.of_forall fun N => ((hF N).mul g.continuous).aestronglyMeasurable)
    ?_ (integrable_const _) (Eventually.of_forall fun z => (hc.tendsto_at z).mul_const (g z))
  filter_upwards [Metric.tendstoUniformly_iff.mp hc 1 zero_lt_one] with N hN
  filter_upwards with z
  rw [norm_mul]
  have he : ‖F N z - k z‖ < 1 := by
    simpa only [← dist_eq_norm,dist_comm] using hN z
  exact mul_le_mul ((norm_le_norm_sub_add (F N z) (k z)).trans
    (add_le_add he.le (k.norm_coe_le_norm z))) (g.norm_coe_le_norm z)
    (norm_nonneg _) (by positivity)

theorem kernel_integral {g k : C(D,ℝ)} {c : ℕ → ℝ}
    (b : Represents B φ) (he : TendstoUniformly
      (fun N z => ∑ n ∈ Finset.range N, c n * φ n z) k atTop) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, c n * coefficient B n g)
      atTop (𝓝 (∫ z, k z * g z ∂ν)) := by
  have hi : ∀ n, Integrable (fun z => c n * φ n z * g z) ν := fun n =>
    ((continuous_const.mul (φ n).continuous).mul g.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := limit_integral (ν:=ν) (g:=g)
    (fun N => continuous_finsetSum _ (fun n _ => continuous_const.mul (φ n).continuous)) he
  refine h.congr' (Eventually.of_forall fun N => ?_)
  simp only [Finset.sum_mul,Pi.mul_apply]
  rw [integral_finsetSum _ (fun n _ => hi n)]
  exact Finset.sum_congr rfl fun n _ => by
    simp_rw [mul_assoc,integral_const_mul,b.integral n]

#print axioms kernel_integral

end Unique

end NonLocalLib.Application.H4.Fifth
