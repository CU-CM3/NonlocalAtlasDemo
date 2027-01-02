module

public import NonLocalLib.Kernel.WeightedDirection
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Continuity of the weighted unit field at noncollapsed states

The input is only square integrable. No positive lower bound on its
length is needed. From any approximating sequence extract almost
everywhere convergence, then use the square of the fixed weight as
an integrable majorant.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.WeightedDirection

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (q : Lp ℝ 2 μ) {Y : Lp E 2 μ}

theorem square_limit {u : ℕ → Lp E 2 μ}
    (hv : ∀ᵐ x ∂μ, Y x ≠ 0)
    (hu : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (Y x))) :
    Tendsto (fun n => vector q (u n)) atTop (𝓝 (vector q Y)) := by
  let w (n : ℕ) := vector q (u n) - vector q Y
  have hw (n : ℕ) : w n =ᵐ[μ] fun x => q x • unit (u n x) - q x • unit (Y x) := by
    filter_upwards [Lp.coeFn_sub (vector q (u n)) (vector q Y),
      vector_ae q (u n),vector_ae q Y] with x hx hy hz
    simp only [w,hx,Pi.sub_apply,hy,hz]
  have h (n : ℕ) : ∀ᵐ x ∂μ, ‖‖w n x‖^2‖ ≤ 4 * (q x)^2 := by
    filter_upwards [Lp.coeFn_sub (vector q (u n)) (vector q Y),
      vector_bound q (u n),vector_bound q Y] with x hx hy hz
    have he : ‖w n x‖ ≤ 2 * ‖q x‖ := by
      unfold w
      rw [hx,Pi.sub_apply,two_mul]
      exact (norm_sub_le ..).trans (add_le_add hy hz)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hg := pow_le_pow_left₀ (norm_nonneg _) he 2
    rwa [mul_pow,Real.norm_eq_abs,sq_abs,show (2:ℝ)^2 = 4 by norm_num] at hg
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => ‖w n x‖^2) atTop (𝓝 0) := by
    filter_upwards [hv,hu,ae_all_iff.mpr hw] with x hx hy hz
    have ht := ((unit_continuous hx).tendsto.comp hy).const_smul (q x)
    have he := ((ht.sub_const (q x • unit (Y x))).norm).pow 2
    simp only [Function.comp_apply,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow] at he
    simp_rw [hz]
    exact he
  have hd := tendsto_integral_of_dominated_convergence (μ:=μ) (F:=fun n x => ‖w n x‖^2)
    (f:=fun _ => (0:ℝ)) (fun x => 4 * (q x)^2)
    (fun n => (Lp.aestronglyMeasurable (w n)).norm.pow 2)
    ((Lp.memLp q).integrable_sq.const_mul 4) h hlim
  have hs (n : ℕ) : (∫ x, ‖w n x‖^2 ∂μ) = ‖w n‖^2 := by
    rw [← real_inner_self_eq_norm_sq (w n),L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  simp_rw [hs,integral_zero] at hd
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,w]
    using Real.continuous_sqrt.continuousAt.tendsto.comp hd

theorem vector_continuous (hv : ∀ᵐ x ∂μ, Y x ≠ 0) : ContinuousAt (vector q) Y := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨σ,_,he⟩ := (tendstoInMeasure_of_tendsto_Lp hns).exists_seq_tendsto_ae
  exact ⟨σ,square_limit q (u:=ns ∘ σ) hv he⟩

#print axioms square_limit
#print axioms vector_continuous

end NonLocalLib.Kernel.WeightedDirection
