module

public import NonLocalLib.Kernel.SquareDamping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A jump operator as load and scalar damping

The essential bound is uniform over all starting points, even
though each L² representative is defined only almost everywhere.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SquareOrder

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable [IsFiniteMeasure μ] (k : Jump.Rate X)

def ceiling (μ : Measure X) [IsFiniteMeasure μ] (k : Jump.Rate X) :=
  ‖Lp.const 2 μ k.cap‖

theorem row_bound (u : Lp ℝ 2 μ) (x : X) :
    |(∫ y, Jump.transfer k k (⇑u) x y ∂μ) + (∫ y, k.k x y ∂μ)*u x| ≤ ceiling μ k*‖u‖ := by
  have hm : Measurable (k.k x) := k.measurable.comp (measurable_const.prodMk measurable_id)
  have hi : MemLp (k.k x) 2 μ := MemLp.of_bound hm.aestronglyMeasurable k.cap
    (Eventually.of_forall (k.bound x))
  let v := hi.toLp _
  have he : (⇑v) =ᵐ[μ] k.k x := hi.coeFn_toLp
  have hv : ‖v‖ ≤ ceiling μ k := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_const 2 μ k.cap,he] with y hy hv
    rw [hv,hy]
    exact (k.bound x y).trans (by simpa [Real.norm_eq_abs] using le_abs_self k.cap)
  have hj : Integrable (fun y => k.k x y * u y) μ := hi.integrable_mul (Lp.memLp u)
  have hh : Integrable (k.k x) μ := hi.integrable (by norm_num)
  have hp : (∫ y, k.k x y * u y ∂μ) = ⟪v,u⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he] with y hy
    rw [Real.inner_apply,hy]
  unfold Jump.transfer
  rw [integral_sub hj (hh.mul_const _),integral_mul_const,sub_add_cancel,hp,← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))

theorem jump_bound {a b d t : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d) (hab : b ≤ a)
    (ha : ∀ᵐ x ∂μ, 0 ≤ (∫ y, k.k x y ∂μ) ∧ a ≤ (∫ y, k.k x y ∂μ))
    (B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hB : ∀ u, ∀ᵐ x ∂μ, B u x = ∫ y, Jump.transfer k k (⇑u) x y ∂μ)
    (w : ℝ → Lp ℝ 2 μ) (hw : ∀ s, HasDerivAt w (B (w s)) s)
    (h0 : ∀ᵐ x ∂μ, |w 0 x| ≤ d)
    (h₂ : ∀ s, 0 ≤ s → ‖w s‖ ≤ exp (-b*s)*‖w 0‖) :
    let c := ceiling μ k * ‖w 0‖
    ∀ᵐ x ∂μ, |w t x| ≤ (d+c*t)*exp (-b*t) ∧
      ∀ δ : ℝ, 0 < δ → b+δ ≤ a → |w t x| ≤ (d+c/δ)*exp (-b*t) := by
  have hc : 0 ≤ ceiling μ k := norm_nonneg _
  apply two_rates ht (mul_nonneg hc (norm_nonneg _)) hd hab hw h0
  intro s hs
  filter_upwards [ha,hB (w s)] with x hx hv
  refine ⟨_,hx.1,hx.2,?_⟩
  rw [hv]
  refine (row_bound k (w s) x).trans ?_
  exact (mul_le_mul_of_nonneg_left (h₂ s hs.1.le) hc).trans_eq (by ring)

#print axioms jump_bound

end NonLocalLib.Kernel.SquareOrder
