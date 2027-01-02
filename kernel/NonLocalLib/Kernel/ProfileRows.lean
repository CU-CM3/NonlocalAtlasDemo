module

public import NonLocalLib.Kernel.ProfileProjection
public import NonLocalLib.Kernel.SquareLoad
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The integral part of a symmetric jump evolution

Keep the diagonal separate. The same argument covers the killing
rate one and the row-dependent rate of the restricted generator.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ProfileFlow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Semigroup Jump.Square Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {k : Jump.Rate X} {d : X → ℝ} {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

def spread (k : Jump.Rate X) (u : Lp ℝ 2 μ) (x : X) :=
  ∫ y, k.k x y * u y ∂μ

def Acts (k : Jump.Rate X) (d : X → ℝ) (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :=
  ∀ u, ∀ᵐ x ∂μ, A u x = spread k u x - d x * u x

theorem row_mem (k : Jump.Rate X) (x : X) : MemLp (k.k x) 2 μ :=
  MemLp.of_bound (k.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    k.cap (Eventually.of_forall (k.bound x))

theorem row_pair (k : Jump.Rate X) (u : Lp ℝ 2 μ) (x : X) :
    spread k u x = ⟪u,(row_mem k x).toLp _⟫ := by
  rw [spread,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(row_mem (μ:=μ) k x).coeFn_toLp] with y hy
  rw [Real.inner_apply,hy,mul_comm]

theorem row_estimate (k : Jump.Rate X) (u : Lp ℝ 2 μ) (x : X) :
    |spread k u x| ≤ SquareOrder.ceiling μ k * ‖u‖ := by
  have hi := row_mem (μ:=μ) k x
  have hv : ‖hi.toLp _‖ ≤ SquareOrder.ceiling μ k := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_const 2 μ k.cap,hi.coeFn_toLp] with y hy he
    rw [hy,he]
    exact (k.bound x y).trans (by simpa [Real.norm_eq_abs] using le_abs_self k.cap)
  rw [row_pair,real_inner_comm]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))

theorem pair_mem (k : Jump.Rate X) (u v : Lp ℝ 2 μ) :
    Integrable (fun p : X × X => k.k p.1 p.2 * u p.1 * v p.2) (μ.prod μ) := by
  have hi := ((memLp_one_iff_integrable.mp (in_one u)).mul_prod
    (memLp_one_iff_integrable.mp (in_one v))).bdd_mul k.measurable.aestronglyMeasurable
    (Eventually.of_forall fun p => k.bound p.1 p.2)
  exact hi.congr (Eventually.of_forall fun p => (mul_assoc _ _ _).symm)

theorem paired_spread (k : Jump.Rate X) (u v : Lp ℝ 2 μ) :
    Integrable (fun x => u x * spread k v x) μ ∧
    (∫ x, u x * spread k v x ∂μ) =
      ∫ p : X × X, k.k p.1 p.2 * u p.1 * v p.2 ∂μ.prod μ := by
  have he : (fun x => u x * spread k v x) =
      fun x => ∫ y, k.k x y * u x * v y ∂μ := by
    funext x
    rw [spread,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    ring
  rw [he]
  exact ⟨(pair_mem k u v).integral_prod_left,(integral_prod _ (pair_mem k u v)).symm⟩

theorem mixed_symmetry (hs : ∀ x y, k.k x y = k.k y x) (u v : Lp ℝ 2 μ) :
    (∫ x, u x * spread k v x ∂μ) = ∫ x, v x * spread k u x ∂μ := by
  rw [(paired_spread k u v).2,(paired_spread k v u).2,← integral_prod_swap]
  apply integral_congr_ae
  filter_upwards with p
  rw [Prod.fst_swap,Prod.snd_swap,hs]
  ring

theorem Acts.symm (h : Acts k d A) (hs : ∀ x y, k.k x y = k.k y x) : Symmetric A := by
  intro u v
  rw [L2.inner_def,L2.inner_def]
  apply sub_eq_zero.mp
  rw [← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  refine Eq.trans ?_ (show (∫ x, v x * spread k u x - u x * spread k v x ∂μ) = 0 by
    rw [integral_sub (paired_spread k v u).1 (paired_spread k u v).1,mixed_symmetry hs,sub_self])
  apply integral_congr_ae
  filter_upwards [h u,h v] with x hx hy
  rw [Real.inner_apply,Real.inner_apply,hx,hy]
  ring

end NonLocalLib.Kernel.ProfileFlow
