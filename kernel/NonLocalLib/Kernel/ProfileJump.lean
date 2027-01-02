module

public import NonLocalLib.Kernel.ProfileProjection
public import NonLocalLib.Kernel.SquareLoad
public import NonLocalLib.Kernel.ProfileGenerator
public import NonLocalLib.Kernel.ProfileDiagonal
public import NonLocalLib.Kernel.ProfileLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The diagonal and generator of restricted interactions
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ProfileFlow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Semigroup Jump.Square Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {k : Jump.Rate X} {d : X → ℝ} {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

variable {q : Lp ℝ 2 μ} {u : ℝ → Lp ℝ 2 μ} {b : ℝ}

theorem degree_loss (k : Jump.Rate X) (b : ℝ)
    (hd : ∀ᵐ x ∂μ, d x = ∫ y, k.k x y ∂μ) :
    Loss μ (fun x => d x-b) := by
  have hi : Integrable (Function.uncurry k.k) (μ.prod μ) :=
    (integrable_const k.cap).mono' k.measurable.aestronglyMeasurable
      (Eventually.of_forall fun p => k.bound p.1 p.2)
  have hm : AEMeasurable d μ := hi.integral_prod_left.aemeasurable.congr (hd.mono fun _ hx => hx.symm)
  let v := Lp.const 2 μ (1:ℝ)
  refine ⟨hm.sub_const b,SquareOrder.ceiling μ k*‖v‖ + |b|,
    add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (abs_nonneg _),?_⟩
  filter_upwards [hd] with x hx
  apply (abs_sub _ _).trans
  have he : d x = spread k v x := by
    rw [hx,spread]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 μ (1:ℝ)] with y hy
    unfold v
    rw [hy,Function.const_apply,mul_one]
  rw [he]
  exact add_le_add_left (row_estimate k v _) _

theorem jump_acts (k : Jump.Rate X)
    (hd : ∀ᵐ x ∂μ, d x = ∫ y, k.k x y ∂μ)
    (hA : ∀ u, ∀ᵐ x ∂μ, A u x = ∫ y, Jump.transfer k k (⇑u) x y ∂μ) :
    Acts k d A := by
  intro u
  filter_upwards [hd,hA u] with x hx hy
  have hi : Integrable (k.k x) μ := (row_mem k x).integrable (by norm_num)
  have hj : Integrable (fun y => k.k x y * u y) μ := (row_mem k x).integrable_mul (Lp.memLp u)
  rw [hy,hx,spread,← integral_mul_const,← integral_sub hj (hi.mul_const _)]
  rfl

omit [IsFiniteMeasure μ] in
theorem mode_equiv (h : Acts k d A) (b : ℝ) (q : Lp ℝ 2 μ) :
    shift A b q = 0 ↔ ∀ᵐ x ∂μ, (d x-b)*q x = spread k q x := by
  refine ⟨fun he => (h.shifted b).mode he,fun he => ?_⟩
  apply Lp.ext
  filter_upwards [(h.shifted b) q,he,Lp.coeFn_zero ℝ 2 μ] with x hx hy hz
  rw [hx,hy,hz,Pi.zero_apply,sub_self]

end NonLocalLib.Kernel.ProfileFlow
