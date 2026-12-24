module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong convergence of uniformly bounded complex multipliers

The estimate works for moving input data. This is used twice in a
second-order form with a fixed bounded coefficient between derivatives.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace NonLocalLib.Kernel.L2Multiplier

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {M N : ℝ} {m n : X → ℂ}

abbrev Space (μ : Measure X) := Lp ℂ 2 μ

/-- An explicit bound for the multiplier, independent of the measure. -/
structure Bound (M : ℝ) (m : X → ℂ) : Prop where
  nonneg : 0 ≤ M
  measurable : Measurable m
  le : ∀ x, ‖m x‖ ≤ M

theorem Bound.product (h : Bound M m) (u : Space μ) :
    MemLp (fun x => m x * u x) 2 μ := by
  refine ((Lp.memLp u).norm.const_mul M).mono'
    (h.measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) ?_
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (h.le x) (norm_nonneg _)

def Bound.linear (h : Bound M m) (μ : Measure X) : Space μ →ₗ[ℂ] Space μ where
  toFun u := (h.product u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(h.product (u + v)).coeFn_toLp, Lp.coeFn_add u v,
      Lp.coeFn_add ((h.product u).toLp _) ((h.product v).toLp _),
      (h.product u).coeFn_toLp, (h.product v).coeFn_toLp] with x ha hb hc hd he
    simp only [Pi.add_apply] at ha hb hc hd he
    rw [ha, hb, hc, hd, he, mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(h.product (c • u)).coeFn_toLp, Lp.coeFn_smul c u,
      Lp.coeFn_smul c ((h.product u).toLp _), (h.product u).coeFn_toLp] with x ha hb hc hd
    simp only [Pi.smul_apply, smul_eq_mul] at ha hb hc hd
    change ((h.product (c • u)).toLp _) x = (c • (h.product u).toLp _) x
    rw [ha, hb, hc, hd, mul_left_comm]

theorem Bound.linear_bound (h : Bound M m) (u : Space μ) :
    ‖h.linear μ u‖ ≤ M * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(h.product u).coeFn_toLp] with x hx
  change ‖((h.product u).toLp _) x‖ ≤ _
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (h.le x) (norm_nonneg _)

/-- For families specified only near a limit, use the zero operator
outside the range where the indicated bound is valid. -/
def op (μ : Measure X) (M : ℝ) (m : X → ℂ) : Space μ →L[ℂ] Space μ := by
  classical
  exact if h : Bound M m then (h.linear μ).mkContinuous M h.linear_bound else 0

theorem Bound.apply_ae (h : Bound M m) (u : Space μ) :
    ⇑(op μ M m u) =ᵐ[μ] fun x => m x * u x := by
  rw [op, dite_eq_left h]
  exact (h.product u).coeFn_toLp

theorem Bound.op_norm (h : Bound M m) (μ : Measure X) : ‖op μ M m‖ ≤ M := by
  rw [op, dite_eq_left h]
  exact (h.linear μ).mkContinuous_norm_le h.nonneg h.linear_bound

/-- A pair of bounded Fourier multipliers commutes on equivalence classes. -/
theorem commute (hm : Bound M m) (hn : Bound N n) (u : Space μ) :
    op μ M m (op μ N n u) = op μ N n (op μ M m u) := by
  apply Lp.ext
  filter_upwards [hm.apply_ae (op μ N n u), hn.apply_ae (op μ M m u),
    hm.apply_ae u, hn.apply_ae u] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, mul_left_comm]

theorem norm_sq_error (hm : Bound M m) (hn : Bound N n) (u : Space μ) :
    ‖op μ M m u - op μ N n u‖ ^ 2 = ∫ x, ‖(m x - n x) * u x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (op μ M m u) (op μ N n u), hm.apply_ae u, hn.apply_ae u]
    with x hs h₁ h₂
  rw [real_inner_self_eq_norm_sq, hs, Pi.sub_apply, h₁, h₂, sub_mul]

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {a : ι → X → ℂ}

/-- Dominated convergence holds for each L² input, without a uniform
convergence requirement on the symbols. -/
theorem strong (ha : ∀ᶠ j in l, Bound M (a j)) (hn : Bound N n)
    (ht : ∀ x, Tendsto (fun j => a j x) l (𝓝 (n x))) (u : Space μ) :
    Tendsto (fun j => op μ M (a j) u) l (𝓝 (op μ N n u)) := by
  let F := fun j x => ‖(a j x - n x) * u x‖ ^ 2
  have hb : Integrable (fun x => ((M + N) * ‖u x‖) ^ 2) μ :=
    ((Lp.memLp u).norm.const_mul (M + N)).integrable_sq
  have hs : Tendsto (fun j => ∫ x, F j x ∂μ) l (𝓝 (∫ _x, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hb ?_
    · filter_upwards [ha] with j hj
      have hm := ((hj.measurable.sub hn.measurable).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable u)).norm
      simp only [F, sq]
      exact hm.mul hm
    · filter_upwards [ha] with j hj
      filter_upwards with x
      unfold F
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
        ((norm_sub_le _ _).trans (add_le_add (hj.le x) (hn.le x))) (norm_nonneg _)) _
    · filter_upwards with x
      simpa [F] using ((((ht x).sub (tendsto_const_nhds (x := n x))).mul_const (u x)).norm.pow 2)
  rw [integral_zero] at hs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (show Tendsto (fun j => Real.sqrt (∫ x, F j x ∂μ)) l (𝓝 0) by
    simpa using hs.sqrt).congr' ?_
  filter_upwards [ha] with j hj
  change Real.sqrt (∫ x, ‖(a j x - n x) * u x‖ ^ 2 ∂μ) = _
  rw [← norm_sq_error hj hn, Real.sqrt_sq (norm_nonneg _)]

/-- A single estimate also allows the argument to vary strongly. -/
theorem moving (ha : ∀ᶠ j in l, Bound M (a j)) (hn : Bound N n)
    (ht : ∀ x, Tendsto (fun j => a j x) l (𝓝 (n x)))
    {v : ι → Space μ} {u : Space μ} (hv : Tendsto v l (𝓝 u)) :
    Tendsto (fun j => op μ M (a j) (v j)) l (𝓝 (op μ N n u)) := by
  have hz : Tendsto (fun j => op μ M (a j) (v j - u)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun j => M * ‖v j - u‖)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [ha] with j hj
      exact (op μ M (a j)).le_of_opNorm_le (hj.op_norm μ) _
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hv).const_mul M
  simpa only [map_sub, sub_add_cancel, zero_add] using hz.add (strong ha hn ht u)

end NonLocalLib.Kernel.L2Multiplier
