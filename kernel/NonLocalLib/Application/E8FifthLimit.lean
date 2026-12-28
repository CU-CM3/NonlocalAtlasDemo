module

public import NonLocalLib.Application.E8FifthOrbit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E8 · Constructing the limiting profile

Bonforte, Sire and Vázquez, journal version (2015), pp. 4–19.
The supremum over positive integer times is measurable. The
Green estimate gives an integrable majorant, and monotonicity
determines the same limit along all positive real times.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open scoped NNReal ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {G : X → X → ℝ} {u : ℝ → X → ℝ} {f g S T : X → ℝ}
    {m a b c h t τ K M B A δ ε p q r x y z : ℝ}

def profile (m : ℝ) (u : ℝ → X → ℝ) (x : X) :=
  ⨆ n : ℕ, v m u ((n:ℝ)+1) x

structure BoundedOrbit (m M : ℝ) (u : ℝ → X → ℝ) : Prop where
  order : ScaleOrder m u
  bound : ∀ t > 0, Box (v m u t) M

theorem BoundedOrbit.sup_bound (h : BoundedOrbit m M u) (x : X) :
    BddAbove (range (fun n : ℕ => v m u ((n:ℝ)+1) x)) := by
  refine ⟨M,?_⟩
  rintro _ ⟨n,rfl⟩
  exact ((h.bound _ (by positivity)).val x).2

theorem BoundedOrbit.up (h : BoundedOrbit m M u) (ht : 0 < t) (x : X) :
    v m u t x ≤ profile m u x := by
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact (h.order _ ((n:ℝ)+1) ht (by linarith only [hn]) x).trans
    (le_ciSup (h.sup_bound x) n)

theorem BoundedOrbit.limit_box (h : BoundedOrbit m M u) : Box (profile m u) M := by
  refine ⟨Measurable.iSup (fun n : ℕ => (h.bound ((n:ℝ)+1) (by positivity)).meas),
    fun x => ⟨((h.bound 1 one_pos).val _).1.trans (h.up one_pos _),?_⟩⟩
  exact ciSup_le (fun _ => ((h.bound _ (by positivity)).val x).2)

theorem BoundedOrbit.point (h : BoundedOrbit m M u) (x : X) :
    Tendsto (fun t => v m u t x) atTop (𝓝 (profile m u x)) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    have he : ∃ n : ℕ, c < v m u ((n:ℝ)+1) x := by
      by_contra! hh
      exact (not_le.mpr hc) (ciSup_le hh)
    obtain ⟨n,hn⟩ := he
    filter_upwards [eventually_ge_atTop ((n:ℝ)+1)] with t ht
    exact hn.trans_le (h.order _ _ (by positivity) ht _)
  intro c hc
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (h.up ht x).trans_lt hc

theorem BoundedOrbit.mass (h : BoundedOrbit m M u) (μ : Measure X) [IsFiniteMeasure μ] :
    Tendsto (fun t => ∫ x, v m u t x ∂μ) atTop (𝓝 (∫ x, profile m u x ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
    (integrable_const _) (Eventually.of_forall h.point)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (h.bound t ht).meas.aestronglyMeasurable
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact Eventually.of_forall (h.bound _ ht).norm

theorem BoundedOrbit.nonzero (h : BoundedOrbit m M u) (hu : Active μ u) :
    0 < ∫ x, profile m u x ∂μ := by
  obtain ⟨t,ht,hh⟩ := hu
  have hg := integral_mono ((h.bound _ ht).integrable μ)
    (h.limit_box.integrable μ) (h.up ht)
  apply lt_of_lt_of_le _ hg
  unfold v
  rw [integral_const_mul]
  exact mul_pos (Real.rpow_pos_of_pos ht _) hh

omit [IsFiniteMeasure μ] in
theorem Green.strict (h : Green μ G K) (hf : Box f M) (hm : 0 < ∫ x, f x ∂μ)
    (x : X) : 0 < potential μ G f x := by
  have hn : 0 ≤ (fun y => G x y * f y) := fun y => mul_nonneg (h.nonneg x y) (hf.val y).1
  have hp : 0 ≤ potential μ G f x := integral_nonneg hn
  refine hp.lt_of_ne ?_
  intro hz
  have hz' := (integral_eq_zero_iff_of_nonneg hn (h.pair hf x)).mp hz.symm
  have h₀ : f =ᵐ[μ] 0 := by
    filter_upwards [hz',h.positive x] with y hy hy'
    exact (mul_eq_zero.mp hy).resolve_left hy'.ne'
  exact hm.ne' ((integral_congr_ae h₀).trans (integral_zero _ _))

#print axioms BoundedOrbit.nonzero
#print axioms Green.strict

end NonLocalLib.Application.E8Fifth
