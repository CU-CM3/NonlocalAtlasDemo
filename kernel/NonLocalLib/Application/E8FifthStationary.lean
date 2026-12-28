module

public import NonLocalLib.Application.E8FifthLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E8 · Uniform convergence of Green potentials

Bonforte, Sire and Vázquez, journal version (2015), pp. 4–19.
Split each Green row at one common threshold. The excess is small
uniformly in the observation point, while the truncated part is
controlled by the L¹ difference. This argument does not require
relative boundary estimates or a Hölder exponent.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open scoped NNReal ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {G : X → X → ℝ} {u : ℝ → X → ℝ} {f g S T : X → ℝ}
    {m a b c h t τ K M B A δ ε p q r x y z : ℝ}

theorem Green.split (h : Green μ G K) (hM : 0 < M)
    (hf : Box f M) (hg : Box g M) (hle : g ≤ f) (x : X)
    (ht : (∫ y, max (G x y-B) 0 ∂μ) ≤ ε) :
    potential μ G f x - potential μ G g x ≤
      M*ε + B*((∫ y, f y ∂μ) - ∫ y, g y ∂μ) := by
  have hr : Integrable (fun y => max (G x y-B) 0) μ :=
    ((h.row x).sub (integrable_const B)).pos_part
  have hi : Integrable (fun y => M*max (G x y-B) 0 + B*(f y-g y)) μ :=
    (hr.const_mul _).add (((hf.integrable μ).sub (hg.integrable μ)).const_mul _)
  unfold potential
  rw [← integral_sub (h.pair hf x) (h.pair hg x)]
  apply le_trans (b:=∫ y, M*max (G x y-B) 0 + B*(f y-g y) ∂μ)
  · refine integral_mono ((h.pair hf x).sub (h.pair hg x)) hi ?_
    intro y
    have hs : f y - g y ≤ M := (sub_le_self _ (hg.val y).1).trans (hf.val y).2
    have hp := mul_le_mul (le_max_left (G x y-B) 0) hs
      (sub_nonneg.mpr (hle y)) (le_max_right _ _)
    change G x y*f y - G x y*g y ≤ M*max (G x y-B) 0 + B*(f y-g y)
    linarith only [hp]
  have hj : Integrable (fun y => B*(f y-g y)) μ :=
    ((hf.integrable μ).sub (hg.integrable μ)).const_mul _
  rw [integral_add (hr.const_mul _) hj,integral_const_mul,integral_const_mul,
    integral_sub (hf.integrable μ) (hg.integrable μ)]
  exact add_le_add_left (mul_le_mul_of_nonneg_left ht hM.le) _

theorem BoundedOrbit.green (h : BoundedOrbit m M u) (hM : 0 < M) (hk : Green μ G K) :
    TendstoUniformly (fun t => potential μ G (v m u t)) (potential μ G (profile m u))
      atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨B,hB,hx⟩ := hk.tight ((ε/2)/M) (by positivity)
  have hm := (h.mass μ).const_sub (∫ y, profile m u y ∂μ)
  rw [sub_self] at hm
  have hh := hm.eventually (gt_mem_nhds (by positivity : 0 < (ε/2)/B))
  filter_upwards [eventually_gt_atTop (0:ℝ),hh] with t ht he
  intro x
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr
    (hk.up (h.bound t ht) h.limit_box (h.up ht) x))]
  apply lt_of_le_of_lt (hk.split (B:=B) hM h.limit_box (h.bound t ht) (h.up ht) x (hx x))
  rw [mul_div_cancel₀ _ hM.ne']
  have hh' := (lt_div_iff₀ hB).mp he
  linarith only [hh']

def Steady (μ : Measure X) (G : X → X → ℝ) (m : ℝ) (S : X → ℝ) :=
  ∀ x, potential μ G S x = (m-1)*S x^m

theorem Equation.steady (h : Equation μ G m u) (hm : 1 < m) (hk : Green μ G K)
    (ho : ScaleOrder m u) : Steady μ G m (profile m u) := by
  have hb : BoundedOrbit m (limitHeight m K) u := ⟨ho,fun _ => h.bounded hm hk ho⟩
  have hstep : Tendsto (fun t : ℝ => step m*t) atTop atTop :=
    tendsto_id.const_mul_atTop (zero_lt_one.trans (step_gt hm))
  intro x
  have hg := (hb.green (limitHeight_pos hm hk.pos) hk).tendsto_at x
  have hlim := (hg.const_mul 2).sub (hg.comp hstep)
  have hv := ((hb.point x).rpow_const (p:=m) (Or.inr (zero_le_one.trans hm.le))).const_mul (m-1)
  have he : 2*potential μ G (profile m u) x - potential μ G (profile m u) x =
      potential μ G (profile m u) x := by ring
  rw [he] at hlim
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto hlim (hv.comp hstep)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (h.between hm ho ht x).2
  apply le_of_tendsto_of_tendsto hv hlim
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (h.between hm ho ht x).1

theorem Equation.strict (h : Equation μ G m u) (hm : 1 < m) (hk : Green μ G K)
    (ho : ScaleOrder m u) (hu : Active μ u) (x : X) :
    0 < profile m u x := by
  have hb : BoundedOrbit m (limitHeight m K) u := ⟨ho,fun _ => h.bounded hm hk ho⟩
  have hp := hk.strict hb.limit_box (hb.nonzero hu) x
  rw [h.steady hm hk ho x] at hp
  have hm₀ := zero_lt_one.trans hm
  apply ((hb.limit_box.val x).1).lt_of_ne
  intro hz
  rw [← hz, Real.zero_rpow hm₀.ne',mul_zero] at hp
  exact (lt_irrefl _ hp)

#print axioms Equation.steady
#print axioms Equation.strict

end NonLocalLib.Application.E8Fifth
