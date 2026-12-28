module

public import NonLocalLib.Application.E8FifthUnique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E8 · Classifying all separated positive profiles

Bonforte, Sire and Vázquez, journal version (2015), pp. 4–19.
A separated solution is tested on arbitrary strictly positive
time intervals. Its singular time-zero trace is never substituted
as finite H* data.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open scoped NNReal ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {G : X → X → ℝ} {u : ℝ → X → ℝ} {f g S T : X → ℝ}
    {m a b c h t τ K M B A δ ε p q r x y z : ℝ}

omit [MeasurableSpace X] in
theorem scaled_separated (m : ℝ) (S : X → ℝ) (ht : 0 < t) :
    v m (separated m S) t = S := by
  funext x
  exact mul_div_cancel₀ _ (Real.rpow_pos_of_pos ht (exponent m)).ne'

omit [MeasurableSpace X] in
theorem separated_order (m : ℝ) (S : X → ℝ) : ScaleOrder m (separated m S) := by
  intro a b ha hab x
  rw [scaled_separated _ _ ha,scaled_separated _ _ (ha.trans_le hab)]

theorem separated_potential (μ : Measure X) (G : X → X → ℝ) (m : ℝ)
    (S : X → ℝ) (t : ℝ) (x : X) :
    potential μ G (separated m S t) x =
      potential μ G S x * (t^(exponent m))⁻¹ := by
  unfold potential separated
  rw [← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun _ => by simp only [div_eq_mul_inv,mul_assoc])

theorem PositiveProfile.solves (h : PositiveProfile μ G m S) (hm : 1 < m)
    (hk : Green μ G K) : Equation μ G m (separated m S) := by
  obtain ⟨M,hb⟩ := h.bound
  refine ⟨fun _ _ => hb.meas.div_const _,fun _ ht x => div_nonneg (h.pos x).le
    (Real.rpow_nonneg ht.le _),fun _ _ => (hb.integrable μ).div_const _,?_,?_,?_⟩
  · intro t _ x
    unfold separated
    simp_rw [← mul_div_assoc]
    exact (hk.pair hb x).div_const _
  · intro a b ha _ x
    exact clock_int hm ha b _
  intro a b ha hab x
  unfold separated
  rw [clock_integral hm ha hab (h.pos x).le]
  change _ = potential μ G (separated m S a) x - potential μ G (separated m S b) x
  rw [separated_potential,separated_potential,h.identity,mul_sub]

theorem Equation.classifies (h : Equation μ G m (separated m S)) (hm : 1 < m)
    (hk : Green μ G K) (hp : ∀ x, 0 < S x) : PositiveProfile μ G m S := by
  have ho := separated_order m S
  have hb := h.bounded hm hk ho one_pos
  rw [scaled_separated m S one_pos] at hb
  refine ⟨⟨_,hb⟩,hp,?_⟩
  intro x
  have hh := h.between hm ho one_pos x
  rw [scaled_separated m S one_pos,
    scaled_separated m S (one_pos.trans (step_lt hm one_pos))] at hh
  linarith only [hh.1,hh.2]

theorem Equation.profile_positive (h : Equation μ G m u) (hm : 1 < m) (hk : Green μ G K)
    (ho : ScaleOrder m u) (hu : Active μ u) : PositiveProfile μ G m (profile m u) := by
  have hb : BoundedOrbit m (limitHeight m K) u := ⟨ho,fun _ => h.bounded hm hk ho⟩
  exact ⟨⟨_,hb.limit_box⟩,h.strict hm hk ho hu,h.steady hm hk ho⟩

#print axioms PositiveProfile.solves
#print axioms Equation.classifies
#print axioms Equation.profile_positive

end NonLocalLib.Application.E8Fifth
