module

public import NonLocalLib.Application.E8FifthCanonical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E8 · The separated solution in energy variables

Bonforte, Sire and Vázquez, journal version (2015), pp. 4–19.
Use (27) on the bounded stationary profile, then scale its H
representative along each positive-time segment. The singular
separated orbit has no finite datum at time zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open scoped NNReal ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G : X → X → ℝ} {u : ℝ → X → ℝ} {f g S T : X → ℝ}
    {m a b c h t τ K M B A δ ε p q r x y z : ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℝ} {W V : ℝ → X → ℝ}

variable {E : Energy μ H}

def InverseOnBounded (E : Energy μ H) (G : X → X → ℝ) : Prop :=
  ∀ (f : X → ℝ) (M : ℝ), Box f M → ∃ z, Source E z f ∧
    E.value z =ᵐ[μ] potential μ G f

theorem Source.scale {z : H} (h : Source E z f) (d : ℝ) :
    Source E (d • z) (fun x => d*f x) := by
  refine ⟨h.int.const_mul _,?_⟩
  intro w hw
  simp_rw [mul_assoc d]
  rw [integral_const_mul,h.test w hw,real_inner_smul_left]

def velocity (m a b r : ℝ) :=
  (-exponent m)*(b-a)*(a+(b-a)*r)^(-exponent m-1)

theorem times_pos (ha : 0 < a) (hb : a < b) (hr : r ∈ Icc (0:ℝ) 1) :
    0 < a+(b-a)*r := add_pos_of_pos_of_nonneg ha (mul_nonneg (sub_nonneg.mpr hb.le) hr.1)

theorem velocity_int (ha : 0 < a) (hb : a < b) (m : ℝ) :
    Integrable (velocity m a b) unitTime := by
  have hc : ContinuousOn (velocity m a b) (Icc (0:ℝ) 1) :=
    continuousOn_const.mul ((by fun_prop :
      ContinuousOn (fun r => a+(b-a)*r) (Icc (0:ℝ) 1)).rpow_const
        (fun _ hr => Or.inl (times_pos ha hb hr).ne'))
  exact hc.integrableOn_Icc

theorem ray_ac (ha : 0 < a) (hb : a < b) (m x : ℝ) :
    AbsolutelyContinuousOnInterval
      (fun r => x/(a+(b-a)*r)^(exponent m)) 0 1 := by
  apply ContDiffOn.absolutelyContinuousOnInterval
  rw [uIcc_of_le zero_le_one]
  have hc : ContDiffOn ℝ 1 (fun r => a+(b-a)*r) (Icc (0:ℝ) 1) := by fun_prop
  exact contDiffOn_const.div (hc.rpow_const_of_ne (fun _ hr => (times_pos ha hb hr).ne'))
    (fun _ hr => (Real.rpow_pos_of_pos (times_pos ha hb hr) _).ne')

theorem ray_derivative (ha : 0 < a) (hb : a < b) (hr : r ∈ Icc (0:ℝ) 1) (m x : ℝ) :
    HasDerivAt (fun r => x/(a+(b-a)*r)^(exponent m)) (velocity m a b r * x) r := by
  have h := times_pos ha hb hr
  have hd := ((((hasDerivAt_id' r).const_mul (b-a)).const_add a).rpow_const
    (p:= -exponent m) (Or.inl h.ne')).const_mul x
  unfold velocity
  rw [show -exponent m*(b-a)*(a+(b-a)*r)^(-exponent m-1)*x =
    x*((b-a)*1*(-exponent m)*(a+(b-a)*r)^(-exponent m-1)) by ring]
  apply hd.congr_of_eventuallyEq
  have hc : Continuous (fun s => a+(b-a)*s) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with s hs
  simp only [Real.rpow_neg (show 0 < a+(b-a)*s from hs).le,div_eq_mul_inv]

theorem velocity_rhs (hm : 1 < m) (ha : 0 < a) (hb : a < b)
    (hr : r ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) :
    velocity m a b r * ((m-1)*x^m) =
      -(b-a)*(x/(a+(b-a)*r)^(exponent m))^m := by
  rw [clock_power hm (times_pos ha hb hr) hx,velocity]
  have he : exponent m*(m-1) = 1 := inv_mul_cancel₀ (sub_pos.mpr hm).ne'
  linarith only [congrArg (fun c => c*(b-a)*x^m*(a+(b-a)*r)^(-exponent m-1)) he]

theorem PositiveProfile.lift [IsFiniteMeasure μ] (h : PositiveProfile μ G m S)
    (hm : 1 < m) (hk : Green μ G K) (hi : InverseOnBounded E G) :
    Strong E G m (separated m S) := by
  have hq := h.solves hm hk
  obtain ⟨M,hs⟩ := h.bound
  obtain ⟨z,hz,hz'⟩ := hi _ _ hs
  refine ⟨hq.meas,hq.int,Eventually.of_forall (fun x => ?_),?_⟩
  · refine ⟨fun _ ht => hq.pos _ ht x,?_,fun _ ht => hq.row _ ht x,
      fun _ _ ha hb => hq.balance _ _ ha hb x⟩
    have hc : ContinuousOn (fun t : ℝ => t^(exponent m)) (Ioi 0) :=
      continuousOn_id.rpow_const (fun t ht => Or.inl (show 0 < t from ht).ne')
    exact continuousOn_const.div hc (fun t ht =>
      (Real.rpow_pos_of_pos (show 0 < t from ht) _).ne')
  intro a b ha hb
  refine ⟨fun r x => velocity m a b r*S x,?_,?_,(velocity_int ha hb m).mul_prod
    (hs.integrable μ),?_,?_⟩
  · exact (hs.meas.comp measurable_snd).div ((measurable_const.add
      (measurable_fst.const_mul (b-a))).pow_const _)
  · intro r hr x
    exact hq.pos _ (times_pos ha hb hr) x
  · apply Eventually.of_forall
    intro x
    refine ⟨ray_ac ha hb m (S x),?_⟩
    exact (ae_restrict_mem measurableSet_Icc).mono fun _ hr => ray_derivative ha hb hr m (S x)
  filter_upwards [show ∀ᵐ r ∂unitTime, r ∈ Icc (0:ℝ) 1 from
    ae_restrict_mem measurableSet_Icc] with r hr
  refine ⟨velocity m a b r • z,hz.scale _,?_⟩
  filter_upwards [E.smul (velocity m a b r) z,hz'] with x hx hy
  rw [hx,hy,h.identity]
  exact velocity_rhs hm ha hb hr (h.pos _).le

#print axioms PositiveProfile.lift

end NonLocalLib.Application.E8Fifth
