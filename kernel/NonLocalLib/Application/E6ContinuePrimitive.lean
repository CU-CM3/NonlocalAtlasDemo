module

public import NonLocalLib.Application.E6ContinueVelocity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · An absolutely continuous representative of the signed power

The velocity is obtained in the full product space, not by choosing
versions independently along a sequence of times. The primitive is
jointly measurable and agrees with the original L¹ evolution at each
fixed time after applying the inverse signed power.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m a h k t : ℝ} {J : Resolver μ} {T : Flow (bounded μ)}

variable {U : ℝ → Lp ℝ 1 μ} {G : ℝ → Energy κ} {B b : ℝ}

def primitive (a : ℝ) (Z : X → ℝ) (V : X × ℝ → ℝ) (z : X × ℝ) :=
  Z z.1 + ∫ r in a..z.2, V (z.1,r)

theorem primitive_meas {Z : X → ℝ} {V : X × ℝ → ℝ} (hz : Measurable Z)
    (hv : Measurable V) (a : ℝ) : Measurable (primitive a Z V) := by
  let W := fun y : (X × ℝ) × ℝ => V (y.1.1,y.2)
  let A : Set ((X × ℝ) × ℝ) := {y | a < y.2 ∧ y.2 ≤ y.1.2}
  let C : Set ((X × ℝ) × ℝ) := {y | y.1.2 < y.2 ∧ y.2 ≤ a}
  have hm : Measurable W := hv.comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
  have hC : MeasurableSet C :=
    (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hv' (S : Set ((X × ℝ) × ℝ)) (hS : MeasurableSet S) :
      Measurable (fun z => ∫ r : ℝ, S.indicator W (z,r)) :=
    (hm.indicator hS).stronglyMeasurable.integral_prod_right'.measurable
  have eq : primitive a Z V = fun z => Z z.1 +
      ((∫ r : ℝ, A.indicator W (z,r)) - (∫ r : ℝ, C.indicator W (z,r))) := by
    funext z
    have h₁ : (fun r => A.indicator W (z,r)) =
        (Ioc a z.2).indicator (fun r => V (z.1,r)) := by
      funext r
      simp only [A,W,indicator_apply,mem_ofPred,mem_Ioc]
    have h₂ : (fun r => C.indicator W (z,r)) =
        (Ioc z.2 a).indicator (fun r => V (z.1,r)) := by
      funext r
      simp only [C,W,indicator_apply,mem_ofPred,mem_Ioc]
    rw [h₁,h₂,integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioc]
    rfl
  rw [eq]
  exact (hz.comp measurable_fst).add ((hv' A hA).sub (hv' C hC))

theorem primitive_ac [SFinite μ] (V : Velocity μ) (Z : X → ℝ) (a b : ℝ) :
    ∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (fun r => primitive a Z V (x,r)) a b ∧
      ∀ᵐ r : ℝ, r ∈ uIcc a b →
        HasDerivAt (fun t => primitive a Z V (x,t)) (V (x,r)) r := by
  have hi := (Lp.memLp V).integrable_sq.prod_right_ae
  filter_upwards [hi] with x hx
  have hm : MemLp (fun r => V (x,r)) 2 volume :=
    (memLp_two_iff_integrable_sq
      ((Lp.stronglyMeasurable V).measurable.comp measurable_prodMk_left).aestronglyMeasurable).mpr hx
  have h : IntervalIntegrable (fun r => V (x,r)) volume a b :=
    intervalIntegrable_iff.mpr (int_small hm measure_Ioc_lt_top)
  have hZ : AbsolutelyContinuousOnInterval (fun _ => Z x) a b :=
    (show ContDiff ℝ 1 (fun _ : ℝ => Z x) from contDiff_const).contDiffOn.absolutelyContinuousOnInterval
  refine ⟨hZ.add (h.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc),?_⟩
  filter_upwards [h.ae_hasDerivAt_integral] with r hr hr'
  exact (hr hr' a left_mem_uIcc).const_add (Z x)

theorem Strip.bounded (h : Strip μ κ m a U G B) {s : ℝ} (hs : a ≤ s) :
    U s ∈ ContractiveExtension.bounded μ := by
  apply memLp_top_of_bound (Lp.stronglyMeasurable _).aestronglyMeasurable B
  simpa only [Cap,Real.norm_eq_abs] using h.cap s hs

theorem Strip.control (h : Strip μ κ m a U G B) (hm : 0 < m) :
    Control μ a (fun s => zed m (U s)) (fun s => constant m * ‖G s‖^2) := by
  refine ⟨fun _ _ => mul_nonneg (constant_pos _).le (sq_nonneg _),
    fun _ _ => zed_meas hm _,fun s hs => zed_sq hm ⟨U s,h.bounded hs⟩,?_⟩
  intro s hs r hr
  rw [← mul_sub,← mul_assoc]
  exact h.change s hs r hr

def recover (p : ℝ) (Z : X × ℝ → ℝ) (z : X × ℝ) := pressure p⁻¹ (Z z)

theorem recover_eq (hp : 0 < m) (r : ℝ) : pressure m⁻¹ (pressure m r) = r := by
  rw [E6Dissipation.iterate_power hp (inv_pos.mpr hp),mul_inv_cancel₀ hp.ne',E6Mild.identity]

theorem Strip.primitive [SigmaFinite μ] (h : Strip μ κ m a U G B) (hm : 0 < m) :
    ∃ V : Velocity μ, ‖V‖^2 ≤ constant m * ‖G a‖^2 ∧
      ∀ t ≥ a, ∀ᵐ x ∂μ, E6Continue.primitive a (zed m (U a)) V (x,t) = zed m (U t) x := by
  obtain ⟨V,hV,he⟩ := power_velocity (h.control hm)
  refine ⟨V,hV,?_⟩
  intro t ht
  filter_upwards [he t ht] with x hx
  simp only [E6Continue.primitive,intervalIntegral.integral_of_le ht,hx,add_sub_cancel]

#print axioms Strip.primitive

end NonLocalLib.Application.E6Continue
