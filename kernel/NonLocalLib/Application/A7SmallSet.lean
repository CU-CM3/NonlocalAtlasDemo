module

public import NonLocalLib.Application.A7RateBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A7 · Testing the variational constant on a small set

Subtract the mean without changing any bond difference.
The centered indicator has an exact squared norm. A nonnegative
jump kernel bounds its energy by the outgoing mass of that set.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.A7.Sixth

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open Jump.Square Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

open Interaction.Scalar

theorem shift (u : Lp ℝ 2 μ) (k : X → X → ℝ) :
    dirichlet μ k (⇑(u-center u)) (⇑(u-center u)) =
      dirichlet μ k (⇑u) (⇑u) := by
  have h : ∀ᵐ x ∂μ, (u-center u : Lp ℝ 2 μ) x = u x - (∫ y, u y ∂μ) / μ.real univ := by
    filter_upwards [Lp.coeFn_sub u (center u),center_ae u] with x hx he
    rw [hx,Pi.sub_apply,he]
  unfold dirichlet
  congr 1
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with z hx hy
  simp only [density,hx,hy]
  ring

theorem indicator_norm (hm : μ.real univ ≠ 0) (u : Lp ℝ 2 μ)
    {S : Set X} (hS : MeasurableSet S) (hu : (⇑u) =ᵐ[μ] S.indicator (fun _ => (1:ℝ))) :
    ‖u-center u‖^2 = (1-μ.real S/μ.real univ)*μ.real S := by
  have he : (∫ y, u y ∂μ) = μ.real S := by
    rw [integral_congr_ae hu,integral_indicator hS,setIntegral_const,smul_eq_mul,mul_one]
  have hc := center_ae u
  rw [he] at hc
  let v := u-center u
  have hz := centered hm u u rfl
  change (∫ x, v x ∂μ) = 0 at hz
  have hv : ∀ᵐ x ∂μ, v x = u x - μ.real S/μ.real univ := by
    filter_upwards [Lp.coeFn_sub u (center u),hc] with x hx hy
    exact hx.trans (by rw [Pi.sub_apply,hy])
  change ‖v‖^2 = _
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  let p := μ.real S/μ.real univ
  have hi := memLp_one_iff_integrable.mp (in_one u)
  have hj := memLp_one_iff_integrable.mp (in_one v)
  calc
    _ = ∫ x, (1-p)*u x - p*v x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hu,hv] with x hx hy
      change v x = u x - p at hy
      rw [Real.inner_apply,hy,hx]
      by_cases h : x ∈ S <;> simp [h]
      ring
    _ = _ := by
      rw [integral_sub (hi.const_mul _) (hj.const_mul _),
        integral_const_mul,integral_const_mul,hz,he]
      simp [p]

theorem indicator_energy (k : Jump.Rate X) (hs : ∀ x y, k.k x y = k.k y x)
    (hn : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, 0 ≤ k.k x y)
    (u : Lp ℝ 2 μ) {S : Set X} (hS : MeasurableSet S)
    (hu : (⇑u) =ᵐ[μ] S.indicator (fun _ => (1:ℝ))) {a : ℝ}
    (ha : ∀ᵐ x ∂μ, x ∈ S → (∫ y, k.k x y ∂μ) ≤ a) :
    dirichlet μ k.k (⇑u) (⇑u) ≤ a*μ.real S := by
  obtain ⟨B,hB,_⟩ := square_action k k μ
  have hi := memLp_one_iff_integrable.mp (in_one u)
  have he : (∫ y, u y ∂μ) = μ.real S := by
    rw [integral_congr_ae hu,integral_indicator hS,setIntegral_const,smul_eq_mul,mul_one]
  rw [← negative_form k hs u (B u) (hB u),L2.inner_def,← integral_neg,
    ← he,← integral_const_mul]
  apply integral_mono_ae (L2.integrable_inner u (B u)).neg (hi.const_mul a)
  filter_upwards [hu,hn,ha,hB u] with x hx hp hr hBx
  simp only [Pi.neg_apply,Real.inner_apply,hx,hBx]
  by_cases h : x ∈ S
  · rw [indicator_of_mem h,one_mul,mul_one,← integral_neg]
    refine le_trans ?_ (hr h)
    have hm : Measurable (k.k x) := k.measurable.comp (measurable_const.prodMk measurable_id)
    have hk : Integrable (k.k x) μ :=
      (show MemLp (k.k x) 2 μ from MemLp.of_bound hm.aestronglyMeasurable k.cap
        (Eventually.of_forall (k.bound x))).integrable (by norm_num)
    have hv : Integrable (Jump.transfer k k (⇑u) x) μ :=
      (hi.bdd_mul hm.aestronglyMeasurable (Eventually.of_forall (k.bound x))).sub
        (hk.mul_const _)
    apply integral_mono_ae hv.neg hk
    filter_upwards [hu,hp] with y hy hy'
    simp only [Pi.neg_apply,Jump.transfer,hx,indicator_of_mem h,hy]
    by_cases hh : y ∈ S <;> simp [hh]
    linarith
  rw [indicator_of_notMem h,zero_mul,neg_zero,mul_zero]

#print axioms indicator_energy

end NonLocalLib.Application.A7.Sixth
