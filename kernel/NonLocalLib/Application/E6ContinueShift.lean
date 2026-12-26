module

public import NonLocalLib.Application.E6ContinueTestSign
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Time translations in the gradient Hilbert space

For a locally square-integrable pressure gradient we will first restrict
to a finite slab and extend by zero. The mean squared deviation from
the terminal slice, integrated in time and averaged over a shrinking
backward interval, tends to zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Entropy

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {a b t s h δ : ℝ}

def shift (G : Lp Y 2 (volume : Measure ℝ)) (s : ℝ) :=
  Lp.compMeasurePreserving (fun t => t-s) (measurePreserving_sub_right volume s) G

omit [InnerProductSpace ℝ Y] in
theorem shift_continuous (G : Lp Y 2 (volume : Measure ℝ)) : Continuous (shift G) := by
  let q : C(ℝ × ℝ,ℝ) := ⟨fun t => t.2-t.1,continuous_snd.sub continuous_fst⟩
  have hh : Continuous q.curry := q.curry.continuous
  exact (continuous_const (y := G)).compMeasurePreservingLp hh
    (fun s => measurePreserving_sub_right volume s) ENNReal.ofNat_ne_top

omit [InnerProductSpace ℝ Y] in
theorem shift_eq (G : Lp Y 2 (volume : Measure ℝ)) (s : ℝ) :
    ∀ᵐ t : ℝ, shift G s t = G (t-s) :=
  Lp.coeFn_compMeasurePreserving G _

theorem shift_bound (G : Lp Y 2 (volume : Measure ℝ)) (s : ℝ) :
    Integrable (fun t => ‖G (t-s)-G t‖^2) volume ∧
      (∫ t, ‖G (t-s)-G t‖^2) = ‖shift G s-G‖^2 := by
  let W := shift G s-G
  have he : (fun t => ⟪W t,W t⟫) =ᵐ[volume] (fun t => ‖G (t-s)-G t‖^2) := by
    filter_upwards [shift_eq G s,Lp.coeFn_sub (shift G s) G] with t h h'
    rw [real_inner_self_eq_norm_sq,show W t = _ from h',Pi.sub_apply,h]
  refine ⟨(L2.integrable_inner W W).congr he,(integral_congr_ae he.symm).trans ?_⟩
  rw [← L2.inner_def,real_inner_self_eq_norm_sq]

def error (G : Lp Y 2 (volume : Measure ℝ)) (h t : ℝ) :=
  ∫ s in Ioc (0:ℝ) h, ‖G (t-s)-G t‖^2

theorem error_control (G : Lp Y 2 (volume : Measure ℝ)) (hh : 0 < h)
    (a b : ℝ) : IntegrableOn (error G h) (Ioc a b) volume ∧
      (∫ t in Ioc a b, error G h t) ≤ ∫ s in Ioc (0:ℝ) h, ‖shift G s-G‖^2 := by
  let F := fun z : ℝ × ℝ => ‖G (z.2-z.1)-G z.2‖^2
  let ν := (volume : Measure ℝ).restrict (Ioc 0 h)
  have hm : StronglyMeasurable F :=
    ((((Lp.stronglyMeasurable G).comp_measurable (measurable_snd.sub measurable_fst)).sub
      ((Lp.stronglyMeasurable G).comp_measurable measurable_snd)).norm.measurable.pow_const (2:ℕ)).stronglyMeasurable
  have he (s : ℝ) : (∫ t, F (s,t)) = ‖shift G s-G‖^2 := (shift_bound G s).2
  have hi : Integrable F (ν.prod volume) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun _ => (shift_bound G _).1,?_⟩
    have hc : Continuous (fun s => ‖shift G s-G‖^2) :=
      ((shift_continuous G).sub continuous_const).norm.pow 2
    have h₀ : Integrable (fun s => ‖shift G s-G‖^2) ν :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).mp (hc.intervalIntegrable _ _)
    apply h₀.congr
    refine Eventually.of_forall fun s => ?_
    simp only
    rw [← he]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => (Real.norm_of_nonneg (show 0 ≤ F (s,t) from sq_nonneg _)).symm
  have he' : Integrable (error G h) volume := hi.integral_prod_right
  refine ⟨he'.integrableOn,?_⟩
  have hn (t : ℝ) : 0 ≤ error G h t := integral_nonneg fun _ => sq_nonneg _
  apply (setIntegral_le_integral he' (Eventually.of_forall hn)).trans_eq
  change (∫ t, ∫ s, F (s,t) ∂ν) = _
  rw [← integral_prod_symm F hi,integral_prod F hi]
  simp only [he,ν]

theorem error_small (G : Lp Y 2 (volume : Measure ℝ)) (a b : ℝ) (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), (∫ t in Ioc a b, error G h t) ≤ δ*h := by
  have he : shift G 0 = G := by
    apply Lp.ext
    filter_upwards [shift_eq G 0] with t ht
    simpa only [sub_zero] using ht
  have hc : Continuous (fun s => ‖shift G s-G‖^2) :=
    ((shift_continuous G).sub continuous_const).norm.pow 2
  have hl : Tendsto (fun s => ‖shift G s-G‖^2) (𝓝 0) (𝓝 0) := by
    simpa only [he,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using hc.tendsto 0
  obtain ⟨η,hη,h₀⟩ := Metric.eventually_nhds_iff.mp (hl.eventually (gt_mem_nhds hδ))
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds hη).filter_mono nhdsWithin_le_nhds]
    with h hh h'
  have hh' : 0 < h := hh
  apply (error_control G hh' a b).2.trans
  rw [← intervalIntegral.integral_of_le hh'.le]
  apply (intervalIntegral.integral_mono_on hh'.le (hc.intervalIntegrable _ _)
    (intervalIntegrable_const (c := δ)) ?_).trans_eq
  · rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_comm]
  intro s hs
  exact (h₀ (by rw [Real.dist_eq,sub_zero,abs_of_nonneg hs.1]; exact hs.2.trans_lt h')).le

#print axioms error_small

end Entropy

end NonLocalLib.Application.E6Continue
