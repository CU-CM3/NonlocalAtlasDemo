module

public import NonLocalLib.Application.E6TraceVariation
public import NonLocalLib.Application.E6StepCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 / E6 · Integrability of the trace returned by minimization

The weak equation is initially available on the trace space. Clipped
approximations of the sign have finite trace norm and energy. Fatou's
lemma gives an actual L¹ bound before using any order-contraction result.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6TraceStep
open MeasureTheory Real Set Filter Topology E6Functional E6TraceGraph E6StepMoment
open NonLocalLib.Kernel ImplicitFlow E5Tests E6Dissipation
open scoped RealInnerProductSpace ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {u f : X → ℝ} {m h B : ℝ} {G : Energy κ}

structure Raw (μ : Measure X) (κ : Measure (X × X)) (m h : ℝ)
    (u f : X → ℝ) (G : Energy κ) : Prop where
  meas : Measurable u
  power : Power κ m u G
  trace : E6Jump.Trace μ m (pressure m ∘ u)
  equation : ∀ w W, Lift κ w W → E6Jump.Trace μ m w →
    dual μ u w - dual μ f w = -⟪h • G,W⟫

theorem minimize (hk : κ ≪ μ.prod μ) (hm : 0 < m) (hh : 0 < h)
    (hf : Integrable f μ) (hb : Cap μ f B) :
    ∃ u G, Raw μ κ m h u f G := by
  let p := E6Jump.q m
  let q := ENNReal.ofReal p
  have hp' : 1 < p := lt_add_of_pos_right _ (inv_pos.mpr hm)
  have hp : E1Best.Power p q :=
    ⟨hp',ENNReal.toReal_ofReal (zero_lt_one.trans hp').le⟩
  let _ : Fact (1 ≤ q) :=
    ⟨by simpa only [q,ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp'.le⟩
  obtain ⟨L,hL⟩ := E6Functional.source hp hf hb
  obtain ⟨A,hA,hmin⟩ := E6Minimize.minimize hp hh L
    ⟨_,E6TraceGraph.zero hk⟩ (E6TraceGraph.midpoint hk) (E6TraceGraph.closed hk)
  have ha : Lift κ A.1 A.2 := hA
  let u := fun x => pressure m⁻¹ (A.1 x)
  have hu : Measurable u := by
    have h₁ := ha.meas
    unfold u pressure
    fun_prop
  have he : pressure m ∘ u = (A.1 : X → ℝ) := by
    funext x
    rw [Function.comp_apply,show u x = pressure m⁻¹ (A.1 x) by rfl,
      iterate_power (inv_pos.mpr hm) hm,inv_mul_cancel₀ hm.ne',E6Mild.identity]
  refine ⟨u,A.2,hu,?_,?_,?_⟩
  · rw [Power,he]
    exact ha
  · rw [he]
    exact hp.int A.1
  intro w W hw hi
  have hv : MemLp w q μ := (hp.mem hw.meas).mp hi
  have H := E6TraceVariation.equation hp hk hA hmin hw hv.coeFn_toLp
  have h₁ : L (hv.toLp w) = dual μ f w := by
    rw [hL,dual]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with x hx
    rw [hx]
  rw [h₁,show p-1=m⁻¹ by unfold p E6Jump.q; ring] at H
  exact H

def signTest (n : ℕ) (s : ℝ) := clip 1 ((n:ℝ)*s)

theorem sign_small (n : ℕ) (s : ℝ) : |signTest n s| ≤ n*|s| := by
  have he : clip 1 0 = 0 := clip_same _ (by norm_num)
  simpa only [signTest,he,sub_zero,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ n from Nat.cast_nonneg n)]
    using clip_diff 1 ((n:ℝ)*s) 0

theorem sign_bound (n : ℕ) (s : ℝ) : |signTest n s| ≤ 1 := by
  rw [signTest,clip,abs_le,Nat.cast_one]
  exact ⟨le_min (le_max_right _ _) (by norm_num),min_le_right _ _⟩

theorem sign_mono (n : ℕ) : Monotone (signTest n) := by
  intro x y h
  exact min_le_min (max_le_max (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n))
    le_rfl) le_rfl

theorem sign_limit (hm : 0 < m) (x : ℝ) :
    Tendsto (fun n => x*signTest n (pressure m x)) atTop (𝓝 |x|) := by
  apply tendsto_const_nhds.congr'
  rcases lt_trichotomy x 0 with h|h|h
  · have hs : pressure m x < 0 := ((pressure_strict hm) h).trans_eq (pressure_zero m)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (1 / (-pressure m x)))] with n hn
    have ht := (div_le_iff₀ (neg_pos.mpr hs)).mp hn
    rw [signTest,clip,Nat.cast_one,max_eq_right (by linarith : (n:ℝ)*pressure m x ≤ -1),
      min_eq_left (by norm_num : (-1:ℝ) ≤ 1),mul_neg_one,abs_of_neg h]
  · exact Eventually.of_forall fun _ => by simp only [h,zero_mul,abs_zero]
  have hs : 0 < pressure m x := (pressure_zero m).symm.trans_lt ((pressure_strict hm) h)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1 / pressure m x))] with n hn
  have ht := (div_le_iff₀ hs).mp hn
  rw [signTest,clip,Nat.cast_one,min_eq_right (ht.trans (le_max_left _ _)),mul_one,
    abs_of_pos h]

theorem sign_energy (hs : Raw μ κ m h u f G) (n : ℕ) :
    ∃ W, Test κ (signTest n ∘ pressure m ∘ u) W ∧ 0 ≤ ⟪G,W⟫ := by
  have hc : Continuous (signTest n) := by unfold signTest clip; fun_prop
  have hl (x y : ℝ) : |signTest n x-signTest n y| ≤ n*|x-y| := by
    apply (clip_diff 1 _ _).trans
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
  obtain ⟨W,hW⟩ := hs.power.compose _ hc n (Nat.cast_nonneg n) hl
    ⟨1,fun x => by rw [Real.norm_eq_abs]; exact sign_bound _ _⟩
  refine ⟨W,hW,?_⟩
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [hs.power.rep,hW.rep] with z hz hw
  rw [Real.inner_apply,hz,hw]
  rcases le_total (pressure m (u z.2)) (pressure m (u z.1)) with h'|h'
  · exact mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr (sign_mono n h'))
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h') (sub_nonpos.mpr (sign_mono n h'))

theorem sign_integrable (hs : Raw μ κ m h u f G) (hm : 0 < m) (n : ℕ) :
    Integrable (fun x => u x*signTest n (pressure m (u x))) μ := by
  have hu := hs.meas
  apply (Integrable.const_mul hs.trace (n:ℝ)).mono'
  · exact Measurable.aestronglyMeasurable (by unfold signTest clip pressure; fun_prop)
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs,abs_mul,Function.comp_apply,size hm,← rpow_mul (abs_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (sign_small n _) (abs_nonneg (u x))).trans
  rw [size hm,show m*E6Jump.q m = m+1 by unfold E6Jump.q; rw [mul_add,mul_one,
    mul_inv_cancel₀ hm.ne']]
  rw [rpow_add_of_nonneg (abs_nonneg _) hm.le zero_le_one,rpow_one]
  exact le_of_eq (by ring)

theorem finite (hs : Raw μ κ m h u f G) (hm : 0 < m) (hh : 0 < h)
    (hf : Integrable f μ) : E6Jump.Step μ κ m h u f G := by
  let F := fun (n : ℕ) x => u x*signTest n (pressure m (u x))
  have hn (n : ℕ) (x : X) : 0 ≤ F n x := by
    have hz : signTest n (pressure m 0) = 0 := by
      rw [pressure_zero,signTest,mul_zero,clip_same _ (by norm_num)]
    have h := (sign_mono n).comp (pressure_strict hm).monotone
    rcases le_total 0 (u x) with hx|hx
    · exact mul_nonneg hx (hz.symm.trans_le (h hx))
    exact mul_nonneg_of_nonpos_of_nonpos hx ((h hx).trans_eq hz)
  have hlim (x : X) : Tendsto (fun n => F n x) atTop (𝓝 |u x|) := sign_limit hm (u x)
  have hu (n : ℕ) : (∫ x, F n x ∂μ) ≤ ∫ x, |f x| ∂μ := by
    obtain ⟨W,hW,hw⟩ := sign_energy hs n
    have ht := hs.trace.dominated hm hW.meas (Nat.cast_nonneg n) (fun _ => sign_small n _)
    have he := hs.equation _ _ hW.toLift ht
    rw [real_inner_smul_left] at he
    have hdu := sub_nonpos.mp (he.trans_le (neg_nonpos.mpr (mul_nonneg hh.le hw)))
    apply hdu.trans
    apply integral_mono (hW.pair hf) hf.abs
    intro x
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (sign_bound _ _)
  have hi := (E6Coercivity.bounded_limit (f := F) (K := fun _ => ∫ x, |f x| ∂μ)
    (sign_integrable hs hm) hn hu tendsto_const_nhds
    (continuous_abs.measurable.comp hs.meas) hlim).1
  refine ⟨hi.mono' hs.meas.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact le_rfl),
    hs.power,hs.trace,fun _ _ hw => hs.equation _ _ hw.toLift⟩

#print axioms minimize
#print axioms finite

end NonLocalLib.Application.E6TraceStep
