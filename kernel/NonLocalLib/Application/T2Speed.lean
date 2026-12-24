module

public import NonLocalLib.Application.T2Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# T2 · From spatial translations to control in time

The first absolute moment of the displacement measure controls the
L¹ speed. The estimate does not use the total mass of that measure.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.T2.Flow
open MeasureTheory Set Filter Topology Function Entropy

variable {μ : Measure ℝ} [SFinite μ] {g : ℝ → ℝ → ℝ} {L T a b s t : ℝ}
  {U V : Field} {u v : ℝ → ℝ}

variable {C : ℝ}

lemma jump_size (f : Flux g L) (p : Slice (U t) 0) (hc : variationBound U t C) (h : ℝ) :
    (∫ x, |jump g (U t) h x|) ≤ 2 * L * C * |h| := by
  have h0 : Integrable (U t) := by simpa using p.tail
  let d := fun h x => |U t x - U t (x+h)|
  have hi : ∀ h, Integrable (d h) := fun h => (h0.sub (h0.comp_add_right h)).abs
  have him : Integrable (fun x => d (-h) x + d h x) := (hi _).add (hi _)
  have e : (∫ x, |jump g (U t) h x|) ≤ ∫ x, L * (d (-h) x + d h x) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      (him.const_mul L) (Eventually.of_forall fun x => ?_)
    change |jump g (U t) h x| ≤ L * (d (-h) x + d h x)
    unfold jump bond d
    rw [sub_add_cancel, ← sub_eq_add_neg]
    rw [abs_sub_comm (U t x) (U t (x+h))]
    exact f.lip _ _ _ _
  rw [integral_const_mul, integral_add (hi _) (hi _)] at e
  apply e.trans
  have hn : (∫ x, d (-h) x) ≤ C * |h| := by simpa only [abs_neg] using hc (-h)
  exact (mul_le_mul_of_nonneg_left (add_le_add hn (hc h)) f.coeff).trans_eq (by ring)

theorem rate_size (f : Flux g L) (p : Solution μ g T 0 U) (ht : t ∈ Ioc 0 T)
    (hc : variationBound U 0 C) (moment : Integrable (fun x : ℝ => |x|) μ) :
    (∫ x, |rate μ g (U t) x|) ≤ 2 * L * C * ∫ h, |h| ∂μ := by
  have hI : Integrable (uncurry (jump g (U t))) (μ.prod volume) := p.joint _ ht
  have h' : Integrable (uncurry (fun h x => |jump g (U t) h x|)) (μ.prod volume) := hI.abs
  have bound : (∫ x, |rate μ g (U t) x|) ≤ ∫ x, ∫ h, |jump g (U t) h x| ∂μ := by
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) h'.integral_prod_right
    filter_upwards with x
    change |∫ h, jump g (U t) h x ∂μ| ≤ ∫ h, |jump g (U t) h x| ∂μ
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := μ) (fun h => jump g (U t) h x)
  have th := Ioc_subset_Icc_self ht
  rw [← integral_integral_swap h'] at bound
  rw [← integral_const_mul]
  exact bound.trans (integral_mono h'.integral_prod_left (moment.const_mul _)
    (jump_size f (p.space _ th) (variation f p th hc)))

omit [SFinite μ] in
lemma distance_continuous (p : Solution μ g T 0 U) (hs : s ∈ Icc 0 T) :
    ContinuousOn (fun t => ∫ x, |U t x - U s x|) (Icc 0 T) := by
  intro r hr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (p.trace r hr)
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hi := (shift_difference (p.space t ht) (p.space s hs)).abs
  have hj := (shift_difference (p.space r hr) (p.space s hs)).abs
  have hk := (shift_difference (p.space t ht) (p.space r hr)).abs
  rw [← integral_sub hi hj]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono (hi.sub hj).norm hk
  intro x
  change ‖|U t x - U s x| - |U r x - U s x|‖ ≤ |U t x - U r x|
  rw [Real.norm_eq_abs]
  simpa only [sub_sub_sub_cancel_right] using
    abs_abs_sub_abs_le (U t x - U s x) (U r x - U s x)

lemma distance_step (p : Solution μ g T 0 U) (hs : s ∈ Icc 0 T) (ht : t ∈ Ioc 0 T)
    {z : ℝ} (hz : z ∈ Icc s t) :
    (∫ x, |U t x - U s x|) ≤ (∫ x, |U z x - U s x|) +
      ((t-z) * (∫ x, |rate μ g (U t) x|) + ∫ x, |defect μ g U z t x|) := by
  have zs : z ∈ Icc 0 T := ⟨hs.1.trans hz.1, hz.2.trans ht.2⟩
  have hi := (shift_difference (p.space z zs) (p.space s hs)).abs
  have hj : Integrable (fun x => |rate μ g (U t) x|) :=
    (show Integrable (uncurry (jump g (U t))) (μ.prod volume) from p.joint _ ht).integral_prod_right.abs
  have hk := (back_error p zs ht).abs
  have hs' : Integrable (fun x => (t-z) * |rate μ g (U t) x| + |defect μ g U z t x|) :=
    (hj.const_mul _).add hk
  rw [← integral_const_mul, ← integral_add (hj.const_mul _) hk, ← integral_add hi hs']
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (hi.add hs')
  filter_upwards with x
  change |U t x - U s x| ≤ |U z x - U s x| + ((t-z) * |rate μ g (U t) x| + |defect μ g U z t x|)
  have h := abs_le.mp (le_refl |defect μ g U z t x|)
  have r := abs_le.mp (le_refl |U z x - U s x|)
  have k := abs_le.mp (le_refl |rate μ g (U t) x|)
  have l := mul_le_mul_of_nonneg_left k.1 (sub_nonneg.mpr hz.2)
  have n := mul_le_mul_of_nonneg_left k.2 (sub_nonneg.mpr hz.2)
  unfold defect at *
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end NonLocalLib.Application.T2.Flow
