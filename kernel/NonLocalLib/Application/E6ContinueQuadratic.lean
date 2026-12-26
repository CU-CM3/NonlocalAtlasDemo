module

public import NonLocalLib.Application.E6ContinueCover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Scale-invariant L² control of the linear increment

Restart at half the observation time. The smoothing bound there
controls its quadratic potential, which pays for the energy at the
observation time. The dissipation bound then controls the L² distance
to the later state.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Linear

open E6StepRows E6StepIteration E6TimePairing Module Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {σ c t s h R K δ : ℝ}
    {J : Resolver μ} {T : Flow (bounded μ)}

theorem ratio_positive (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (hσ : 0 < σ) : 0 < ratio E σ :=
  div_pos hσ (Nat.cast_pos.mpr finrank_pos)

omit [BorelSpace E] in
theorem heat_scale (μ : Measure E) [μ.IsAddHaarMeasure] (hσ : 0 < σ) (hc : 0 < c) :
    0 < scale μ 1 1 σ c := by
  apply scale_pos μ zero_lt_one hc
  simpa only [decay,sub_self,one_mul,zero_add] using ratio_positive E hσ

theorem heat_cap (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c)
    (hT : BoundedFlow (jumps μ σ c) 1 J T) (ht : 0 < t) (u : Lp ℝ 1 μ) :
    Cap μ (S T t u) (scale μ 1 1 σ c * t^(-(ratio E σ)⁻¹) * ‖u‖) := by
  have hp := ratio_positive E hσ.1
  have hd : decay E 1 1 σ = ratio E σ := by simp [decay]
  have hi : Integrable (fun x => |u x|^(1:ℝ)) μ := by
    simpa only [rpow_one] using (L1.integrable_coeFn u).abs
  have hx : normP μ 1 u = ‖u‖ := by
    rw [normP,inv_one,rpow_one,mass,L1.norm_eq_integral_norm]
    simp only [rpow_one,Real.norm_eq_abs]
  have hf := regularize hσ zero_lt_one hc hT le_rfl (hd.symm ▸ hp) hi (Real.toNNReal_pos.mpr ht)
  rw [hd,one_mul,mul_inv_cancel₀ hp.ne',rpow_one,hx,Real.coe_toNNReal _ ht.le] at hf
  exact hf

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
  [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem stored (u : bounded μ) (hu : Cap μ u.val K) :
    storage μ 1 u.val ≤ K*‖u.val‖ := by
  rw [L1.norm_eq_integral_norm,← integral_const_mul]
  apply integral_mono_ae (potential_int zero_lt_one u)
    ((L1.integrable_coeFn u.val).norm.const_mul _)
  filter_upwards [hu] with x hx
  rw [potential,show (1:ℝ)+1 = 2 by norm_num,rpow_two,Real.norm_eq_abs]
  nlinarith only [mul_le_mul_of_nonneg_right hx (abs_nonneg (u.val x)),sq_nonneg |u.val x|]

theorem at_half (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c)
    (hT : BoundedFlow (jumps μ σ c) 1 J T) (ht : 0 < t) (u : bounded μ) :
    ∃ G, Power (jumps μ σ c) 1 (S T t u.val) G ∧
      ‖G‖^2 ≤ scale μ 1 1 σ c * (t/2)^(-(ratio E σ)⁻¹) * ‖u.val‖^2 / (t/2) := by
  have ht' := half_pos ht
  let v := T.run (t/2).toNNReal u
  have hv : v.val = S T (t/2) u.val := (T.agree _ _).symm
  obtain ⟨G,hG,hb⟩ := instant_energy (withDensity_absolutelyContinuous _ _)
    zero_lt_one hT v (Real.toNNReal_pos.mpr ht')
  have he : (T.run (t/2).toNNReal v).val = S T t u.val := by
    rw [← T.agree,hv]
    change S T (t/2) (S T (t/2) u.val) = _
    rw [compose T ht'.le ht'.le,add_halves]
  rw [he] at hG
  rw [Real.coe_toNNReal _ ht'.le] at hb
  refine ⟨G,hG,hb.trans (div_le_div_of_nonneg_right ?_ ht'.le)⟩
  have hcap := heat_cap hσ hc hT ht' u.val
  have hn := norm_le hT ht' u.val
  rw [← hv] at hcap hn
  apply (stored v hcap).trans
  rw [sq,← mul_assoc]
  have hs := heat_scale μ hσ.1 hc
  exact mul_le_mul_of_nonneg_left hn (by positivity)

theorem quadratic (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c)
    (hT : BoundedFlow (jumps μ σ c) 1 J T) (ht : 0 < t) (hh : 0 < h)
    (hδ : 0 < δ) (hb : h ≤ δ*t) (u : bounded μ) :
    Integrable (fun x => (S T (t+h) u.val x - S T t u.val x)^2) μ ∧
    (∫ x, (S T (t+h) u.val x - S T t u.val x)^2 ∂μ) ≤
      2*δ*constant 1*scale μ 1 1 σ c * (t/2)^(-(ratio E σ)⁻¹) * ‖u.val‖^2 := by
  obtain ⟨G,hG,he⟩ := at_half hσ hc hT ht u
  let v := T.run t.toNNReal u
  have hv : v.val = S T t u.val := (T.agree _ _).symm
  rw [← hv] at hG
  obtain ⟨P,_,_,hd⟩ := evolution_cost (withDensity_absolutelyContinuous _ _)
    zero_lt_one hT v hG (Real.toNNReal_pos.mpr hh)
  let w := T.run h.toNNReal v
  have hw : w.val = S T (t+h) u.val := by
    unfold w
    rw [← T.agree,hv]
    change S T h (S T t u.val) = _
    rw [compose T hh.le ht.le,add_comm]
  rw [← hw,← hv]
  have h₀ : cost 1 w.val v.val = fun x => (w.val x-v.val x)^2 := by
    funext x
    simp only [cost,zed,show midpoint 1 = 1 by unfold midpoint; norm_num,E6Mild.identity]
  rw [← h₀]
  refine ⟨cost_int zero_lt_one w v,hd.trans ?_⟩
  rw [Real.coe_toNNReal _ hh.le]
  have hp := constant_pos 1
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg ‖P‖))
    (mul_pos hh hp).le)
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hp.le) (sq_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ δ*t*constant 1))
  exact le_of_eq (by field_simp)

#print axioms quadratic

end Linear

end NonLocalLib.Application.E6Continue
