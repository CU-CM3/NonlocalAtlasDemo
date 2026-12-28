module

public import NonLocalLib.Application.E8FifthLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# E8 · The two L∞ limits in physical time

Bonforte, Sire and Vázquez, journal version (2015), pp. 4–19.
Both errors in (17) are genuine essential supremum norms. Their
identity holds on the entire positive half-line. Taking physical
time equal to exp of rescaled time gives the second limit.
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

def Converges (μ : Measure X) (m : ℝ) (u : ℝ → X → ℝ) (S : X → ℝ) :=
  Tendsto (fun t => eLpNorm (v m u t-S) ⊤ μ) atTop (𝓝 0)

theorem Strong.converges [IsFiniteMeasure μ] (hu : Strong E G m u) (hm : 1 < m)
    (hk : Green μ G K) (ha : Active μ u) (hS : PositiveProfile μ G m S) :
    Converges μ m u S := by
  obtain ⟨T,hT,he⟩ := hu.construct hm hk ha
  obtain rfl := hT.unique hS hm hk
  obtain ⟨M,hM⟩ := hT.bound
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  by_cases htop : ε = ⊤
  · subst ε
    exact Eventually.of_forall fun _ => le_top
  filter_upwards [he _ (ENNReal.toReal_pos hε.ne' htop),
    eventually_gt_atTop (0:ℝ)] with t ht ht'
  have hme : Measurable (v m u t-T) := ((hu.meas t ht').const_mul _).sub hM.meas
  rw [eLpNorm_exponent_top hme.aestronglyMeasurable]
  refine le_trans (eLpNormEssSup_le_of_ae_bound (C:=ε.toReal) ?_) (ENNReal.ofReal_toReal htop).le
  filter_upwards [ht] with x hx
  rw [Pi.sub_apply,Real.norm_eq_abs]
  exact hx.le

theorem error_identity (μ : Measure X) (m : ℝ) (u : ℝ → X → ℝ) (S : X → ℝ) (ht : 0 < t) :
    ENNReal.ofReal (t^(exponent m))*eLpNorm (u t-separated m S t) ⊤ μ =
      eLpNorm (v m u t-S) ⊤ μ := by
  have hp := Real.rpow_pos_of_pos ht (exponent m)
  rw [← Real.eNorm_eq_ofReal hp.le,← eLpNorm_const_smul]
  congr 1
  funext x
  rw [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.sub_apply,mul_sub,separated,
    mul_div_cancel₀ _ hp.ne']
  rfl

theorem Converges.both (h : Converges μ m u S) :
    Tendsto (fun t => ENNReal.ofReal (t^(exponent m)) *
      eLpNorm (u t-separated m S t) ⊤ μ) atTop (𝓝 0) ∧
    Tendsto (fun t => eLpNorm (v m u (exp t)-S) ⊤ μ) atTop (𝓝 0) := by
  unfold Converges at h
  refine ⟨h.congr' ?_,h.comp Real.tendsto_exp_atTop⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (error_identity _ _ _ _ ht).symm

theorem Converges.identifies (h : Converges μ m (separated m T) S) : T =ᵐ[μ] S := by
  have hlim : Tendsto (fun _ : ℝ => eLpNorm (T-S) ⊤ μ) atTop (𝓝 0) := by
    unfold Converges at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [scaled_separated _ _ ht]
  have hz := tendsto_nhds_unique tendsto_const_nhds hlim
  filter_upwards [(eLpNorm_eq_zero_iff ENNReal.top_ne_zero).mp hz] with x hx
  exact sub_eq_zero.mp hx

#print axioms Strong.converges
#print axioms Converges.both
#print axioms Converges.identifies

end NonLocalLib.Application.E8Fifth
