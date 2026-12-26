module

public import NonLocalLib.Application.G8ContinueTrace
public import NonLocalLib.Application.G8ContinueZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlling boundary strips by translation into the domain
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}

theorem translate {f : E → ℝ} {d : E}
    (hU : MeasurableSet U) (hW : MeasurableSet W)
    (hd : ∀ x ∈ U, x + d ∈ W) (hi : IntegrableOn f W μ) (hn : ∀ x, 0 ≤ f x) :
    (∫ x in U, f (x + d) ∂μ) ≤ ∫ x in W, f x ∂μ := by
  have h := affine_upper (a := (1:ℝ)) (v := d) one_pos hW
    (show MapsTo (fun x => (1:ℝ) • x + d) U W by simpa [MapsTo] using hd)
    hi (fun x _ => hn x) hU
  simpa only [one_smul,one_pow,inv_one,one_mul] using h

theorem compact_integral {f : E → ℝ} (h : Bornology.IsBounded Ω) (hc : Continuous f) :
    IntegrableOn f Ω μ :=
  (hc.continuousOn.integrableOn_compact h.isCompact_closure).mono_set subset_closure

theorem slide (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hU : IsOpen U)
    (hW : IsOpen W) (hw : W ⊆ Ω) {d : E}
    (hi : ∀ x ∈ U, ∀ t ∈ Icc (0:ℝ) 1, x + t • d ∈ Ω) (hd : ∀ x ∈ U, x+d ∈ W)
    (hf : ContDiff ℝ 1 u) :
    (∫ x in U, u x ^ 2 ∂μ) ≤ 2 * (∫ x in W, u x ^ 2 ∂μ) +
      2 * ‖d‖^2 * ∫ y in Ω, ‖fderiv ℝ u y‖^2 ∂μ := by
  have hsub : U ⊆ Ω := fun x hx => by simpa using hi x hx 0 (left_mem_Icc.mpr zero_le_one)
  let F (x : E) (t : ℝ) := ‖fderiv ℝ u (x + t • d)‖ ^ 2
  have hfc := hf.continuous_fderiv one_ne_zero
  have hp : Integrable (Function.uncurry F)
      ((μ.restrict U).prod (volume.restrict (Ioc 0 1))) :=
    on_product (hsub.trans subset_closure) Ioc_subset_Icc_self hb.isCompact_closure
      isCompact_Icc (by unfold Function.uncurry F; fun_prop)
  have hm : (∫ x in U, ∫ t in Ioc (0:ℝ) 1, F x t ∂volume ∂μ) ≤
      ∫ y in Ω, ‖fderiv ℝ u y‖^2 ∂μ := by
    rw [integral_integral_swap hp]
    have hj := integrate_bound measurableSet_Ioc hp.integral_prod_right
      (fun t ht => translate hU.measurableSet hΩ.measurableSet
        (fun x hx => hi x hx t (Ioc_subset_Icc_self ht))
        (compact_integral hb (hfc.norm.pow 2)) (fun x => sq_nonneg _))
    simpa using hj
  have ht := translate hU.measurableSet hW.measurableSet hd
    (μ := μ) (compact_integral (hb.subset hw) (hf.continuous.pow 2)) (fun x => sq_nonneg _)
  apply LE.le.trans _ (add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * ‖d‖^2 by positivity)))
  have hpi : IntegrableOn (fun x => ∫ t in Ioc (0:ℝ) 1, F x t) U μ :=
    hp.integral_prod_left
  have ha : IntegrableOn (fun x => (u ^ 2) (x+d)) U μ := compact_integral (μ := μ) (hb.subset hsub)
    ((hf.continuous.comp (continuous_id.add (continuous_const (y := d)))).pow 2)
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    (ha.const_mul _) (hpi.const_mul _)]
  apply integral_mono (compact_integral (hb.subset hsub) (hf.continuous.pow 2))
    ((ha.const_mul _).add (hpi.const_mul _))
  intro x
  have eq (t : ℝ) : path x (x+d) t = x + t • d := by
    simp only [path,sub_smul,one_smul,smul_add]
    abel
  have hs := segment hf x (x+d) (show (0:ℝ) ≤ 1 by norm_num)
  simp only [eq,one_smul,zero_smul,add_zero,sub_zero,add_sub_cancel_left,one_mul] at hs
  change u x ^ 2 ≤ 2 * u (x+d)^2 + 2 * ‖d‖^2 * (∫ t in Ioc (0:ℝ) 1, F x t)
  unfold F
  linarith [sq_nonneg (u x - 2*u (x+d))]

end NonLocalLib.Application.G8.Balls.Variational
