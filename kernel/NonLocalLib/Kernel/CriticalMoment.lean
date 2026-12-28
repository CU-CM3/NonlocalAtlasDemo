module

public import NonLocalLib.Kernel.PositiveTransform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The critical positive moment of a stable Laplace law

A finite fractional moment forces a vanishing normalized Laplace
defect. A positive strictly stable transform has a nonzero first-order
defect in this scale. No regularity of a density is required.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.CriticalMoment

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open Real PositiveTransform

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {x t β : ℝ}

def loss (β t x : ℝ) := (1-test (t^(1/β)) x)/t

theorem estimates (hb : 0 < β) (hl : β < 1) (hx : 0 < x) (ht : 0 < t) :
    0 ≤ loss β t x ∧ loss β t x ≤ t^(1/β-1)*x ∧ loss β t x ≤ x^β := by
  have hp := Real.rpow_pos_of_pos ht (1/β)
  rw [loss,PositiveTransform.eval hp.le hx.le]
  have h : 1 - exp (-(t^(1/β))*x) ≤ t^(1/β)*x := by
    linarith [Real.add_one_le_exp (-(t^(1/β))*x)]
  refine ⟨div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) hx.le))) ht.le,?_,?_⟩
  · rw [Real.rpow_sub ht,Real.rpow_one,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h ht.le
  have eq : x^β * t = (t^β⁻¹*x)^β := by
    rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) hx.le,Real.rpow_inv_rpow ht.le hb.ne',mul_comm]
  rw [div_le_iff₀ ht,eq]
  rw [one_div] at hp h ⊢
  rcases le_total (t^β⁻¹*x) 1 with h₁|h₁
  · exact h.trans ((Real.rpow_one _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge (mul_pos hp hx) h₁ hl.le))
  exact (sub_le_self _ (exp_pos _).le).trans (Real.one_le_rpow h₁ hb.le)

theorem vanishes (hb : 0 < β) (hl : β < 1) (hx : 0 < x) :
    Tendsto (fun t => loss β t x) (𝓝[>] 0) (𝓝 0) := by
  have ha : 0 < 1/β-1 := sub_pos.mpr ((one_lt_div hb).mpr hl)
  have hc : Tendsto (fun t : ℝ => t^(1/β-1)*x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_rpow ha.ne',zero_mul] using
      (((Real.continuousAt_rpow_const 0 _ (Or.inr ha.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))).mul_const x)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (mem_of_superset self_mem_nhdsWithin fun _ ht => (estimates hb hl hx ht).1)
    (mem_of_superset self_mem_nhdsWithin fun _ ht => (estimates hb hl hx ht).2.1)

theorem infinite (hb : 0 < β) (hl : β < 1) (hm : Measurable X)
    (hx : ∀ᵐ ω ∂P, 0 < X ω)
    (hs : ∀ t > 0, PositiveTransform.trans P X (t^(1/β)) = (PositiveTransform.trans P X 1)^t) :
    ¬ Integrable (fun ω => (X ω)^β) P := by
  intro hi
  let p := PositiveTransform.trans P X 1
  have hp : 0 < p := pos hm 1
  have hp' : p < 1 := by
    have e0 (x : ℝ) : test 0 x = 1 := by
      change exp (-(max 0 0)*(max x 0)) = 1
      simp
    simpa [p,PositiveTransform.trans,e0] using strict hm hx le_rfl one_pos
  have he : Tendsto (fun t => ∫ ω, loss β t (X ω) ∂P) (𝓝[>] 0) (𝓝 0) := by
    suffices Tendsto (fun t => ∫ ω, loss β t (X ω) ∂P) (𝓝[>] 0) (𝓝 (∫ _ : Ω, (0:ℝ) ∂P)) by simpa
    apply tendsto_integral_filter_of_dominated_convergence (fun ω => (X ω)^β) _ _ hi
    · exact hx.mono fun _ hg => vanishes hb hl hg
    · exact Eventually.of_forall fun t =>
        ((measurable_const.sub ((test _).continuous.measurable.comp hm)).div_const _).aestronglyMeasurable
    filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [hx] with ω hω
    have a := estimates hb hl hω ht
    rw [Real.norm_of_nonneg a.1]
    exact a.2.2
  have hq : Tendsto (fun t : ℝ => -log p*p^t) (𝓝[>] 0) (𝓝 (-log p)) := by
    have hc : Continuous (fun t : ℝ => -log p*p^t) := by fun_prop (disch := exact hp.ne')
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply (neg_pos.mpr (Real.log_neg hp hp')).not_ge
  apply le_of_tendsto_of_tendsto hq he
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h : 0 < t := ht
  rw [show (∫ ω, loss β t (X ω) ∂P) = (1-p^t)/t by
    unfold loss
    rw [integral_div,integral_sub (integrable_const _) (PositiveTransform.int hm _),
      integral_const,probReal_univ,one_smul,← hs _ h]
    rfl,le_div_iff₀ h]
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(log p*t)))
    (Real.exp_pos (log p*t)).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero,Real.exp_mul,Real.exp_log hp] at hh
  linarith

#print axioms infinite

end NonLocalLib.Kernel.CriticalMoment
