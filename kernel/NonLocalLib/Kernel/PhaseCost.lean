module

public import NonLocalLib.Kernel.PhaseChain
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integrated cost of a phase crossing
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Function
open scoped ENNReal

namespace NonLocalLib.Kernel.PhaseChain

variable {δ H : ℝ} {N : ℕ} {f : ℝ → ℝ}

def expense (f : ℝ → ℝ) (h x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (cost f h x)

def slice (f : ℝ → ℝ) (h : ℝ) : ℝ≥0∞ := ∫⁻ x, expense f h x

theorem expense_measurable (hf : Measurable f) :
    Measurable (uncurry (expense f)) := by
  have hm : MeasurableSet domain := measurableSet_Ioo
  unfold uncurry expense cost
  apply Measurable.ennreal_ofReal
  exact Measurable.ite ((measurable_snd hm).inter ((measurable_snd.add measurable_fst) hm))
    (by fun_prop) measurable_const

theorem slice_measurable (hf : Measurable f) : Measurable (slice f) :=
  (expense_measurable hf).lintegral_prod_right

theorem expense_at (hf : Measurable f) (h : ℝ) : Measurable (expense f h) :=
  (expense_measurable hf).comp (measurable_const.prodMk measurable_id)

theorem slice_lower (hδ : 0 < δ) (hH : H ∈ Ioo (2*δ) 1) (hn : 0 < N)
    (hh : 2 * (H / N) ≤ δ) (hf : Measurable f) (hl : Lift δ f) :
    ENNReal.ofReal (π^2 * (H / 2)) ≤ slice f H + N * slice f (H / N) := by
  let d := H / (N:ℝ)
  let S := Ioo (δ-H) 0
  let g := fun j : ℕ => fun x : ℝ => expense f d (x + j*d)
  have hm (j : ℕ) : Measurable (g j) :=
    (expense_at hf d).comp (measurable_id.add measurable_const)
  have hall : ∀ᵐ x : ℝ, ∀ j : ℕ, x + j*d ∈ domain → agrees δ f (x + j*d) := by
    rw [ae_all_iff]
    intro j
    exact (measurePreserving_add_right volume (j*d)).quasiMeasurePreserving.ae hl
  have hpt : ∀ᵐ x : ℝ, S.indicator (fun _ => ENNReal.ofReal (π^2)) x ≤
      expense f H x + ∑ j ∈ Finset.range N, g j x := by
    filter_upwards [hall] with x hx
    by_cases hs : x ∈ S
    · rw [indicator_of_mem hs]
      have ht := crossing hδ hH hn hh hs (f := f) (fun j _ => hx j)
      refine (ENNReal.ofReal_le_ofReal ht).trans_eq ?_
      rw [ENNReal.ofReal_add (cost_nonneg _ _ _)
        (Finset.sum_nonneg (fun _ _ => cost_nonneg _ _ _)),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => cost_nonneg _ _ _)]
      rfl
    · rw [indicator_of_notMem hs]
      exact zero_le
  have hi := lintegral_mono_ae hpt
  rw [lintegral_indicator (show MeasurableSet S from measurableSet_Ioo), setLIntegral_const,
    lintegral_add_left (expense_at hf H), lintegral_finsetSum _ (fun j _ => hm j)] at hi
  have hsum (j : ℕ) : ∫⁻ x, g j x = slice f d :=
    lintegral_add_right_eq_self (expense f d) (j*d)
  simp_rw [hsum] at hi
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hi
  refine le_trans ?_ hi
  rw [show S = Ioo (δ-H) 0 from rfl, Real.volume_Ioo, ENNReal.ofReal_mul (sq_nonneg π)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (by linarith [hH.1])) _

end NonLocalLib.Kernel.PhaseChain
