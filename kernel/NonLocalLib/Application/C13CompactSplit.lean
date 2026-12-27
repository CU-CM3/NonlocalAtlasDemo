module

public import NonLocalLib.Application.C13CompactLocal
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interpolation by splitting at a height
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C13.Compact
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open NonLocalLib.Kernel
open C9 C9.Scale C9.Dirichlet C9.Rotation C9.Embedding
open scoped ContDiff RealInnerProductSpace

variable {n : ℕ} {s t r p q a b c C ε δ B R : ℝ}
local notation "X" => Space n
variable {u v f k : Space n → ℝ} {Ω S : Set (Space n)} {F : ℕ → Space n → ℝ}

theorem two_powers (hp : 0 < p) (hpq : p < q) (hqr : q < r)
    (hR : 0 < R) (ha : 0 ≤ a) :
    a^q ≤ R^(q-p) * a^p + R^(-(r-q)) * a^r := by
  have hq := hp.trans hpq
  have hr := hq.trans hqr
  rcases ha.eq_or_lt with e|h
  · rw [← e,zero_rpow hp.ne',zero_rpow hq.ne',zero_rpow hr.ne']
    simp
  rcases le_total a R with b|b
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (rpow_le_rpow ha b (sub_nonneg.mpr hpq.le)) (show 0 ≤ a^p by positivity))
    rw [← rpow_add h,sub_add_cancel]
  apply le_add_of_nonneg_of_le (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_nonpos hR b (neg_nonpos.mpr (sub_nonneg.mpr hqr.le))) (show 0 ≤ a^r by positivity))
  rw [← rpow_add h,neg_sub,sub_add_cancel]

theorem split (hp : 0 < p) (hpq : p < q) (hqr : q < r)
    (hR : 0 < R) (hf : InP p f) (hf' : InP r f) :
    InP q f ∧ moment q f ≤ R^(q-p)*moment p f + R^(-(r-q))*moment r f := by
  have hq := hp.trans hpq
  have i := ((mem_iff hp hf.aestronglyMeasurable).mp hf).const_mul (R^(q-p))
  have j := ((mem_iff (hq.trans hqr) hf'.aestronglyMeasurable).mp hf').const_mul (R^(-(r-q)))
  have b (x : X) := two_powers hp hpq hqr hR (norm_nonneg (f x))
  have hi : Integrable (fun x => ‖f x‖^q) := by
    apply (i.add j).mono' ((Real.continuous_rpow_const hq.le).comp_aestronglyMeasurable
      hf.aestronglyMeasurable.norm)
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact b x
  refine ⟨(mem_iff hq hf.aestronglyMeasurable).mpr hi,(integral_mono hi (i.add j) b).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add i j,integral_const_mul,integral_const_mul]
  rfl

end NonLocalLib.Application.C13.Compact
