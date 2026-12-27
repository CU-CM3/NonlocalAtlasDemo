module

public import NonLocalLib.Application.E3ExcessWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Finiteness and a lower bound for the actual scale integral
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Excess
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

variable {c τ ρ U G W P X h z : ℝ}
open E4.Bound

variable {θ α T₀ M₀ : ℝ}

variable {Y₀ : ℝ → ℝ}

theorem density_integrable (hr : 0 < r) (hr' : r ≤ R) (ha : 0 < a)
    (hm : Measurable Y₀) (hb : ∀ t ∈ Icc r R, 0 ≤ Y₀ t ∧ Y₀ t ≤ U) :
    IntervalIntegrable (densityAt Y₀ a r) volume r R := by
  have hu : IntegrableOn (fun _ => U/r) (Ioc r R) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr']
  have hh : Measurable (densityAt Y₀ a r) := by unfold densityAt;fun_prop
  apply Integrable.mono' hu hh.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have h₀ := hr.trans ht.1
  obtain ⟨hn,hle⟩ := hb t ⟨ht.1.le,ht.2⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (weight_pos hr h₀ hn a)]
  have h₁ := rpow_le_one (div_nonneg hr.le h₀.le) ((div_le_one h₀).mpr ht.1.le) ha.le
  exact (div_le_div_of_nonneg_right ((mul_le_of_le_one_left hn h₁).trans hle) h₀.le).trans
    (div_le_div_of_nonneg_left (hn.trans hle) hr ht.1.le)

theorem integrate_window (hr : 0 < r) (hR : 2*r ≤ R)
    (hW : 0 < W) (ha : 0 < a) (hY : ∀ t ∈ Icc r R, 0 ≤ Y₀ t)
    (h : ∀ t ∈ Icc r (2*r), Y₀ r ≤ W*Y₀ t)
    (hi : IntervalIntegrable (densityAt Y₀ a r) volume r R) :
    Y₀ r ≤ 2*W*2^a * (∫ t in r..R, densityAt Y₀ a r t) := by
  have hrr : r ≤ 2*r := by linarith
  have hr' := hrr.trans hR
  rw [intervalIntegral.integral_of_le hr']
  have hx : IntegrableOn (densityAt Y₀ a r) (Ioc r R) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr').mp hi
  have hs : Ioc r (2*r) ⊆ Ioc r R := Ioc_subset_Ioc le_rfl hR
  have hn : ∀ᵐ t ∂volume.restrict (Ioc r R), 0 ≤ densityAt Y₀ a r t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact weight_pos hr (hr.trans ht.1) (hY t ⟨ht.1.le,ht.2⟩) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hx hn (Eventually.of_forall hs)) (by positivity))
  have hj : IntegrableOn (fun _ => Y₀ r/r) (Ioc r (2*r)) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hh := setIntegral_mono_on hj ((hx.mono_set hs).const_mul (2*W*2^a)) measurableSet_Ioc
    (fun t ht => window_bound hr ht.1.le ht.2 hW ha (hY t ⟨ht.1.le,ht.2.trans hR⟩)
      (h t ⟨ht.1.le,ht.2⟩))
  rwa [setIntegral_const,Real.volume_real_Ioc,show 2*r-r = r by ring,max_eq_left hr.le,
    smul_eq_mul,mul_div_cancel₀ _ hr.ne',integral_const_mul] at hh

end NonLocalLib.Application.E3.Excess
