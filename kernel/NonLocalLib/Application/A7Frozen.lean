module

public import NonLocalLib.Application.A7Vanish
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Failure at zero logarithmic coefficient for every nonzero datum
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Fifth

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Kernel.Convolution
open Real Module
open scoped FourierTransform ComplexConjugate

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {J : X → ℝ} {a A t : ℝ}

def discrepancy (J : X → ℝ) (c : ℝ) (u : State X) (t : ℝ) :=
  ⨆ x, ‖density (loss J) (wave u) t x -
    density (heat 2 (logHeat c)) (wave u) (t * log t) x‖

def amplified (J : X → ℝ) (c : ℝ) (u : State X) (t : ℝ) :=
  (t * log t) ^ ((finrank ℝ X:ℝ)/2) * discrepancy J c u t

theorem frozen (u : State X) (t : ℝ) :
    density (heat 2 (logHeat 0)) (wave u) t = 𝓕⁻ (wave u) := by
  have he : profile (heat 2 (logHeat 0)) (wave u) t = wave u := by
    funext ξ
    simp [profile,heat,logHeat,coefficientInCycles]
  rw [density,he]

theorem observed {u : State X} (hi : Integrable (wave u)) (hu : u ≠ 0) :
    ∃ x, 0 < ‖𝓕⁻ (wave u) x‖ := by
  by_contra! hn
  apply hu
  apply Lp.ext
  have he := initial_heat 2 (logHeat 0) hi
  rw [frozen] at he
  filter_upwards [he,Lp.coeFn_zero ℝ 1 (volume : Measure X)] with x hx hz
  rw [hz,Pi.zero_apply]
  exact Complex.ofReal_eq_zero.mp (hx.symm.trans
    (norm_eq_zero.mp (le_antisymm (hn x) (norm_nonneg _))))

theorem frozen_gap (h : Law J) {u : State X} (hi : Integrable (wave u))
    (ht : 0 ≤ t) (x : X) :
    ‖𝓕⁻ (wave u) x‖ ≤ height J u t + discrepancy J 0 u t := by
  let M := ∫ ξ, ‖wave u ξ‖
  let U := density (loss J) (wave u) t
  let V := 𝓕⁻ (wave u)
  have hb : BddAbove (range fun y => ‖U y‖) :=
    ⟨M,by rintro _ ⟨y,rfl⟩; exact wave_cap h hi ht y⟩
  have hd : BddAbove (range fun y => ‖U y - V y‖) := by
    refine ⟨M+M,?_⟩
    rintro _ ⟨y,rfl⟩
    apply (norm_sub_le _ _).trans
    refine add_le_add (wave_cap h hi ht y) ?_
    unfold V
    rw [Real.fourierInv_eq_fourier_neg]
    exact Real.norm_fourier_le_integral_norm _ _
  rw [discrepancy,frozen]
  refine le_trans ?_ (add_le_add (le_ciSup hb x) (le_ciSup hd x))
  change ‖V x‖ ≤ ‖U x‖ + ‖U x - V x‖
  have he := norm_sub_norm_le (V x) (U x)
  rw [norm_sub_rev] at he
  linarith only [he]

theorem diverges [Nontrivial X] (h : Law J) {u : State X}
    (hi : Integrable (wave u)) (hu : u ≠ 0) :
    Tendsto (amplified J 0 u) atTop atTop := by
  obtain ⟨x,hx⟩ := observed hi hu
  have hd : 0 < (finrank ℝ X:ℝ)/2 := by
    have : 0 < finrank ℝ X := finrank_pos
    positivity
  have hl : Tendsto (fun t : ℝ => (t * log t) ^ ((finrank ℝ X:ℝ)/2)) atTop atTop :=
    (tendsto_rpow_atTop hd).comp (tendsto_id.atTop_mul_atTop₀ tendsto_log_atTop)
  apply tendsto_atTop_mono' atTop _ (hl.atTop_mul_const (half_pos hx))
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (extinction h hi).eventually (gt_mem_nhds (half_pos hx))] with t ht he
  have ht' := zero_lt_one.trans ht
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg (mul_nonneg ht'.le (log_pos ht).le) _)
  linarith only [he,frozen_gap h hi ht'.le x]

end NonLocalLib.Application.A7.Fifth
