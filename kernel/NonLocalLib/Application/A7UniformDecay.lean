module

public import NonLocalLib.Application.A7Peak
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Sharp leading constant and a bound at every positive time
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

def height (J : X → ℝ) (u : State X) (t : ℝ) :=
  ⨆ x, ‖density (loss J) (wave u) t x‖

theorem wave_cap (h : Law J) {u : State X} (hi : Integrable (wave u))
    (ht : 0 ≤ t) (x : X) :
    ‖density (loss J) (wave u) t x‖ ≤ ∫ ξ, ‖wave u ξ‖ := by
  rw [density,Real.fourierInv_eq_fourier_neg]
  apply (Real.norm_fourier_le_integral_norm _ _).trans
  apply integral_mono (profile_integrable h.continuous.measurable h.loss_nonneg hi ht).norm hi.norm
  intro ξ
  change ‖profile (loss J) (wave u) t ξ‖ ≤ ‖wave u ξ‖
  rw [profile,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (h.loss_nonneg ξ) ht)))

theorem height_limit {u : State X} (h : Law J) (hi : Integrable (wave u))
    {m : ℝ} (hp : Asymptotic J a A u m) :
    Tendsto (fun t => t ^ ((finrank ℝ X:ℝ)/a) * height J u t) atTop
      (𝓝 (|m| * ‖attractor a A (0:X)‖)) := by
  have hl := profile_distance hp 0
  simp only [Complex.ofReal_zero,zero_mul,sub_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  let c := t ^ ((finrank ℝ X:ℝ)/a)
  have hc : 0 < c := Real.rpow_pos_of_pos ht _
  let f (x : X) := ‖density (loss J) (wave u) t x‖
  have hb : BddAbove (range f) :=
    ⟨_,by rintro _ ⟨x,rfl⟩; exact wave_cap h hi ht.le x⟩
  have hs : Function.Surjective (fun x : X => zoom a t • x) :=
    fun y => ⟨(zoom a t)⁻¹ • y,smul_inv_smul₀ (zoom_pos a ht).ne' y⟩
  have he (x : X) : ‖rescaled J a u t x‖ = c * f (zoom a t • x) :=
    (norm_smul _ _).trans (congrArg (· * f (zoom a t • x)) (Real.norm_of_nonneg hc.le))
  simp_rw [he]
  have hr : range (fun x : X => c * f (zoom a t • x)) = range (fun x => c * f x) :=
    hs.range_comp (g:=fun x => c * f x)
  change sSup _ = c * ⨆ x, f x
  rw [hr]
  exact ((OrderIso.mulLeft₀ c hc).map_ciSup hb).symm

theorem uniform_decay (ha : 0 < a) {u : State X} (h : Law J) (hi : Integrable (wave u))
    {m : ℝ} (hp : Asymptotic J a A u m) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → height J u t ≤ C / t ^ ((finrank ℝ X:ℝ)/a) := by
  let B := |m| * ‖attractor a A (0:X)‖ + 1
  have hb : 0 < B := by unfold B; positivity
  let M := ∫ ξ, ‖wave u ξ‖
  let r := (finrank ℝ X:ℝ)/a
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((height_limit h hi hp).eventually
    (gt_mem_nhds (show |m| * ‖attractor a A (0:X)‖ < B from lt_add_one _)))
  refine ⟨max B (T^r * M),lt_of_lt_of_le hb (le_max_left _ _),?_⟩
  intro t ht
  rw [le_div_iff₀ (Real.rpow_pos_of_pos ht _),mul_comm]
  rcases le_total T t with h₁|h₁
  · exact (hT t h₁).le.trans (le_max_left _ _)
  have hu : height J u t ≤ M := ciSup_le (wave_cap h hi ht.le)
  have hm : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  exact (mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg ht.le _)).trans
    ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.le h₁
      (show 0 ≤ r by unfold r; positivity)) hm).trans (le_max_right _ _))

end NonLocalLib.Application.A7.Fifth
