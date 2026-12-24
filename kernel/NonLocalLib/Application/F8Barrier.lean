module

public import NonLocalLib.Application.F8Layer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F8 · Energy estimate for the radial comparison profile
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F8Barrier
open MeasureTheory Set Metric NonLocalLib.Kernel NonLocalLib.Kernel.LocalFatou
open NonLocalLib.Kernel.PhaseLimit NonLocalLib.Application.F8 NonLocalLib.Application.F8Radial NonLocalLib.Application.F8Layer
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s ε : ℝ} {W : ℝ → ℝ} {Ω : Set E}

theorem coeff_nonneg (Ω : Set E) (s : ℝ) (z : E × E) : 0 ≤ coefficient Ω s z := by
  unfold coefficient Fractional.weight
  split_ifs <;> positivity

theorem coeff_le (Ω : Set E) (s : ℝ) (z : E × E) :
    coefficient Ω s z ≤ Fractional.weight (2*s) (z.1-z.2) := by
  have hn : 0 ≤ Fractional.weight (2*s) (z.1-z.2) := by unfold Fractional.weight; positivity
  unfold coefficient
  split_ifs <;> linarith

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

def J (Ω : Set E) (s ε : ℝ) (W : ℝ → ℝ) (u : E → ℝ) :=
  ENNReal.ofReal (ε^(2*s)) * pairs volume (coefficient Ω s) u +
    potential (volume.restrict Ω) W u

theorem ramp_pairs (hs : 0 < s) (hs' : s < 1) (he : 0 < ε) (he' : ε ≤ 1) (Ω : Set E) :
    pairs volume (coefficient Ω s) (ramp ε) ≤
      ENNReal.ofReal (constant E * (polar E * primitive s ε)) := by
  let F (x y : E) := ENNReal.ofReal (Fractional.weight (2*s) (x-y) *
    (ramp ε x - ramp ε y)^2)
  have hm : Measurable (ramp ε : E → ℝ) := (lip he).continuous.measurable
  have hF : Measurable (Function.uncurry F) := by
    unfold F Fractional.weight Function.uncurry
    fun_prop
  have hx : (∫⁻ z, Function.uncurry F z ∂volume.prod volume) =
      ∫⁻ y, ∫⁻ x, F x (x+y) := by
    rw [lintegral_prod _ hF.aemeasurable, lintegral_lintegral_swap (μ := volume)
      (f := fun y x => F x (x+y)) (by unfold F Function.uncurry Fractional.weight; fun_prop)]
    apply lintegral_congr
    intro x
    exact (lintegral_add_left_eq_self (F x) x).symm
  refine le_trans (b := ∫⁻ z, Function.uncurry F z ∂volume.prod volume)
    (lintegral_mono fun z => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (coeff_le Ω s z) (sq_nonneg _))) ?_
  rw [hx, ENNReal.ofReal_mul constant_nonneg, ← integral_cost hs hs' he he',
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono (fun z => ?_)
  have hW : 0 ≤ Fractional.weight (2*s) z := by unfold Fractional.weight; positivity
  have hw (x : E) : Fractional.weight (2*s) (x-(x+z)) = Fractional.weight (2*s) z := by
    simp [Fractional.weight]
  simp only [F, hw, ENNReal.ofReal_mul hW]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm, ← ENNReal.ofReal_mul
    constant_nonneg]
  exact mul_le_mul_right (translation he he' z) _

theorem ramp_potential (he : 0 < ε) (he' : ε ≤ 1) (Ω : Set E)
    (h₁ : W 1 = 0) (h₂ : W (-1) = 0)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ a ∈ Icc (-1:ℝ) 1, W a ≤ B) :
    potential (volume.restrict Ω) W (ramp ε) ≤ ENNReal.ofReal (B * (surface E * ε)) := by
  let A := ball (0:E) (1+ε) \ ball 0 1
  have hA : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  have hm : volume A ≤ ENNReal.ofReal (surface E * ε) := by
    simpa [A] using shell (E := E) (a := 1) (b := 1+ε) zero_le_one
      (by linarith) (by linarith)
  rw [ENNReal.ofReal_mul hB]
  refine le_trans (setLIntegral_le_lintegral _ _) ?_
  refine le_trans ?_ (mul_le_mul_right hm _)
  rw [← lintegral_indicator_const hA]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    exact ENNReal.ofReal_le_ofReal (hb _ (bound ε x))
  rw [indicator_of_notMem hx]
  by_cases h : ‖x‖ < 1+ε
  · have h' : x ∈ ball (0:E) 1 := by
      by_contra hn
      exact hx ⟨by simpa using h,hn⟩
    rw [mem_ball, dist_zero_right] at h'
    simp [inner he h'.le,h₂]
  simp [outer he (le_of_not_gt h),h₁]

theorem uniform (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hs : 0 < s) (hs' : s < 1) (hw : Continuous W)
    (h₁ : W 1 = 0) (h₂ : W (-1) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ Real.exp (-1) →
      ∀ Ω : Set E, J Ω s ε W (ramp ε) ≤ ENNReal.ofReal (C * renormalizer s ε) := by
  obtain ⟨A,hA,H⟩ := normalization hs hs'
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).image hw).bddAbove
  have hb : ∀ a ∈ Icc (-1:ℝ) 1, W a ≤ B := fun a ha => hB ⟨a,ha,rfl⟩
  have hB' : 0 ≤ B := h₁ ▸ hb 1 (by norm_num)
  have hP : 0 ≤ polar E := by unfold polar; positivity
  have hV := constant_nonneg (E := E)
  have hS := surface_nonneg (E := E)
  refine ⟨constant E * polar E * A + B * surface E, by positivity, ?_⟩
  intro ε he he' Ω
  have he₁ : ε ≤ 1 := he'.trans (Real.exp_le_one_iff.mpr (by norm_num))
  obtain ⟨hK,hL,hR⟩ := H ε he he'
  unfold J
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ((mul_le_mul_right (ramp_pairs hs hs' he he₁ Ω) _).trans ?_)
    ((ramp_potential he he₁ Ω h₁ h₂ hB' hb).trans ?_)
  · rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = constant E * polar E * (ε^(2*s) * primitive s ε) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hK (mul_nonneg hV hP)).trans_eq (by ring)
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left hL (mul_nonneg hB' hS)

end NonLocalLib.Application.F8Barrier
