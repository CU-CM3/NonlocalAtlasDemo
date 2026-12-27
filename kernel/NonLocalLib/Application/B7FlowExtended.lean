module

public import NonLocalLib.Application.B7FlowDensity
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Extended-valued kernels and the local moment condition
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)
local notation "X" => Lp ℝ 2 (volume : Measure E)
local notation "Y" => Lp ℝ 2 (Measure.prod (volume : Measure E) (volume : Measure E))

open C7Graph C7Comparison C7Forms
variable {d : Data E ℝ} {C D : ℝ}

open B7Cancellation
open scoped ContDiff

variable {Ω : Set E} {k a q : E × E → ℝ} {φ : E → ℝ}

variable {s r p : E × E → ℝ≥0∞}

def Off (s : E × E → ℝ≥0∞) :=
  ∀ᵐ z ∂ν, z.1 ≠ z.2 → s z ≠ ⊤

def trunc (z : E × E) := ENNReal.ofReal (min 1 (‖z.1-z.2‖^2))

def Moment (s : E × E → ℝ≥0∞) :=
  ∀ K : Set E, IsCompact K → (∫⁻ x in K, ∫⁻ y, trunc (x,y) * s (x,y)) < ⊤

def realPart (s : E × E → ℝ≥0∞) (z : E × E) := (s z).toReal

theorem Moment.real (h : Moment s) : LocalMoment (realPart s) := by
  intro K hc
  refine lt_of_le_of_lt (lintegral_mono fun x => lintegral_mono fun y => ?_) (h K hc)
  rw [moment,ENNReal.ofReal_mul (le_min zero_le_one (sq_nonneg _))]
  exact mul_le_mul_right ENNReal.ofReal_toReal_le _

theorem Moment.off (h : Moment s) (hm : Measurable s) : Off s := by
  have he : Measurable (fun z : E × E => trunc z * s z) := by
    unfold trunc; fun_prop
  have h₁ (n : ℕ) : ∀ᵐ z ∂ν, z.1 ∈ closedBall (0:E) n → trunc z * s z < ⊤ := by
    let K := closedBall (0:E) n
    have hK : IsCompact K := isCompact_closedBall _ _
    have hf : (∫⁻ z, trunc z * s z ∂(volume.restrict K).prod volume) < ⊤ := by
      rw [lintegral_prod _ he.aemeasurable]
      exact h K hK
    have ha := ae_lt_top he hf.ne
    rw [Measure.restrict_prod_eq_prod_univ] at ha
    filter_upwards [(ae_restrict_iff' (hK.measurableSet.prod MeasurableSet.univ)).mp ha] with z hz
    exact fun h₀ => hz ⟨h₀,mem_univ _⟩
  filter_upwards [ae_all_iff.mpr h₁] with z hz
  intro hne hs
  obtain ⟨n,hn⟩ := exists_nat_gt (dist z.1 0)
  have ht : trunc z ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (lt_min one_pos (sq_pos_of_ne_zero
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))))).ne'
  exact (hz n (mem_closedBall.mpr hn.le)).ne (ENNReal.mul_eq_top.mpr (Or.inl ⟨ht,hs⟩))

def squared (s : E × E → ℝ≥0∞) (u : E → ℝ) :=
  ∫⁻ z, ENNReal.ofReal ((u z.1-u z.2)^2) * s z ∂ν

theorem squared_eq (h : Off s) (u : E → ℝ) :
    squared s u = ∫⁻ z, ENNReal.ofReal (((scalar Ω (realPart s) a q).grad
      (realPart s) u z)^2) ∂ν := by
  apply lintegral_congr_ae
  filter_upwards [h] with z hz
  rw [Data.grad,increment,mul_pow,sq_sqrt (show 0 ≤ realPart s z from ENNReal.toReal_nonneg)]
  by_cases hd : z.1 = z.2
  · simp [hd]
  rw [mul_comm (realPart s z),ENNReal.ofReal_mul (sq_nonneg _),realPart,ENNReal.ofReal_toReal (hz hd)]

end NonLocalLib.Application.B7.Flow
