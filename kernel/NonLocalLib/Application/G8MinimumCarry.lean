module

public import NonLocalLib.Application.G8MinimumSlide
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Propagation of control along an interior translation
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

def budget (μ : Measure E) (Ω B : Set E) (f : E → ℝ) :=
  (∫ x in B, f x ^ 2 ∂μ) + ∫ x in Ω, ‖fderiv ℝ f x‖^2 ∂μ

def control (μ : Measure E) (Ω B U : Set E) :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ f : E → ℝ, ContDiff ℝ 1 f →
    (∫ x in U, f x ^ 2 ∂μ) ≤ L * budget μ Ω B f

def reached (μ : Measure E) (Ω B : Set E) (x : E) :=
  ∃ r : ℝ, 0 < r ∧ control μ Ω B (Ω ∩ ball x r)

variable {B : Set E} {x y : E}

theorem control.mono (h : control μ Ω B W) (hb : Bornology.IsBounded W)
    (hs : U ⊆ W) : control μ Ω B U := by
  obtain ⟨L,hL,H⟩ := h
  exact ⟨L,hL,fun f hf => (setIntegral_mono_set (compact_integral hb (hf.continuous.pow 2))
    (Eventually.of_forall fun _ => sq_nonneg _) hs.eventuallySubset).trans (H f hf)⟩

theorem reach_open (hb : Bornology.IsBounded Ω) : IsOpen {x | reached μ Ω B x} := by
  apply Metric.isOpen_iff.mpr
  rintro x ⟨r,hr,h⟩
  refine ⟨r,hr,fun y hy => ?_⟩
  obtain ⟨s,hs,hsub⟩ := Metric.isOpen_iff.mp isOpen_ball y hy
  exact ⟨s,hs,h.mono (hb.subset inter_subset_left)
    (inter_subset_inter_right _ hsub)⟩

theorem carry (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hy : reached μ Ω B y)
    (hr : 0 < r)
    (hi : ∀ z ∈ Ω ∩ ball x r, ∀ t ∈ Icc (0:ℝ) 1, z + t • (y-x) ∈ Ω) :
    reached μ Ω B x := by
  obtain ⟨s,hs,L,hL,H⟩ := hy
  let U := Ω ∩ ball x (min r s)
  have hi' (z) (hz : z ∈ U) := hi z ⟨hz.1,ball_subset_ball (min_le_left _ _) hz.2⟩
  have hd : ∀ z ∈ U, z + (y-x) ∈ Ω ∩ ball y s := by
    intro z hz
    refine ⟨by simpa using hi' _ hz 1 (right_mem_Icc.mpr zero_le_one),?_⟩
    rw [mem_ball,dist_eq_norm,show z + (y-x) - y = z-x by abel,← dist_eq_norm]
    exact lt_of_lt_of_le (mem_ball.mp hz.2) (min_le_right _ _)
  refine ⟨min r s,lt_min hr hs,2*L + 2 * ‖y-x‖^2,by positivity,?_⟩
  intro f hf
  apply (slide ho hb (ho.inter isOpen_ball) (ho.inter isOpen_ball) inter_subset_left hi' hd hf).trans
  rw [add_mul,mul_assoc (2:ℝ) L]
  have ht : (∫ x in Ω, ‖fderiv ℝ f x‖^2 ∂μ) ≤ budget μ Ω B f :=
    le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
  exact add_le_add (mul_le_mul_of_nonneg_left (H f hf) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * ‖y-x‖^2 by positivity))

end NonLocalLib.Application.G8.Balls.Variational
