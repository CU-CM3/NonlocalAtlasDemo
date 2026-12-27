module

public import NonLocalLib.Application.E6ChamberNegative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing bulk cost of the lower obstacle
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E5Harmonic E6Continue E6Continue.Spectral E5Physical Module
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {u v : Space E → ℝ} {f g w : E → ℝ}
    {P Q : Bulk (volume : Measure E)} {A D : Layer.Dir E hσ}
    {W : Sobolev E hσ} {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω

open E6Mild E6MildTests E5Tests
variable {L : Approximation W w}

theorem residual {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Z D : ℕ → H} {A : H} (hz : Tendsto Z atTop (𝓝 A))
    (hd : ∀ n, ‖D n‖^2 ≤ ⟪Z n,D n⟫)
    (ht : Tendsto (fun n => ⟪A,D n⟫) atTop (𝓝 0)) :
    Tendsto (fun n => ‖D n‖) atTop (𝓝 0) := by
  have hm (n) : ‖D n‖ ≤ ‖Z n‖ := by
    by_cases h : ‖D n‖ = 0
    · rw [h]; exact norm_nonneg _
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))
    rw [← sq]
    exact (hd n).trans (real_inner_le_norm _ _)
  have he := ((tendsto_iff_norm_sub_tendsto_zero.mp hz).mul hz.norm).add ht
  rw [zero_mul,zero_add] at he
  have hh : Tendsto (fun n => ‖D n‖^2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) he
    have h := (real_inner_le_norm (Z n - A) (D n)).trans
      (mul_le_mul_of_nonneg_left (hm n) (norm_nonneg _))
    rw [inner_sub_left] at h
    exact (hd n).trans (sub_le_iff_le_add.mp h)
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hh.sqrt

theorem negative_loss (hδ : 0 < δ) (hw : ∀ᵐ x, 0 ≤ w x) (L : Approximation W w) :
    Tendsto (fun n => ‖interior volume univ hσ (removed L δ n)‖) atTop (𝓝 0) := by
  choose D hd ht using fun n =>
    core_global (show Core univ (removed L δ n).val from (removed L δ n).property) hσ
  choose V hb hv using ht
  have hD n : ‖interior volume univ hσ (removed L δ n)‖ = ‖D n‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    exact (hd n).inner (hd n)
  simp_rw [hD]
  refine residual L.tend (fun n => ?_) ?_
  · rw [← hD,← (L.grad n).inner (hd n)]
    exact part_control hσ (L.a n) δ (L.d n)
  have he := negative_trace hδ hw L hv
  have hl : Tendsto (fun n => inverse E hσ (V n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr he
  have hh := ((tendsto_const_nhds (x := inverse E hσ W)).inner (𝕜 := ℝ) hl).const_mul
    (Column.cost hσ)
  rw [inner_zero_right,mul_zero] at hh
  exact hh.congr' (Eventually.of_forall fun n => by
    simp only [Layer.half_space W (hb n),inner_inverse])

end NonLocalLib.Application.E6Cylinder.Trajectories
