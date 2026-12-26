module

public import NonLocalLib.Application.E6JetsSums
public import NonLocalLib.Application.E6JetsBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Convergence of every physical component for the same sequence of tensor approximants
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Jets

open E5Harmonic E5Physical Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {F : E × ℝ → ℝ} {r R σ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}

omit [Nontrivial E] in
theorem component_limit (hσ : σ ∈ Ioo (0:ℝ) 2) (hR : 0 < R) (hd : ContDiff ℝ 1 F)
    {a : ℕ → SumTest E} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hn : ∀ n, 0 ≤ e n)
    (hs : ∀ n z, z ∉ Metric.closedBall 0 R → jetSum E (a n) z - jet F z = 0)
    (hb : ∀ n z, ‖jetSum E (a n) z - jet F z‖ ≤ e n) (i : Label E) :
    ∃ V : Scalar E, ⇑V =ᵐ[cylinder E] physical σ F (basis E i) ∧
      Tendsto (fun n => read i (Layer.realSum E hσ (a n))) atTop (𝓝 V) := by
  obtain ⟨D,hD,hD'⟩ := envelope (E := E) hσ hR
  have ht := he.mul_const ‖basis E i‖
  rw [zero_mul] at ht
  apply scalar_limit hD (physical_meas hd _).aestronglyMeasurable ht
  intro n
  filter_upwards [sum_gradient hσ (a n) i] with z hz
  rw [hz,physical,← mul_sub]
  let L := jetSum E (a n) z - jet F z
  change ‖Column.weight σ z.2 * L.2 (basis E i)‖ ≤ _
  by_cases h : z ∈ Metric.closedBall 0 R
  · have hl : ‖L.2‖ ≤ e n := (norm_snd_le L).trans (hb n z)
    rw [hD' z h,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((L.2.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hl (norm_nonneg _))) (norm_nonneg _)
  have hz' : L = 0 := hs n z h
  rw [hz',Prod.snd_zero,zero_apply,mul_zero,norm_zero]
  exact mul_nonneg (mul_nonneg (hn n) (norm_nonneg _)) (norm_nonneg _)

omit [Nontrivial E] in
theorem field_limit {A : ℕ → E5Physical.Field E} {V : Label E → Scalar E}
    (h : ∀ i, Tendsto (fun n => read i (A n)) atTop (𝓝 (V i))) :
    ∃ B : E5Physical.Field E, (∀ i, read i B = V i) ∧ Tendsto A atTop (𝓝 B) := by
  let B : E5Physical.Field E := WithLp.toLp 2 (V none,WithLp.toLp 2 (fun i => V (some i)))
  refine ⟨B,fun i => by cases i <;> rfl,?_⟩
  have hs : Tendsto (fun n i => read (some i) (A n)) atTop (𝓝 fun i => V (some i)) :=
    tendsto_pi_nhds.mpr fun i => h (some i)
  have ht := (PiLp.continuous_toLp 2 (fun _ : Fin (finrank ℝ E) => Scalar E)).continuousAt.tendsto.comp hs
  exact (WithLp.prod_continuous_toLp 2 (Scalar E) _).continuousAt.tendsto.comp
    ((h none).prodMk_nhds ht)

#print axioms component_limit
#print axioms field_limit

end Jets

end NonLocalLib.Application.E6Continue
