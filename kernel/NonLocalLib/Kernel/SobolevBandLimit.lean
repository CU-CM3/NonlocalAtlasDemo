module

public import NonLocalLib.Kernel.SobolevWeak
public import NonLocalLib.Kernel.SobolevBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Strong convergence on a pair of finite windows

On a finite spectral band the inverse Fourier transform is a bounded
evaluation. Dominated convergence on the physical window upgrades weak
convergence on the full L² ball to norm convergence after both cutoffs.
-/

@[expose] public section
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution Real Set Filter Topology
open scoped SchwartzMap ComplexConjugate ENNReal
namespace NonLocalLib.Kernel.FractionalObservation
open RadialDerivative
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} {U W : Set E}

open scoped Classical

def window (U W : Set E) : Data E →L[ℂ] Data E :=
  (cut U).comp ((fourierInvCLM ℂ (Data E)).comp (cut W))

theorem window_limit (ho : MeasurableSet U) (hu : volume U ≠ ∞)
    (hw : MeasurableSet W) (hf : volume W ≠ ∞)
    {u : ℕ → Data E} (h : ∀ i, ‖u i‖ ≤ 1) {x : Data E} (hx : ‖x‖ ≤ 1)
    (ht : ∀ y, Tendsto (fun i => inner ℂ y (u i)) atTop (𝓝 (inner ℂ y x))) :
    Tendsto (fun i => window U W (u i)) atTop (𝓝 (window U W x)) := by
  obtain ⟨v,c,hc,hv,he⟩ := band_probe hw hf
  have point (y : Data E) : ∀ᵐ z, window U W y z =
      if z ∈ U then inner ℂ (v z) y else 0 := by
    filter_upwards [cut_ae ho (𝓕⁻ (cut W y) : Data E),he y] with z hz he'
    change cut U (𝓕⁻ (cut W y) : Data E) z = _
    rw [hz,he']
  let d := fun i => window U W (u i) - window U W x
  have pair (i : ℕ) : ∀ᵐ z, d i z =
      if z ∈ U then inner ℂ (v z) (u i - x) else 0 := by
    filter_upwards [point (u i),point x,Lp.coeFn_sub (window U W (u i))
      (window U W x)] with z h₁ h₂ h₃
    simp only [d,h₃,Pi.sub_apply,h₁,h₂,inner_sub_right]
    split <;> simp
  let F := fun i z => ‖d i z‖^2
  let B := U.indicator fun _ => (c * 2)^2
  have hB : Integrable B volume := (integrableOn_const hu).integrable_indicator ho
  have hb (i : ℕ) : ∀ᵐ z, ‖F i z‖ ≤ B z := by
    filter_upwards [pair i] with z hz
    unfold F B
    by_cases hp : z ∈ U
    · rw [hz,ite_eq_left hp,Set.indicator_of_mem hp,Real.norm_of_nonneg (sq_nonneg _)]
      have hs : ‖u i - x‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [h i])
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
        (mul_le_mul (hv z) hs (norm_nonneg _) hc)) _
    · simp [hz,hp]
  have he' : ∀ᵐ z, Tendsto (fun i => F i z) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [ae_all_iff.mpr pair] with z hz
    by_cases hp : z ∈ U
    · simpa only [F,hz,ite_eq_left hp,inner_sub_right,sub_self,norm_zero,
        zero_pow (by decide : (2:ℕ) ≠ 0)] using
        (((ht (v z)).sub (tendsto_const_nhds (x := inner ℂ (v z) x))).norm.pow 2)
    · simp [F,hz,hp]
  have hi := tendsto_integral_of_dominated_convergence (F := F) (f := fun _ => (0:ℝ)) B
    (fun i => by
      have hm := (Lp.aestronglyMeasurable (d i)).norm
      simp only [F,sq]
      exact hm.mul hm) hB hb he'
  have eq (i : ℕ) : (∫ z, F i z) = ‖d i‖^2 := by
    rw [← real_inner_self_eq_norm_sq (d i),L2.inner_def]
    simp only [real_inner_self_eq_norm_sq,F]
  rw [integral_zero] at hi
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (show Tendsto (fun i => Real.sqrt (∫ z, F i z)) atTop (𝓝 0) by
    simpa using hi.sqrt).congr' ?_
  filter_upwards with i
  rw [eq,Real.sqrt_sq (norm_nonneg _)]

#print axioms window_limit

end NonLocalLib.Kernel.FractionalObservation
