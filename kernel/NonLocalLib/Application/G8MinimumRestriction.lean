module

public import NonLocalLib.Application.G8MinimumWeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restriction and subtraction in the ordinary Sobolev graph
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}


open scoped ContDiff
variable {γ : E → ℝ} {a b s L R : ℝ} {ι : Type*} {p : ι → E}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem restrict_h (H : H1 μ Ω u G) (hs : U ⊆ Ω) :
    H1 μ U u G := by
  obtain ⟨f,hf,hv,hg,h₁,h₂⟩ := H.approx
  refine ⟨restrict_square H.value hs,restrict_square H.grad hs,f,hf,
    fun n => restrict_square (hv n) hs,fun n => restrict_square (hg n) hs,?_,?_⟩
  · apply squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) _ h₁
    exact fun n => setIntegral_mono_set (H.value.sub (hv n)).integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ h => hs h)
  · apply squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) _ h₂
    exact fun n => setIntegral_mono_set (H.grad.sub (hg n)).norm.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ h => hs h)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem restrict_w (H : Weighted μ Ω γ u G) (hs : U ⊆ Ω) :
    Weighted μ U γ u G :=
  ⟨restrict_h H.toH1 hs,H.nonneg.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl)),
    H.integrable.mono_set hs⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem subtract_h (H : H1 μ Ω u G) {w : E → ℝ} (hw : ContDiff ℝ 1 w)
    (v : MemLp w 2 (μ.restrict Ω)) (g : MemLp (fderiv ℝ w) 2 (μ.restrict Ω)) :
    H1 μ Ω (fun x => u x - w x) (fun x => G x - fderiv ℝ w x) := by
  obtain ⟨f,hf,hv,hg,h₁,h₂⟩ := H.approx
  have h (n : ℕ) : fderiv ℝ (fun x => f n x - w x) =
      fun x => fderiv ℝ (f n) x - fderiv ℝ w x :=
    funext fun x => fderiv_sub ((hf n).differentiable_one x) (hw.differentiable_one x)
  refine ⟨H.value.sub v,H.grad.sub g,fun n x => f n x - w x,fun n => (hf n).sub hw,
    fun n => (hv n).sub v,fun n => by rw [h]; exact (hg n).sub g,?_,?_⟩
  · simpa only [sub_sub_sub_cancel_right] using h₁
  · simp only [h,sub_sub_sub_cancel_right]
    exact h₂

end NonLocalLib.Application.G8.Balls.Variational
