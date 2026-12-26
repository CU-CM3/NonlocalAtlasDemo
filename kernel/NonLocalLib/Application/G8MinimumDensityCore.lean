module

public import NonLocalLib.Application.G8MinimumTruncate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth density in the unweighted graph norm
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

variable [μ.IsAddHaarMeasure]

theorem smooth_core (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (H : H1 μ Ω u G) : smoothH μ Ω u G := by
  intro ε hε
  obtain ⟨f,hf,hv,hg,h₁,h₂⟩ := H.approx
  have ht := h₁.add h₂
  rw [add_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < ε/4))).exists
  let J := jetError (fun _ => 1) u G (f n)
  have hJ : IntegrableOn J Ω μ := by
    unfold J jetError
    simp only [one_mul]
    exact (H.value.sub (hv n)).integrable_sq.add (H.grad.sub (hg n)).norm.integrable_sq
  have hsmall : (∫ x in Ω, J x ∂μ) < ε/4 := by
    unfold J jetError
    simp only [one_mul]
    change (∫ x in Ω, (u - f n) x ^ 2 + ‖(G - fderiv ℝ (f n)) x‖^2 ∂μ) < _
    rw [integral_add (H.value.sub (hv n)).integrable_sq (H.grad.sub (hg n)).norm.integrable_sq]
    exact hn
  have hδ : Tendsto (fun t : ℝ => μ.real Ω * (4*t^2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => μ.real Ω * (4*t^2)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨δ,hd,hδ'⟩ := (eventually_mem_nhdsWithin.and
    (hδ.eventually (gt_mem_nhds (half_pos hε)))).exists
  obtain ⟨g,hg',he⟩ := smooth_on_set μ hb (hf n) (show 0 < δ from hd)
  let _ : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hi := integrable_const (μ := μ.restrict Ω) (4*δ^2)
  refine ⟨g,hg',lt_of_le_of_lt (integral_mono_ae (ordinary_error ho hb H hg')
    ((hJ.const_mul 2).add hi) ?_) ?_⟩
  · filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact smooth_error (he x hx)
  simp only [Pi.add_apply]
  rw [integral_add (hJ.const_mul 2) hi,integral_const_mul,setIntegral_const,smul_eq_mul]
  change μ.real Ω * (4*δ^2) < ε / 2 at hδ'
  linarith

end NonLocalLib.Application.G8.Balls.Variational
