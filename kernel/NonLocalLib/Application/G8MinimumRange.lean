module

public import NonLocalLib.Application.G8MinimumAdmissible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closedness of the attainable gradients under fixed data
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

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set X} {P : X →L[ℝ] Y} {C : ℝ}

theorem closed_image (hc : IsClosed A)
    (h : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ C * ‖P x - P y‖) :
    IsClosed (P '' A) := by
  apply isClosed_of_closure_subset
  intro w hw
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp hw
  choose x hx he using hv
  have hm : Tendsto (fun i : ℕ × ℕ => C * ‖v i.1 - v i.2‖)
      (atTop ×ˢ atTop) (𝓝 0) := by
    have h1 : Tendsto (fun i : ℕ × ℕ => v i.1) (atTop ×ˢ atTop) (𝓝 w) := ht.comp tendsto_fst
    have h2 : Tendsto (fun i : ℕ × ℕ => v i.2) (atTop ×ˢ atTop) (𝓝 w) := ht.comp tendsto_snd
    have h3 := (h1.sub h2).norm.const_mul C
    rw [sub_self,norm_zero,mul_zero] at h3
    exact h3
  have hC : CauchySeq x := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    have hj : Tendsto (fun i : ℕ × ℕ => C * ‖v i.1 - v i.2‖) atTop (𝓝 0) := by
      rwa [← prod_atTop_atTop_eq]
    apply squeeze_zero (fun i => dist_nonneg) _ hj
    intro i
    rw [dist_eq_norm,← he,← he]
    exact h _ (hx _) _ (hx _)
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨z,hc.mem_of_tendsto hz (Eventually.of_forall hx),?_⟩
  apply tendsto_nhds_unique (P.continuous.continuousAt.tendsto.comp hz)
  exact ht.congr' (Eventually.of_forall fun n => (he n).symm)

end NonLocalLib.Application.G8.Balls.Variational
