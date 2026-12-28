module

public import NonLocalLib.Application.I6FifthFacets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary measure and segment measure for the full finite cover
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
namespace Facets
variable {α : Type*} [Fintype α] (V : Facets T α)

variable {δ : ℝ}

def surface := ∑ i, (V.S i).face

def rays (δ : ℝ) := ∑ i, (V.S i).stream δ

instance surface_finite : IsFiniteMeasure V.surface := by unfold surface; infer_instance

theorem boundary : ∀ᵐ x ∂V.surface, x ∈ frontier (body T) := by
  rw [surface,← Measure.sum_fintype,Measure.ae_sum_iff]
  exact fun i => (V.S i).face_ae.mono fun _ hx => (V.chart i).frontier_patch hx

theorem entry {g : Plane d → ℝ} (hg : Continuous g) (δ : ℝ) :
    Integrable (fun z => g z.1) (V.rays δ) ∧
      (∫ z, g z.1 ∂V.rays δ) = ∫ x, g x ∂V.surface := by
  have hi : ∀ i ∈ (Finset.univ : Finset α), Integrable (fun z => g z.1) ((V.S i).stream δ) :=
    fun i _ => ((V.S i).start hg δ).1
  have hf : ∀ i ∈ (Finset.univ : Finset α), Integrable g (V.S i).face := by
    intro i _
    have h : IntegrableOn g (V.S i).patch (V.S i).face :=
      hg.continuousOn.integrableOn_compact (V.S i).compact
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (V.S i).face_ae] at h
  rw [rays,surface,integral_finsetSum_measure hi,integral_finsetSum_measure hf]
  exact ⟨integrable_finsetSum_measure.mpr hi,Finset.sum_congr rfl fun i _ =>
    ((V.S i).start hg δ).2⟩

theorem streams {g : Plane d → ℝ} (hg : Continuous g) (hδ : 0 ≤ δ) :
    Integrable (sample g) (V.rays δ) ∧
      δ * (∫ z, sample g z ∂V.rays δ) = ∑ i, ∫ x in (V.S i).tube δ, g x := by
  have hi : ∀ i ∈ (Finset.univ : Finset α), Integrable (sample g) ((V.S i).stream δ) :=
    fun i _ => ((V.S i).stream_volume hg hδ).1
  rw [rays,integral_finsetSum_measure hi,Finset.mul_sum]
  exact ⟨integrable_finsetSum_measure.mpr hi,Finset.sum_congr rfl fun i _ =>
    ((V.S i).stream_volume hg hδ).2⟩

theorem speeds (hδ : 0 ≤ δ) {L : ℝ} (hl : (∑ i, ‖(V.S i).v‖) ≤ L) :
    ∀ᵐ z ∂V.rays δ, ‖z.2‖ ≤ L * δ := by
  rw [rays,← Measure.sum_fintype,Measure.ae_sum_iff]
  intro i
  apply (ae_map_iff ((V.S i).entry_cont δ).measurable.aemeasurable
    (isClosed_le continuous_snd.norm continuous_const).measurableSet).mpr
  refine Eventually.of_forall fun _ => ?_
  change ‖δ • (V.S i).v‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg hδ,mul_comm]
  exact mul_le_mul_of_nonneg_right ((Finset.single_le_sum (f := fun j => ‖(V.S j).v‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans hl) hδ

#print axioms streams
#print axioms entry

end Facets

end NonLocalLib.Application.I6.Graded.Fifth
