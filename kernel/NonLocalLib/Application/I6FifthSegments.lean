module

public import NonLocalLib.Application.I6FifthFibre
public import NonLocalLib.Application.I6FifthBoundaryMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrating the entry, bulk and cutoff bounds for straight segments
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

namespace Hub
variable (P : Hub T)

variable {δ K L : ℝ} [NeZero d]

def segments (δ : ℝ) := P.surface.map (P.ray δ)

theorem along {f : Ray d → ℝ} (hc : Continuous f) (δ : ℝ) :
    Integrable f (P.segments δ) ∧
      (∫ z, f z ∂P.segments δ) = ∫ x, f (P.ray δ x) ∂P.surface := by
  have hm := (P.ray_cont δ).measurable.aemeasurable (μ := P.surface)
  rw [segments,integrable_map_measure hc.aestronglyMeasurable hm]
  exact ⟨P.surface_integrable (hc.comp (P.ray_cont δ)),integral_map hm hc.aestronglyMeasurable⟩

theorem starts {g : Plane d → ℝ} (hg : Continuous g) (δ : ℝ) :
    Integrable (fun z => g z.1) (P.segments δ) ∧
      (∫ z, g z.1 ∂P.segments δ) = ∫ x, g x ∂P.surface := P.along (hg.comp continuous_fst) δ

theorem bulk {g : Plane d → ℝ} (hg : Continuous g) (hp : ∀ x, 0 ≤ g x)
    (hδ : δ ∈ Ioc (0:ℝ) 1) (hL : 2/floorWt d ≤ L) :
    Integrable (sample g) (P.segments δ) ∧
      δ * (∫ z, sample g z ∂P.segments δ) ≤ L * ∫ x, g x ∂baseVol T := by
  obtain ⟨hi,he⟩ := P.along (sample_cont hg) δ
  refine ⟨hi,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right hL (integral_nonneg hp))
  obtain ⟨hi',he'⟩ := P.polar hg
  rw [he,he',← integral_const_mul,← integral_const_mul]
  exact integral_mono ((P.surface_integrable ((sample_cont hg).comp
    (P.ray_cont δ))).const_mul _) (hi'.const_mul _) (P.lower_fibre hg hp hδ)

theorem cover {g : Plane d → ℝ} (hg : Continuous g) (hp : ∀ x, 0 ≤ g x)
    (hδ : δ ∈ Ioc (0:ℝ) 1) (b : Band P K δ) (hL : d*K/2 ≤ L) :
    (∫ x, mask b.p δ x * g x ∂baseVol T) ≤ L * δ * ∫ z, sample g z ∂P.segments δ := by
  have hn : 0 ≤ ∫ z, sample g z ∂P.segments δ :=
    integral_nonneg fun _ => integral_nonneg fun _ => hp _
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL hδ.1.le) hn)
  obtain ⟨hi,he⟩ := P.polar (g := fun x => mask b.p δ x * g x) ((mask_cont b.p δ).mul hg)
  rw [he,(P.along (sample_cont hg) δ).2,← integral_const_mul]
  exact integral_mono_ae hi ((P.surface_integrable
    ((sample_cont hg).comp (P.ray_cont δ))).const_mul _)
    (P.support.mono fun _ hz => P.upper_fibre hg hp hδ b hz)

#print axioms bulk
#print axioms cover

end Hub

end NonLocalLib.Application.I6.Graded.Fifth
