module
public import NonLocalLib.Kernel.SecantTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower bound for the complement in one column of a transverse graph
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {L K σ δ η ε t s u : ℝ} {P : Set E} {z y : Screen e}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem column_complement (he : ‖e‖ = 1) (hσ : σ = 1 ∨ σ = -1)
    (ha : 0 < σ*⟪n,e⟫) (hL : 0 < L) (hη : 0 < η) (hr : 0 < r) (hδ : (1+L)*r < δ)
    (hg : graphControl J e L) (hx : point e z t ∈ J)
    (hf : ∀ v ∈ J, dist v (point e z t) ≤ L*r →
        |⟪n,v-point e z t⟫| ≤ η * (σ*⟪n,e⟫) * r)
    (y : Screen e) (hy : y ∈ footprint J P e σ δ ∩ closedBall z r) :
    ENNReal.ofReal ((2-2*η)*r) ≤ volume (chord
      (screenBox e z t r \ (capRegion (point e z t) n r ∩ Pᶜ)) e y) := by
  obtain ⟨⟨u,hu,hp⟩,hy⟩ := hy
  have hd := (hg z y t u hx hu).trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) hL.le)
  refine (interval_outside t u hr hη).trans (measure_mono_ae ?_)
  filter_upwards [hp] with s hs hv
  refine ⟨?_,fun hh => ?_⟩
  · simp only [screenBox,mem_ofPred_eq,height he,screen_point]
    exact ⟨hv.1,hy⟩
  · have ht := transverse_sign hσ ha hδ hd (hf _ hu hd) he hh.1 hv.2
    exact hh.2 (hs ht.1 ht.2)

#print axioms column_complement

end NonLocalLib.Kernel.Slicing
