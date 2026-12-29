module
public import NonLocalLib.Kernel.TubeEnvelope
public import NonLocalLib.Kernel.TailTrace
public import NonLocalLib.Kernel.LinesCongruent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering mean traces from bounded truncations on every internal chord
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

variable {a b t : ℝ} {v : E → ℝ} {G : Screen e → ℝ} {z : Screen e}

variable {w : E → ℝ}

theorem tails_on_lines (ho : IsOpen D) (he : ‖e‖ = 1)
    (F : SectionField D w e) (hv : Measurable v) (hi : Integrable v volume)
    (hv' : w =ᵐ[volume.restrict D] v) :
    ∀ᵐ z ∂volume, ∀ t ∈ chord D e z, ∀ n,
      (∀ m, ∃ c, capTrace (crop m ∘ v) (point e z t) n c) →
        ∃ c, capTrace v (point e z t) n c := by
  choose G hg hb using fun a b : ℚ => tube_envelope ho he F hv hi hv' (a:ℝ) (b:ℝ)
  have hh := ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => vertical_mean he (hg a b)
  filter_upwards [hh] with y hy t ht n h
  obtain ⟨a,b,hy',ht'⟩ := rational_tube ho ht
  obtain ⟨m,hm⟩ := exists_nat_ge (G a b y)
  obtain ⟨c,hc⟩ := h m
  have hx : point e y t ∈ belt D e a b := by
    simpa only [belt,mem_ofPred_eq,screen_point,height he] using And.intro hy' ht'
  exact ⟨c,extend_crop_trace he hi (hg a b) (belt_open ho e a b) hx
    (hb a b) (hy a b t) hm hc⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem lineValues.crop_all (h : lineValues D v e z) (m : ℕ) :
    lineValues D (crop m ∘ v) e z := by
  intro t ht
  obtain ⟨a,b,h1,h2⟩ := h t ht
  exact ⟨_,_,((crop_cont m).tendsto a).comp h1,((crop_cont m).tendsto b).comp h2⟩

#print axioms tails_on_lines
#print axioms lineValues.crop_all

end NonLocalLib.Kernel.Slicing
