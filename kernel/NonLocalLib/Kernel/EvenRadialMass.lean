module

public import NonLocalLib.Kernel.RadialMass
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# An even family with prescribed positive-side normalization

Reflection extends the profile without changing any positive-radius
integral. No rescaling of the mass on the half line is needed.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.RadialMass

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

structure EvenFamily (d : ℕ) (M : ℝ) (ρ : ℝ → ℝ → ℝ) : Prop where
  positive : ∀ ε, 0 < ε → ∀ r, 0 ≤ ρ ε r
  integrable : ∀ ε, 0 < ε → Integrable (ρ ε)
  even : ∀ ε r, ρ ε r = ρ ε (-r)
  mass : ∀ ε, 0 < ε → ∫ r in Ioi (0 : ℝ), ρ ε r * r^(d-1) = M
  tail : ∀ δ, 0 < δ →
    Tendsto (fun ε => ∫ r in Ioi δ, ρ ε r * r^(d-1)) (𝓝[>] 0) (𝓝 0)

def reflect (ρ : ℝ → ℝ → ℝ) (ε r : ℝ) := ρ ε r + ρ ε (-r)

theorem even_family {d : ℕ} {D M : ℝ} {ρ : ℝ → ℝ → ℝ} (h : Family d D M ρ) :
    EvenFamily d M (reflect ρ) := by
  have he : ∀ δ, 0 ≤ δ → ∀ ε, 0 < ε →
      (∫ r in Ioi δ, reflect ρ ε r * r^(d-1)) = ∫ r in Ioi δ, ρ ε r * r^(d-1) := by
    intro δ hδ ε hε
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hz : ρ ε (-r) = 0 := by
      have hn := (lt_of_le_of_lt hδ (mem_Ioi.mp hr))
      exact support_subset_iff'.mp ((subset_closure (s := Function.support (ρ ε))).trans
        (h.support ε hε)) _ fun h' => not_lt_of_ge h'.1 (neg_neg_of_pos hn)
    simp [reflect,hz]
  refine ⟨fun ε hε _ => add_nonneg (h.positive ε hε _) (h.positive ε hε _),?_,?_,?_,?_⟩
  · intro ε hε
    exact (h.integrable ε hε).add ((Measure.measurePreserving_neg volume).integrable_comp_of_integrable
      (h.integrable ε hε))
  · intro ε r
    simp only [reflect,neg_neg,add_comm]
  · intro ε hε
    rw [he 0 le_rfl ε hε,h.mass ε hε]
  intro δ hδ
  apply (h.tail δ hδ).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (he δ hδ.le ε hε).symm

end NonLocalLib.Kernel.RadialMass
