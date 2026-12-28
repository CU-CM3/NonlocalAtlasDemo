module

public import NonLocalLib.Application.P19Sections
public import NonLocalLib.Kernel.SliceLebesgue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The real-valued bound with the essential gradient and actual section jumps -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19Sections
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.SliceLimit

open scoped RealInnerProductSpace ENNReal

variable {d : ℕ}

variable {f : ℝ → ℝ} {a b : ℝ}

theorem limit_energy {O : Set ℝ} {s : ℕ → ℝ} {z : ℕ → ℝ → ℝ} {u : ℝ → ℝ}
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (ho : IsOpen O) [IsFiniteMeasure (volume.restrict O)]
    (hs : ∀ n, 0 < s n) (hts : Tendsto s atTop (𝓝 0))
    (hz : ∀ n, AEMeasurable (z n) volume)
    (hu : MemLp u 2 (volume.restrict O))
    (hv : Tendsto (fun n => eLpNorm (z n-u) 2 (volume.restrict O)) atTop (𝓝 0))
    (hw : ∃ M : ℝ, 0 ≤ M ∧ Uniform O f s z M) :
    FiniteSBV O u ∧ MemLp u ∞ (volume.restrict O) ∧
    ∃ R : Derivative O u, (∀ᵐ x ∂volume.restrict O, EssentialDerivAt u (R.g x) x) ∧
    a * (∫ x in O, (R.g x)^2) + b * (Measure.hausdorffMeasure 0 (lebesgueJumps O u)).toReal ≤
      liminf (fun n => action O f (s n) (z n)) atTop := by
  obtain ⟨h₀,h₁,h₂⟩ := sharp_lower hc hf ha hr ht ho hs hts hz hu hv hw
  obtain ⟨R,_⟩ := h₀.2
  refine ⟨h₀,h₁,R,R.gradient ho h₀.1,?_⟩
  rw [R.lebesgue_eq ho h₀.1]
  rw [energy_formula R ho] at h₂
  obtain ⟨M,hM,hW⟩ := hw
  have he (n : ℕ) : action O f (s n) (z n) ≤ M :=
    (ENNReal.ofReal_le_ofReal_iff hM).mp ((le_add_of_nonneg_right bot_le).trans (hW n))
  have hn (n : ℕ) : 0 ≤ action O f (s n) (z n) := by
    rw [← action_extend (hs n)]
    exact integral_nonneg ((extended hc hf ha hr ht).rate_pos (hs n) _)
  exact (ENNReal.ofReal_le_ofReal_iff (le_liminf_of_le (isCoboundedUnder_ge_of_le atTop he)
    (Eventually.of_forall hn))).mp h₂

#print axioms limit_energy
end NonLocalLib.Application.P19Sections
