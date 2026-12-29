module
public import NonLocalLib.Kernel.LineParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering the size of each interior jump from the cumulative functions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {μ ν : Measure ℝ} {w f g : ℝ → ℝ} {a b t : ℝ}

/-- Local decomposition up to null modifications. -/
def represented (w f : ℝ → ℝ) (μ : Measure ℝ) (g : ℝ → ℝ) (a b : ℝ) :=
  ∃ c : ℝ, ∀ᵐ x ∂volume.restrict (Ioo a b),
    w x = cumulative volume f x + cumulative μ g x + c

theorem primitive_traces (hf : Integrable f volume) (hg : Integrable g μ)
    (hr : represented w f μ g a b) (ht : t ∈ Ioo a b) :
    ∃ l : ℝ, Tendsto w (leftSide t) (𝓝 l) ∧
      Tendsto w (rightSide t) (𝓝 (l + μ.real {t} * g t)) := by
  obtain ⟨c,hc⟩ := hr
  refine ⟨cumulative volume f t + cumulative μ g t + c,?_,?_⟩
  · have hh := ((cumulative_left hf t).add (cumulative_left hg t)).add_const c
    exact (hh.mono_left inf_le_left).congr' (local_ae nhdsWithin_le_nhds ht hc).symm
  have hh := ((cumulative_right hf t).add (cumulative_right hg t)).add_const c
  rw [show volume.real {t} = 0 by simp [measureReal_def],zero_mul,add_zero] at hh
  rw [show cumulative volume f t + cumulative μ g t + c + μ.real {t} * g t =
      cumulative volume f t + (cumulative μ g t + μ.real {t} * g t) + c by ring]
  exact (hh.mono_left inf_le_left).congr' (local_ae nhdsWithin_le_nhds ht hc).symm

theorem primitive_jump (hf : Integrable f volume) (hg : Integrable g μ)
    (hr : represented w f μ g a b) (ht : t ∈ Ioo a b)
    {U : Set ℝ} (hu : t ∈ U) : t ∈ jumps U w ↔ μ.real {t} * g t ≠ 0 := by
  obtain ⟨l,hl,hr⟩ := primitive_traces hf hg hr ht
  have := leftSide_ne t
  have := rightSide_ne t
  constructor
  · rintro ⟨_,p,q,hp,hq,hne⟩ hz
    rw [hz,add_zero] at hr
    exact hne ((tendsto_nhds_unique hp hl).trans (tendsto_nhds_unique hq hr).symm)
  exact fun h => ⟨hu,l,_,hl,hr,fun he => h (by linarith)⟩

#print axioms primitive_traces
#print axioms primitive_jump

end NonLocalLib.Kernel.Slicing
