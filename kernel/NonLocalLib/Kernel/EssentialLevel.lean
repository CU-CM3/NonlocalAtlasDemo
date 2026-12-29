module
public import NonLocalLib.Kernel.SliceJumps
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An essential derivative vanishes on a level set
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {S : Set ℝ} {u : ℝ → ℝ} {x c d : ℝ}

theorem supported_limit (μ : Measure ℝ) (hx : x ∈ μ.support) :
    NeBot (𝓝 x ⊓ ae μ) := by
  rw [Filter.inf_neBot_iff]
  intro A ha B hb
  have h := (Measure.mem_support_iff_forall x).mp hx A ha
  by_contra he
  exact h.ne' (measure_mono_null (show A ⊆ Bᶜ from
    fun y hy hz => he ⟨y,hy,hz⟩) hb)

theorem EssentialDerivAt.on_level (hd : EssentialDerivAt u d x)
    (hS : MeasurableSet S) (hu : ∀ y ∈ S, u y = c)
    (hx : x ∈ S) (hs : x ∈ (volume.restrict S).support) : d = 0 := by
  let μ : Measure ℝ := volume.restrict S
  let F := 𝓝 x ⊓ ae μ
  have : NeBot F := supported_limit μ hs
  have he : F ≤ 𝓝[≠] x ⊓ ae volume := by
    have ha : ae μ ≤ ae volume := ae_mono Measure.restrict_le_self
    have hne : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ x := by
      rw [ae_iff]
      simp
    exact le_inf (le_inf inf_le_left (le_principal_iff.mpr
      (hne.filter_mono (inf_le_right.trans ha)))) (inf_le_right.trans ha)
  have hz : Tendsto (slope u x) F (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    have ha : ∀ᶠ y in F, y ∈ S := Eventually.filter_mono inf_le_right (ae_restrict_mem hS)
    filter_upwards [ha] with y hy
    simp [slope_def_module,hu x hx,hu y hy]
  exact tendsto_nhds_unique (hd.mono_left he) hz

theorem ae_level (hS : MeasurableSet S) (hu : ∀ y ∈ S, u y = c) :
    ∀ᵐ x ∂volume.restrict S, ∀ d : ℝ, EssentialDerivAt u d x → d = 0 := by
  filter_upwards [ae_restrict_mem hS, Measure.support_mem_ae (μ := volume.restrict S)] with x hx hs d hd
  exact hd.on_level hS hu hx hs

#print axioms supported_limit
#print axioms EssentialDerivAt.on_level
#print axioms ae_level

end NonLocalLib.Kernel.SliceLimit
