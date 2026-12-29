module
public import NonLocalLib.Kernel.TranslateTraces
public import NonLocalLib.Kernel.SliceGradient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Essential slopes are intrinsic to an open line and commute with translation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {μ ν : Measure ℝ} {w f g : ℝ → ℝ} {a b t : ℝ}

theorem slope_unique {x y : ℝ} (hf : EssentialDerivAt w x t) (hg : EssentialDerivAt w y t) :
    x = y := by
  have h : rightSide t ≤ 𝓝[≠] t ⊓ ae (volume : Measure ℝ) :=
    inf_le_inf (nhdsGT_le_nhdsNE t) le_rfl
  have := rightSide_ne t
  exact tendsto_nhds_unique (hf.mono_left h) (hg.mono_left h)

theorem slope_local (hf : EssentialDerivAt w a t) (hh : w =ᶠ[𝓝 t] f) :
    EssentialDerivAt f a t := by
  apply (show Tendsto _ _ _ from hf).congr'
  filter_upwards [hh.filter_mono (inf_le_left.trans nhdsWithin_le_nhds)] with x hx
  simp only [slope_def_field,hh.eq_of_nhds,hx]

theorem slope_translate (a t : ℝ) (hf : EssentialDerivAt w b (a+t))
    (he : ∀ x, f x = w (a+x)) : EssentialDerivAt f b t := by
  have ht : Tendsto (fun x => a+x) (𝓝 t) (𝓝 (a+t)) := (continuous_const.add continuous_id).continuousAt
  have hh : Tendsto (fun x => a+x) (𝓝[≠] t) (𝓝[≠] (a+t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact fun h => hy (add_left_cancel h)⟩
  have hu := (measurePreserving_add_left (volume : Measure ℝ) a).quasiMeasurePreserving.tendsto_ae
  apply ((show Tendsto _ _ _ from hf).comp (hh.inf hu)).congr
  intro x
  simp [slope_def_field,he]

#print axioms slope_unique
#print axioms slope_local
#print axioms slope_translate

end NonLocalLib.Kernel.Slicing
