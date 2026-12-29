module
public import NonLocalLib.Kernel.SliceJumps
public import NonLocalLib.Kernel.SliceFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moving the origin of a line preserves its essential jumps
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}

open NonLocalLib.Kernel.SliceLimit (jumps leftSide rightSide)

theorem translate_limits (a t : ℝ) :
    Tendsto (fun x => a + x) (leftSide t) (leftSide (a+t)) ∧
    Tendsto (fun x => a + x) (rightSide t) (rightSide (a+t)) := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) a).quasiMeasurePreserving.tendsto_ae
  have ht : Tendsto (fun x => a+x) (𝓝 t) (𝓝 (a+t)) := (continuous_const.add continuous_id).continuousAt
  exact ⟨(tendsto_nhdsWithin_iff.mpr ⟨ht.mono_left nhdsWithin_le_nhds,
    by filter_upwards [self_mem_nhdsWithin] with x hx; exact add_lt_add_right (show x < t from hx) a⟩).inf h,
    (tendsto_nhdsWithin_iff.mpr ⟨ht.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with x hx; exact add_lt_add_right (show t < x from hx) a⟩).inf h⟩

theorem jump_change {a : ℝ} {D G : Set ℝ} {u v : ℝ → ℝ}
    (hD : ∀ t, t ∈ D ↔ a+t ∈ G) (hu : ∀ t, u t = v (a+t)) :
    jumps D u = (fun t => a+t) ⁻¹' jumps G v := by
  ext t
  constructor
  · rintro ⟨ht,l,r,hl,hr,hn⟩
    have h := translate_limits (-a) (a+t)
    rw [neg_add_cancel_left] at h
    have he : u ∘ (fun x => -a+x) = v := by funext x; simp [hu]
    exact ⟨(hD t).mp ht,l,r,he ▸ hl.comp h.1,he ▸ hr.comp h.2,hn⟩
  rintro ⟨ht,l,r,hl,hr,hn⟩
  have he : v ∘ (fun x => a+x) = u := funext fun x => (hu x).symm
  exact ⟨(hD t).mpr ht,l,r,he ▸ hl.comp (translate_limits a t).1,
    he ▸ hr.comp (translate_limits a t).2,hn⟩

theorem jump_mass_change {a : ℝ} {D G : Set ℝ} {u v : ℝ → ℝ}
    (hD : ∀ t, t ∈ D ↔ a+t ∈ G) (hu : ∀ t, u t = v (a+t)) :
    Measure.count (jumps D u) = Measure.count (jumps G v) := by
  rw [jump_change hD hu,← Measure.count_injective_image (Equiv.addLeft a).injective]
  exact congrArg (⇑(Measure.count : Measure ℝ)) ((Equiv.addLeft a).image_preimage _)

#print axioms translate_limits
#print axioms jump_change
#print axioms jump_mass_change

end NonLocalLib.Kernel.Slicing
