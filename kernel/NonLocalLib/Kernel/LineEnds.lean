module
public import NonLocalLib.Kernel.ShortChords
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-dimensional ends detected by short intervals
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
variable {f J : ℝ → ℝ} {a b M C K ε : ℝ} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)
variable {D : Set ℝ}

/-- An endpoint approached by an interval from at least one side. -/
def ends (D : Set ℝ) : Set ℝ :=
  {r | r ∉ D ∧ (∃ t < r, Ioo t r ⊆ D) ∨ r ∉ D ∧ ∃ t > r, Ioo r t ⊆ D}

theorem end_out {r : ℝ} (hr : r ∈ ends D) : r ∉ D :=
  hr.elim And.left And.left

theorem ends_separate (h : D.Finite) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ r ∈ D, ∀ t ∈ D, r ≠ t → 2*ε < dist r t := by
  rw [h.eventually_all]
  intro r hr
  rw [h.eventually_all]
  intro t ht
  by_cases hrt : r = t
  · exact .of_forall fun _ hn => (hn hrt).elim
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds <| gt_mem_nhds (show (0:ℝ) < dist r t / 2 from
    half_pos (dist_pos.mpr hrt))] with ε hε
  intro _
  linarith

theorem ends_length {r : ℝ} (h : r ∈ ends D) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ENNReal.ofReal ε ≤ volume (ball r ε ∩ D) := by
  rcases h with ⟨_,t,ht,hi⟩|⟨_,t,ht,hi⟩
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds <| gt_mem_nhds (sub_pos.mpr ht)] with ε hε
    have hs : Ioo (r-ε) r ⊆ ball r ε ∩ D := by
      intro z hz
      rw [mem_inter_iff,mem_ball,Real.dist_eq,abs_lt]
      exact ⟨⟨by linarith [hz.1],by linarith [hz.1,hz.2]⟩,hi ⟨by linarith [hz.1],hz.2⟩⟩
    simpa only [Real.volume_Ioo,sub_sub_cancel] using measure_mono (μ := volume) hs
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds <| gt_mem_nhds (sub_pos.mpr ht)] with ε hε
  have hs : Ioo r (r+ε) ⊆ ball r ε ∩ D := by
    intro z hz
    rw [mem_inter_iff,mem_ball,Real.dist_eq,abs_lt]
    exact ⟨⟨by linarith [hz.1,hz.2],by linarith [hz.2]⟩,hi ⟨hz.1,by linarith [hz.2]⟩⟩
  simpa only [Real.volume_Ioo,add_sub_cancel_left] using measure_mono (μ := volume) hs

#print axioms end_out
#print axioms ends_separate
#print axioms ends_length

end NonLocalLib.Kernel.SliceLimit
