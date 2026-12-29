module
public import NonLocalLib.Kernel.OpenStartLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reconstruction on a growing family of inner windows
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {D : Set ℝ} {u f : ℝ → ℝ} {a b M A B : ℝ}
variable {O : ℕ → Set ℝ} {s : ℕ → ℝ}

/-- Taking the step size and the excluded layer to zero together
recovers every component and every interior jump of a section. -/
theorem moving_domain_lower (H : Potential f a b) [IsFiniteMeasure (volume.restrict D)]
    (ho : ∀ n, IsOpen (O n)) (hm : Monotone O) (hx : ∀ n, O n ⊆ D)
    (hd : D ⊆ ⋃ n, O n) (hD : D ⊆ Ioo A B)
    (hs : ∀ n, 0 < s n) (ht : Tendsto s atTop (𝓝 0))
    (hu : Measurable u) (hi : MemLp u 2 (volume.restrict D))
    (hM : 0 ≤ M) (hw : ∀ᵐ x ∂volume.restrict D, ‖u x‖ ≤ M)
    (hl : liminf (fun n => ENNReal.ofReal (action (O n) f (s n) u)) atTop < ∞) :
    (FiniteSBV D u ∧ MemLp u ∞ (volume.restrict D)) ∧
      griffith D a b u ≤ liminf (fun n => ENNReal.ofReal (action (O n) f (s n) u)) atTop := by
  let L := liminf (fun n => ENNReal.ofReal (action (O n) f (s n) u)) atTop
  have ht' (i : ℕ) : ∃ R : Derivative (O i) u, R.cost a b ≤ L.toReal := by
    have hm' := Measure.restrict_mono_set (volume : Measure ℝ) (hx i)
    have : IsFiniteMeasure (volume.restrict (O i)) := isFiniteMeasure_of_le _ hm'
    have hj := action_inside H ho hm hx hD hs hu i
    have he : eLpNorm u ∞ (volume.restrict (O i)) ≤ ENNReal.ofReal M := by
      rw [eLpNorm_exponent_top hu.aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound (hw.filter_mono (ae_mono hm'))
    obtain ⟨⟨_,R,_⟩,_,h⟩ := partial_lower (z := fun _ => u) H (ho i) hs ht
      (fun _ => hu) (hi.mono_measure hm') (by simp) hM (fun _ => he) (hj.trans_lt hl)
    have h' := h.trans hj
    rw [R.griffith_eq (ho i)] at h'
    exact ⟨R,(ENNReal.ofReal_le_iff_le_toReal hl.ne).mp h'⟩
  choose R hR using ht'
  obtain ⟨S,hS⟩ := exhaust ho hx hm (test_inside_later ho hm hd) H.pos H.cap R hR
  refine ⟨⟨⟨hi.integrable (by norm_num),S,((Lp.memLp S.g).restrict D).integrable
    (by norm_num)⟩, MemLp.of_bound hu.aestronglyMeasurable M hw⟩,?_⟩
  exact (iInf_le _ S).trans ((ENNReal.ofReal_le_iff_le_toReal hl.ne).mpr hS)

#print axioms moving_domain_lower

end NonLocalLib.Kernel.SliceLimit
