module

public import NonLocalLib.Kernel.SliceProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The bound with a finite lower limit instead of a uniform bound on slice energies -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {z : ℕ → ℝ → ℝ} {s : ℕ → ℝ}

theorem finite_selection {F : ℕ → ℝ} (hp : ∀ n, 0 ≤ F n)
    (hl : liminf (fun n => ENNReal.ofReal (F n)) atTop < ∞) :
    ∃ p : ℕ → ℕ, Tendsto p atTop atTop ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n, F (p n) ≤ C) ∧
    ENNReal.ofReal (liminf (F ∘ p) atTop) = liminf (fun n => ENNReal.ofReal (F n)) atTop := by
  let G := fun n => ENNReal.ofReal (F n)
  obtain ⟨p,hs,ht⟩ := exists_seq_tendsto_liminf (u := G) (f := atTop)
  have hr : Tendsto (F ∘ p) atTop (𝓝 (liminf G atTop).toReal) := by
    refine ((ENNReal.tendsto_toReal hl.ne).comp hs).congr' ?_
    exact Eventually.of_forall fun _ => ENNReal.toReal_ofReal (hp _)
  refine ⟨p,ht,?_,by rw [hr.liminf_eq]; exact ENNReal.ofReal_toReal hl.ne⟩
  obtain ⟨C,hC⟩ := hr.bddAbove_range
  exact ⟨C,(hp _).trans (hC ⟨0,rfl⟩),fun n => hC ⟨n,rfl⟩⟩

theorem partial_lower (H : Potential f a b) (ho : IsOpen D) [IsFiniteMeasure (volume.restrict D)]
    (hs : ∀ n, 0 < s n) (ht : Tendsto s atTop (𝓝 0))
    (hz : ∀ n, Measurable (z n)) (hu : MemLp u 2 (volume.restrict D))
    (hv : Tendsto (fun n => eLpNorm (z n-u) 2 (volume.restrict D)) atTop (𝓝 0))
    (hM : 0 ≤ M) (hw : ∀ n, eLpNorm (z n) ∞ (volume.restrict D) ≤ ENNReal.ofReal M)
    (hl : liminf (fun n => ENNReal.ofReal (action D f (s n) (z n))) atTop < ∞) :
    FiniteSBV D u ∧ MemLp u ∞ (volume.restrict D) ∧
    griffith D a b u ≤ liminf (fun n => ENNReal.ofReal (action D f (s n) (z n))) atTop := by
  obtain ⟨p,hp,⟨C,hC,hc⟩,he⟩ := finite_selection
    (F := fun n => action D f (s n) (z n))
    (fun n => integral_nonneg (H.rate_pos (hs n) _)) hl
  have hU : Uniform D f (s ∘ p) (z ∘ p) (C+M) := by
    intro n
    rw [ENNReal.ofReal_add hC hM]
    exact add_le_add (ENNReal.ofReal_le_ofReal (hc n)) (hw _)
  rw [← he]
  exact finite_lower H ho (fun _ => hs _) (ht.comp hp)
    (fun _ => (hz _).aemeasurable) hu (hv.comp hp) (add_nonneg hC hM) hU

#print axioms finite_selection
#print axioms partial_lower
end NonLocalLib.Kernel.SliceLimit
