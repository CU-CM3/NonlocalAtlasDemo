module
public import NonLocalLib.Kernel.DeepCover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering each section from progressively less truncated starts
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

def Projection.deepAction (U : Set (Body d)) (q : Body d) (f : ℝ → ℝ)
    (w : Body d → V) (ε : ℝ) (p : Body d × Body d) :=
  ENNReal.ofReal (action (windowSet (deep U ε) (direction q) p) f (ε*radius p.1)
    (P.sectionAt (direction q) w p))

theorem Projection.deep_row (H : Potential f a b) (hq : ‖q‖ = 1)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hw : Measurable w)
    (hM : 0 ≤ M) (hm : ∀ x, ‖w x‖ ≤ M)
    (hd : ∀ n, 0 < δ n) (ha : Antitone δ) (ht : Tendsto δ atTop (𝓝 0))
    (p : Body d × Body d)
    (hi : MemLp (P.sectionAt (direction q) w p) 2
      (volume.restrict (windowSet U (direction q) p)))
    (hl : liminf (fun n => P.deepAction U q f w (δ n) p) atTop < ∞) :
    let D := windowSet U (direction q) p
    let u := P.sectionAt (direction q) w p
    (FiniteSBV D u ∧ MemLp u ∞ (volume.restrict D)) ∧
      griffith D a b u ≤ liminf (fun n => P.deepAction U q f w (δ n) p) atTop := by
  have := window_finite hb (dir_unit hq) p
  obtain ⟨R,hR⟩ := hb.exists_norm_le
  let D (n : ℕ) := windowSet (deep U (δ n)) (direction q) p
  have h₀ : Monotone D := fun _ _ hij _ hx => deep_mono ha hij hx
  have h₁ (n) : D n ⊆ windowSet U (direction q) p :=
    fun _ hx => deep_inside (hd n).le hx
  have h₂ : windowSet U (direction q) p ⊆ ⋃ n, D n := by
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp (deep_cover hU ht hx)
    exact mem_iUnion.mpr ⟨n,hn⟩
  refine moving_domain_lower H (fun _ => window_open isOpen_interior _ p) h₀ h₁ h₂
    (window_limits hR (dir_unit hq) p) (fun n => mul_pos (hd n) (radius_pos p.1))
    (by simpa only [zero_mul] using ht.mul_const (radius p.1))
    (P.section_meas _ hw _) hi hM ?_ hl
  filter_upwards with t
  have h := P.lipschitz p.1 (w (point (direction q) p t)) 0
  rw [P.zero,sub_zero,sub_zero] at h
  exact h.trans (hm _)

#print axioms Projection.deep_row

end NonLocalLib.Kernel.SliceLimit
