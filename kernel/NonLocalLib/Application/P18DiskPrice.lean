module
public import NonLocalLib.Application.P18DiskLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Physical meaning of the limit for either origin set
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondPassage
open NonLocalLib.Kernel.FractureScale NonLocalLib.Kernel.Trajectory
open NonLocalLib.Application.P18P19.BondFlow
variable {U S : Set (Body 2)} {φ : Body 2 → ℝ} {G : Body 2 → Body 2} {q : Body 2}
variable {f p J : ℝ → ℝ} {a b K C M B ε T ρ t : ℝ} {δ : ℕ → ℝ}
variable {u v g : SliceField U ℝ} {z : ℕ → SliceField U ℝ}
variable {O : Set (Body 2)} {w : Body 2 → ℝ} {whole : Bool}

open NonLocalLib.Kernel.Slicing

def planarPrice (whole : Bool) (u : SliceField U ℝ) (a b : ℝ) (J : ℝ → ℝ)
    (M : ℝ) (L : ℝ≥0∞) : Prop :=
  L < ∞ ∧ (∃ w, BoundedVersion u w M) ∧
  ∀ w, BoundedVersion u w M → ∃ s : Variation U (genuineJump U w) w, Faithful s ∧
    gradientMass U s.grad < ∞ ∧ surface 1 (Body 2) (genuineJump U w) < ∞ ∧
    L = angularCost s a b J + (if whole then edgeCost U w b J else edgeCost U w b J / 2)

theorem disk_price (whole : Bool) (hq : ‖q‖ = 1) (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hd : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hM : 0 ≤ M) (hw : BoundedVersion u w M)
    (hc : Convex ℝ U) (hr : 0 < radialMass 2 J)
    (hf : diskLimit whole J f δ u < ∞) :
    planarPrice whole u a b J M (diskLimit whole J f δ u) := by
  refine ⟨hf,⟨w,hw⟩,?_⟩
  intro v hv
  have hW := fun r (h : r ∈ Ico (0:ℝ) 1) => hJ r ⟨h.1,h.2.le⟩
  have hl : diskLimit whole J f δ u = visibleCost whole q O U a b J v :=
    (visible_limit whole hq H hj hJ hU hb hO hB hi hd ht hM hv hc).liminf_eq
  rw [hl] at hf ⊢
  have hfo := (outer_control whole q O U a b J v).trans_lt
    (ENNReal.mul_lt_top (by simp) hf)
  obtain ⟨s,_⟩ := angular_reconstruction hq H hj hW hr hO hB hv.1 hM hv.2.2.1 hfo
  have hsplit := s.split_cost hq H hj hW hU hB hi hv.1 hM hv.2.2.1 hv.2.1
  have hfu := (le_self_add.trans hsplit.ge).trans_lt hfo
  obtain ⟨r,hf',he,hd',hj'⟩ := angular_reconstruction hq H hj hW hr hU hb hv.1 hM hv.2.2.1 hfu
  refine ⟨r,hf',hd',hj',?_⟩
  cases whole
  · simp only [visibleCost,Bool.false_eq_true,↓reduceIte,hsplit,he]
    rw [add_right_comm,← two_mul,ENNReal.add_div,mul_comm,div_eq_mul_inv,mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by simp),mul_one]
  simpa only [visibleCost,↓reduceIte,he] using hsplit.trans (congrArg (· + edgeCost U v b J) he)

#print axioms disk_price

end NonLocalLib.Application.P18.ScalarSections
