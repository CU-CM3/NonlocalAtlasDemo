module
public import NonLocalLib.Kernel.BondBlend
public import NonLocalLib.Kernel.StressFloor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control of the mean force over a shrinking chain
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
open Finset

theorem Law.large_bond (H : Law f p a b) {c : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hm : 0 < m) (hs : 0 < s) (ht : (m:ℝ) * s ≤ η*f c)
    {q : ℕ → ℝ} {i : ℕ} (hi : i < m) (hx : c ≤ s*(q i)^2) :
    1 ≤ η * blend m (fun j => loadCost f s (q j)) := by
  have hz : (0:ℝ) < m := by exact_mod_cast hm
  have h₁ := H.mono hc.le (hc.le.trans hx) hx
  have h₂ : (m:ℝ) ≤ η * loadCost f s (q i) := by
    rw [loadCost, ← mul_div_assoc,le_div_iff₀ hs]
    exact ht.trans (mul_le_mul_of_nonneg_left h₁ hη.le)
  have h₃ : loadCost f s (q i) ≤ ∑ j ∈ range m, loadCost f s (q j) :=
    single_le_sum (f := fun j => loadCost f s (q j))
      (fun j _ => (H.cost hs (q j)).1) (mem_range.mpr hi)
  rw [blend,← mul_div_assoc,one_le_div hz]
  exact h₂.trans (mul_le_mul_of_nonneg_left h₃ hη.le)

/-- Either all bonds are in the linear regime or a single bond pays for
the clipped discrepancy. The threshold depends only on the material and
the tolerance, not on the number of links or on the displacement. -/
theorem Law.chain (H : Law f p a b) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℕ) (s : ℝ) (q : ℕ → ℝ),
      0 < m → 0 < s → (m:ℝ)*s ≤ δ →
      clipped (blend m (fun i => stress p s (q i)) - 2*a * blend m q) ≤
        η * (1 + blend m (fun i => loadCost f s (q i))) := by
  obtain ⟨c,hc,hf,hl⟩ := H.local_slope hη
  refine ⟨η * f c,mul_pos hη hf,?_⟩
  intro m s q hm hs ht
  by_cases h : ∀ i < m, s*(q i)^2 < c
  · exact (min_le_right _ _).trans (blend_error hm fun i hi => hl s (q i) hs (h i hi))
  push Not at h
  obtain ⟨i,hi,hx⟩ := h
  exact (min_le_left _ _).trans ((H.large_bond hc hη hm hs ht hi hx).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hη.le))

#print axioms Law.large_bond
#print axioms Law.chain

end NonLocalLib.Kernel.BondPassage
