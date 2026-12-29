module
public import NonLocalLib.Kernel.StressLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A local slope estimate and saturation control
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}

theorem Law.local_slope (H : Law f p a b) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ 0 < f c ∧ ∀ s r : ℝ, 0 < s → s*r^2 < c →
      |stress p s r - 2*a*r| ≤ η*(1+loadCost f s r) := by
  have ha := H.pos
  let u := min (η/2) (min (η*a/4) (a/2))
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨c,hc,h⟩ := Metric.continuousWithinAt_iff.mp
    (H.continuousSlope 0 (show (0:ℝ) ∈ Ici 0 from le_rfl)) u hu
  have hl (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ c/2) :
      2*|p t-a| ≤ η ∧ 2*|p t-a| ≤ η * p t ∧ 0 < p t := by
    have h' := h ht (by rw [Real.dist_eq,sub_zero,abs_of_nonneg ht]; linarith)
    rw [Real.dist_eq,H.atZero] at h'
    obtain ⟨h₁,h₂,h₃⟩ := And.intro (lt_min_iff.mp h').1
      (lt_min_iff.mp (lt_min_iff.mp h').2)
    have h₄ : a/2 ≤ p t := by linarith [(abs_lt.mp h₃).1]
    exact ⟨by linarith,by linarith [mul_le_mul_of_nonneg_left h₄ hη.le],by linarith⟩
  have hp := half_pos hc
  refine ⟨c/2,hp,(mul_pos (hl _ hp.le le_rfl).2.2 hp).trans_le
    (H.slope_bound hp.le).2.2,?_⟩
  intro s r hs ht
  obtain ⟨h₁,h₂,_⟩ := hl _ (mul_nonneg hs.le (sq_nonneg r)) ht.le
  rw [stress,show 2*r*p (s*r^2) - 2*a*r = 2*(p (s*r^2)-a)*r by ring,
    abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hb : |r| ≤ 1 + r^2 := by nlinarith [sq_abs r,sq_nonneg (|r|-1)]
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * |p (s*r^2)-a|)).trans
    (by linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (sq_nonneg r),
        mul_le_mul_of_nonneg_left (H.cost hs r).2 hη.le])

#print axioms Law.local_slope

end NonLocalLib.Kernel.BondPassage
