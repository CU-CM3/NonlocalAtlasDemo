module
public import NonLocalLib.Kernel.SliceWindowLimit
public import NonLocalLib.Kernel.BondChain
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stress and energy of an individual cohesive bond
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}

/-- The derivative is taken on the nonnegative half-line. Values chosen
on negative arguments are irrelevant. -/
structure Law (f p : ℝ → ℝ) (a b : ℝ) : Prop extends Potential f a b where
  concave : ConcaveOn ℝ (Ici 0) f
  derivative : ∀ t ≥ 0, HasDerivWithinAt f (p t) (Ici 0) t
  measurableSlope : Measurable p
  atZero : p 0 = a
  continuousSlope : ContinuousOn p (Ici 0)

def loadCost (f : ℝ → ℝ) (s r : ℝ) := f (s*r^2) / s

def stress (p : ℝ → ℝ) (s r : ℝ) := 2*r * p (s*r^2)

theorem Law.slope_bound (H : Law f p a b) (ht : 0 ≤ t) :
    0 ≤ p t ∧ p t ≤ a ∧ p t * t ≤ f t := by
  rcases ht.eq_or_lt with h | h
  · rw [← h,H.atZero,H.origin,mul_zero]
    exact ⟨H.pos.le,le_rfl,le_rfl⟩
  have h₁ := H.concave.le_slope_of_hasDerivWithinAt (show (0:ℝ) ∈ Ici 0 from le_rfl) ht h
    (H.derivative t ht)
  have h₂ := H.concave.slope_le_of_hasDerivWithinAt (show (0:ℝ) ∈ Ici 0 from le_rfl) ht h
    (H.derivative 0 le_rfl)
  rw [H.atZero] at h₂
  refine ⟨?_,h₁.trans h₂,?_⟩
  · have h₃ := H.concave.slope_le_of_hasDerivWithinAt ht (ht.trans (lt_add_one t).le)
      (lt_add_one t) (H.derivative t ht)
    rw [slope_def_field] at h₃
    exact le_trans (div_nonneg
      (sub_nonneg.mpr (H.mono ht (ht.trans (lt_add_one t).le) (lt_add_one t).le))
      (sub_nonneg.mpr (lt_add_one t).le)) h₃
  rw [slope_def_field,H.origin,sub_zero,sub_zero] at h₁
  exact (le_div_iff₀ h).mp h₁

theorem Law.cost (H : Law f p a b) (hs : 0 < s) (r : ℝ) :
    0 ≤ loadCost f s r ∧ p (s*r^2)*r^2 ≤ loadCost f s r := by
  have ht := mul_nonneg hs.le (sq_nonneg r)
  refine ⟨div_nonneg (H.nonneg ht) hs.le,?_⟩
  rw [loadCost,le_div_iff₀ hs,mul_assoc,mul_comm (r^2)]
  exact (H.slope_bound ht).2.2

theorem Law.stress_sq (H : Law f p a b) (hs : 0 < s) (r : ℝ) :
    stress p s r ^ 2 ≤ 4*a*loadCost f s r := by
  obtain ⟨hn,hl,_⟩ := H.slope_bound (mul_nonneg hs.le (sq_nonneg r))
  have h := mul_le_mul hl (H.cost hs r).2 (mul_nonneg hn (sq_nonneg _)) H.pos.le
  unfold stress
  linarith only [h]

#print axioms Law.slope_bound
#print axioms Law.cost
#print axioms Law.stress_sq

end NonLocalLib.Kernel.BondPassage
