module

public import NonLocalLib.Kernel.Transport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Radial comparison without smoothing or trimming the kernel -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.RadialGraph
open Filter Topology Set

/-- Only the behavior on nonnegative radii is geometric. A radial
profile can be extended by its value at zero on the negative axis. -/
structure Profile (η : ℝ → ℝ) : Prop where
  nonneg : ∀ r, 0 ≤ η r
  decreasing : Antitone η
  origin : 0 < η 0
  regular : ContinuousWithinAt η (Ici 0) 0

variable {η : ℝ → ℝ} {s ε x y : ℝ}

/-- Retain a fraction of the height at the origin. No control over the
modulus of continuity away from zero is needed. -/
def fraction (η : ℝ → ℝ) (s : ℝ) := η (s+s^2) / η 0

theorem Profile.bounds (h : Profile η) (hs : 0 ≤ s) :
    0 ≤ fraction η s ∧ fraction η s ≤ 1 :=
  ⟨div_nonneg (h.nonneg _) h.origin.le,
    (div_le_one h.origin).mpr (h.decreasing (by positivity))⟩

/-- A displacement at most s² at unit scale costs a dilation 1+s.
The argument also applies to kernels with jumps. -/
theorem Profile.compare (h : Profile η) (hs : 0 ≤ s) (hx : 0 ≤ x)
    (hxy : y ≤ x+s^2) :
    fraction η s * η ((1+s)*x) ≤ η y := by
  obtain ⟨hl,hu⟩ := h.bounds hs
  by_cases hb : x ≤ s
  · have h0 := h.decreasing (show 0 ≤ (1+s)*x by positivity)
    refine (mul_le_mul_of_nonneg_left h0 hl).trans ?_
    rw [fraction,div_mul_cancel₀ _ h.origin.ne']
    exact h.decreasing (hxy.trans (by gcongr))
  · exact (mul_le_of_le_one_left (h.nonneg _) hu).trans
      (h.decreasing (by nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hb) hs]))

theorem Profile.rescale (h : Profile η) (hs : 0 ≤ s) (he : 0 < ε) (hx : 0 ≤ x)
    (hd : y ≤ x+ε*s^2) :
    fraction η s * η (x/(ε/(1+s))) ≤ η (y/ε) := by
  rw [show x/(ε/(1+s))=(1+s)*(x/ε) by field_simp]
  apply h.compare hs (by positivity)
  rw [div_le_iff₀ he, add_mul,div_mul_cancel₀ _ he.ne',mul_comm (s^2)]
  exact hd

theorem Profile.both (h : Profile η) (hs : 0 ≤ s) (he : 0 < ε) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hxy : y ≤ x+ε*s^2) (hyx : x ≤ y+ε*s^2) :
    fraction η s * η (x/(ε/(1+s))) ≤ η (y/ε) ∧
    fraction η s * η (y/ε) ≤ η (x/(ε*(1+s))) := by
  refine ⟨h.rescale hs he hx hxy,?_⟩
  have h' : x ≤ y+ε*(1+s)*s^2 := hyx.trans (by
    gcongr
    exact le_mul_of_one_le_right he.le (by linarith))
  simpa only [mul_div_cancel_right₀ ε (by positivity : 1+s ≠ 0)] using
    h.rescale hs (by positivity : 0 < ε*(1+s)) hy h'

theorem Profile.fraction_limit (h : Profile η) {σ : ℕ → ℝ}
    (hn : ∀ n, 0 ≤ σ n) (hz : Tendsto σ atTop (𝓝 0)) :
    Tendsto (fun n => fraction η (σ n)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => σ n+(σ n)^2) atTop (𝓝[≥] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨
      (by simpa using hz.add (hz.pow 2)),
      (Eventually.of_forall fun n => show 0 ≤ σ n+(σ n)^2 from add_nonneg (hn n) (sq_nonneg _))⟩
  have hi := (h.regular.tendsto.comp ht).div_const (η 0)
  rw [div_self h.origin.ne'] at hi
  exact hi

#print axioms Profile.both
#print axioms Profile.fraction_limit
end NonLocalLib.Kernel.RadialGraph
