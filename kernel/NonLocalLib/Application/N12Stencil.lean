module

public import NonLocalLib.Application.N12
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N12 · a clipped pair of cells

The two displacements have influence h to the power −α. With
δ = r h and 1/2 < r ≤ 3/2 the length of each clipped cell is (r−1/2)h.
All coefficients use the half-horizon integral, matching the two-sided
central difference. Root enclosures below use exact rational endpoints.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N12
open Real Set

def clipped (K h r α : ℝ) (u : ℝ → ℝ) (x : ℝ) :=
  K / normalizer (r * h) α *
  ((u (x+h) - 2*u x + u (x-h)) / h^α) * ((r - 1/2)*h)

def multiplier (α r : ℝ) := (3 - α) * (r - 1/2) / r^(3-α)

variable {r h α : ℝ}

theorem clipped_factor (hh : 0 < h) (hr : 0 < r) (ha : α < 3)
    (K : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    clipped K h r α u x =
      multiplier α r * (K * (u (x+h) - 2*u x + u (x-h)) / h^2) := by
  unfold clipped multiplier
  rw [normalizerEq ha, Real.mul_rpow hr.le hh.le, Real.rpow_sub hh 3 α]
  norm_num
  have hp : 0 < 3 - α := sub_pos.mpr ha
  field_simp

-- claim: N12-result-1@1
/-- Interior one-dimensional comparison. Even at a smooth quadratic,
the clipped rule with δ = h and constant influence gives 3 instead of 2.
Replacing the analytical moment by the discrete one gives the exact
difference stencil at every node. No crack or boundary term is included. -/
theorem clipped_vs_discrete (hh : 0 < h) (x : ℝ) :
    clipped 1 h 1 0 (fun y => y^2) x = 3 ∧
    balance 1 h 0 (h/2) (fun y => y^2) x = 2 := by
  constructor
  · rw [clipped_factor hh one_pos (by norm_num)]
    norm_num [multiplier]
    field_simp
    ring
  · rw [(weightCancellation hh (show (0:ℝ) < 3 by norm_num)
          (half_pos hh).ne' 1 (fun y => y^2) x).2]
    field_simp
    ring

def cubic (r : ℝ) := 2*r^3 - 6*r + 3

theorem cubic_criterion (hr : 0 < r) : multiplier 0 r = 1 ↔ cubic r = 0 := by
  norm_num [multiplier, cubic]
  rw [div_eq_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- A third root of the cubic must equal the negative sum of the
first two. This excludes any additional matching positive ratio. -/
theorem roots_exhaust {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (pa : cubic a = 0) (pb : cubic b = 0)
    (hr : 0 < r) (pr : cubic r = 0) : r = a ∨ r = b := by
  have fact : (b-a) * ((r-a)*(r-b)*(r+a+b)) = 0 := by
    unfold cubic at *
    linear_combination (b-a)/2 * pr - (b-r)/2 * pa - (r-a)/2 * pb
  have prod := (mul_eq_zero.mp fact).resolve_left (sub_pos.mpr hab).ne'
  have nz : r + a + b ≠ 0 := by linarith
  simpa only [mul_eq_zero, sub_eq_zero] using (mul_eq_zero.mp prod).resolve_right nz

-- claim: N12-result-2@1
/-- Equation (14) for α = 0, 1 and 2. There are exactly two
positive roots for constant influence, one for inverse distance,
and none for inverse square distance. Both enclosed roots lie
inside the two-neighbor range of Figure 2. -/
theorem exact_matching :
    (∃ a ∈ Icc (0.557:ℝ) 0.559, ∃ b ∈ Icc (1.383:ℝ) 1.385,
       ∀ z : ℝ, 0 < z → (multiplier 0 z = 1 ↔ z = a ∨ z = b)) ∧
    (∀ z : ℝ, 0 < z → (multiplier 1 z = 1 ↔ z = 1)) ∧
    (∀ z : ℝ, 0 < z → multiplier 2 z ≠ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have hc : Continuous cubic := by unfold cubic; fun_prop
    obtain ⟨a, ha, pa⟩ := intermediate_value_Icc'
      (show (0.557:ℝ) ≤ 0.559 by norm_num) hc.continuousOn
      (show (0:ℝ) ∈ Icc (cubic 0.559) (cubic 0.557) by norm_num [Icc,cubic])
    obtain ⟨b, hb, pb⟩ := intermediate_value_Icc
      (show (1.383:ℝ) ≤ 1.385 by norm_num) hc.continuousOn
      (show (0:ℝ) ∈ Icc (cubic 1.383) (cubic 1.385) by norm_num [Icc,cubic])
    refine ⟨a,ha,b,hb,fun z hz => ?_⟩
    rw [cubic_criterion hz]
    refine ⟨roots_exhaust (by linarith [ha.1]) (by linarith [ha.2,hb.1]) pa pb hz, ?_⟩
    rintro (rfl | rfl)
    · exact pa
    · exact pb
  · intro z hz
    norm_num [multiplier]
    rw [div_eq_iff (by positivity)]
    constructor
    · intro h
      have hs : (z-1)^2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
    · intro h
      subst z
      norm_num
  · intro z hz
    norm_num [multiplier]
    intro h
    have hab := (div_eq_iff hz.ne').mp h
    linarith

#print axioms clipped_vs_discrete
#print axioms exact_matching
end NonLocalLib.Application.N12
