module

public import NonLocalLib.Application.H9ContinueErrorTaylor
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# H9 · Constructing the primitive data in (26) from f
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Submodule ℂ (E × E)} {A : E →L[ℂ] E} {a : ℝ}

open NonLocalLib.Application.H9Generating

variable {F G : ℂ → E} {u v : ℕ → E} {P : ℂ → E →L[ℂ] E}
  {B : ℕ → E →L[ℂ] E} {f : ℂ → ℂ} {w : ℕ → ℂ} {t : ℝ}

open MeasureTheory

variable {D : ℝ → E} {T ξ q : ℝ}

def timePrimitive (f : ℝ → E) (t : ℝ) := ∫ s in (0:ℝ)..t, f s

def prolong (Y : ℕ → ℝ → E) : ℕ → ℝ → E
  | 0 => timePrimitive (Y 0)
  | j+1 => Y j

theorem prolong_zero (Y : ℕ → ℝ → E) : prolong Y 0 0 = 0 := by
  simp [prolong,timePrimitive]

theorem prolong_last (hk : 1 ≤ k) (Y : ℕ → ℝ → E) : prolong Y k = Y (k-1) := by
  cases k with
  | zero => omega
  | succ k => rfl

variable [CompleteSpace E] {Y : ℕ → ℝ → E}

theorem TimeDerivatives.prolong (h : TimeDerivatives Y (k-1) T) (hk : 2 ≤ k)
    (ht : 0 < T) : TimeDerivatives (H9Continue.prolong Y) k T := by
  have hc := h.cont 0 (by omega)
  constructor
  · intro j hj
    cases j with
    | zero =>
      have he := intervalIntegral.continuousOn_primitive_interval
        (f := Y 0) (μ := volume) (a := 0) (b := T)
        (by rw [uIcc_of_le ht.le]; exact hc.integrableOn_Icc)
      rw [uIcc_of_le ht.le] at he
      exact he
    | succ j => exact h.cont j (by omega)
  · intro j hj s hs
    cases j with
    | zero =>
      have hi : ContinuousOn (Y 0) (Ioo 0 T) := hc.mono Ioo_subset_Icc_self
      have he : IntervalIntegrable (Y 0) volume 0 s :=
        ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hs.1.le]
          exact hc.mono (Icc_subset_Icc le_rfl hs.2.le))
      exact intervalIntegral.integral_hasDerivAt_right he
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hi _ hs)
        (hi.continuousAt (isOpen_Ioo.mem_nhds hs))
    | succ j => exact h.deriv j (by omega) _ hs

#print axioms TimeDerivatives.prolong

end NonLocalLib.Application.H9Continue
