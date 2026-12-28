module

public import NonLocalLib.Application.H8CompleteSpace
public import NonLocalLib.Application.G8BarrierRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G8 · Third derivative estimate on a segment through a test point
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Barrier
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Voids
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ℕ → E} {η : ℝ → ℝ} {γ f : E → ℝ} {d n : ℕ} {x y : E}
    {r b A M : ℝ}

def ray (x v : E) (t : ℝ) := x + t • v

/-- Directional first and second derivatives at the center, with
classical first, second and third derivative data along the chord.
The required variation bound is on the third derivative only. -/
structure Jet (x : E) (f : E → ℝ) (p q : E → ℝ) (r b : ℝ) : Prop where
  nonneg : 0 ≤ b
  along : ∀ v : E, ‖v‖ ≤ 2*r → ∃ g h k : ℝ → ℝ,
    g 0 = p v ∧ h 0 = q v ∧
    (∀ t ∈ Icc (-1:ℝ) 1, HasDerivAt (f ∘ ray x v) (g t) t) ∧
    (∀ t ∈ Icc (-1:ℝ) 1, HasDerivAt g (h t) t) ∧
    (∀ t ∈ Icc (-1:ℝ) 1, HasDerivAt h (k t) t) ∧
    (∀ t ∈ Ioo (-1:ℝ) 1, |k t| ≤ b * ‖v‖^3)

theorem second {F g h k : ℝ → ℝ} (hM : 0 ≤ M)
    (hF : ∀ t ∈ Icc (-1:ℝ) 1, HasDerivAt F (g t) t)
    (hg : ∀ t ∈ Icc (-1:ℝ) 1, HasDerivAt g (h t) t)
    (hh : ∀ t ∈ Icc (-1:ℝ) 1, HasDerivAt h (k t) t)
    (hk : ∀ t ∈ Ioo (-1:ℝ) 1, |k t| ≤ M) :
    |F 1 - (F 0 + g 0 + h 0/2)| ≤ M := by
  have est {u v : ℝ → ℝ}
      (hu : ∀ t ∈ Icc (-1:ℝ) 1, HasDerivAt u (v t) t)
      {P Q : ℝ → ℝ} (hd : ∀ t, HasDerivAt P (Q t) t)
      (he : P 0 = u 0) (hb : ∀ t ∈ Ioo (-1:ℝ) 1, |v t - Q t| ≤ M) :
      ∀ t ∈ Icc (-1:ℝ) 1, |u t - P t| ≤ M := by
    have hc : ContinuousOn u (Icc (-1:ℝ) 1) :=
      fun t ht => (hu t ht).continuousAt.continuousWithinAt
    have hv : ∀ t ∈ Ioo (-1:ℝ) 1, HasDerivAt u (v t) t :=
      fun t ht => hu t ⟨ht.1.le,ht.2.le⟩
    simpa using H8Complete.integrate_remainder (x := 0) (h := 1)
      zero_lt_one hM (by simpa using hc) (by simpa using hv)
      P Q hd he (by simpa using hb)
  have e₂ := est hh (P := fun _ => h 0) (Q := fun _ => 0)
    (fun t => hasDerivAt_const t (h 0)) rfl (by simpa using hk)
  have e₁ := est hg (P := fun t => g 0 + h 0*t) (Q := fun _ => h 0)
    (fun t => by simpa using (((hasDerivAt_id' t).const_mul (h 0)).const_add (g 0)))
    (by simp) (fun t ht => e₂ t ⟨ht.1.le,ht.2.le⟩)
  have e₀ := est hF (P := fun t => F 0 + g 0*t + h 0*t^2/2)
    (Q := fun t => g 0 + h 0*t) (fun t => by
      have ha := hasDerivAt_id' t
      convert (((ha.const_mul (g 0)).const_add (F 0)).add
        (((ha.pow 2).const_mul (h 0)).div_const 2)) using 1
      ring) (by simp) (fun t ht => e₁ t ⟨ht.1.le,ht.2.le⟩)
  simpa using e₀ 1 (by norm_num)

end NonLocalLib.Application.G8.Barrier
