module

public import NonLocalLib.Application.P3Forced
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Real

namespace NonLocalLib.Application.P3.Spectral
open NonLocalLib.Kernel.SecondOrder

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {T : ℝ}
    {a g h p : Y → ℝ} {b : Y → ℝ → ℝ}

/-- The particular multiplier of Theorem 2.24. Squared energy under
this map is displacement in L² and velocity in the negative space. -/
def inverseRoot (a : ℝ) := 1 / √(1+a^2)

theorem rootEnergy (a x y : ℝ) :
    inverseRoot a ≠ 0 ∧ W a (inverseRoot a * x) (inverseRoot a * y) =
      x^2 + y^2 / (1+a^2) := by
  unfold inverseRoot W
  refine ⟨by positivity,?_⟩
  rw [mul_pow,mul_pow,div_pow,one_pow,Real.sq_sqrt (by positivity)]
  field_simp

private theorem intertwine {a p x y : ℝ} {b u v : ℝ → ℝ}
    (m : Mild (mul (-a^2)) b x y T u v) (hb : IntervalIntegrable b volume 0 T) :
    Mild (mul (-a^2)) (fun r => p*b r) (p*x) (p*y) T
      (fun r => p*u r) (fun r => p*v r) :=
  m.intertwine hb (mul p) (fun w => by simp only [mul_apply]; ring)

-- claim: P3-t2-24@2
/-- Theorem 2.24 for a nonvanishing measurable spectral multiplier.
Data need finite energy only after multiplication. The multiplier
can be arbitrarily small, and both it and its inverse may be unbounded.
The last identity treats the negative-order space in the particular case. -/
theorem transferred (hp : ∀ r, p r ≠ 0) (mp : Measurable p)
    (d : Data ν a (fun r => p r*g r) (fun r => p r*h r)
      (fun r s => p r*b r s) T) :
    (∃ u v : Y → ℝ → ℝ,
      Measurable (fun q : Y × ℝ => u q.1 (max 0 q.2)) ∧
      Measurable (fun q : Y × ℝ => v q.1 (max 0 q.2)) ∧
      (∀ᵐ r ∂ν, Mild (mul (-(a r)^2)) (b r) (g r) (h r) T (u r) (v r)) ∧
      (∀ z w : Y → ℝ → ℝ, (∀ᵐ r ∂ν, Mild (mul (-(a r)^2)) (b r) (g r) (h r) T
        (z r) (w r)) → ∀ᵐ r ∂ν, EqOn (z r) (u r) (Icc 0 T) ∧ EqOn (w r) (v r) (Icc 0 T)) ∧
      Regular ν a T (fun r s => p r * u r s) (fun r s => p r * v r s)) ∧
    ∀ r x y, inverseRoot (a r) ≠ 0 ∧ W (a r) (inverseRoot (a r)*x) (inverseRoot (a r)*y) =
      x^2 + y^2/(1+(a r)^2) := by
  let b' := fun r s => p r*b r s
  let u := position a (fun r => p r*g r) (fun r => p r*h r) b'
  let v := velocity a (fun r => p r*g r) (fun r => p r*h r) b'
  let x := fun r s => (p r)⁻¹*u r s
  let y := fun r s => (p r)⁻¹*v r s
  have transformed : ∀ᵐ r ∂ν, Mild (mul (-(a r)^2)) (b' r) (p r*g r) (p r*h r) T
      (u r) (v r) := (propagation d).1
  have orig : ∀ᵐ r ∂ν, Mild (mul (-(a r)^2)) (b r) (g r) (h r) T (x r) (y r) := by
    filter_upwards [d.slices,transformed] with r hr hm
    have h' := intertwine (p := (p r)⁻¹) hm hr.1
    simpa only [b',inv_mul_cancel_left₀ (hp r),x,y] using h'
  have m := mp.inv.comp (show Measurable (@Prod.fst Y ℝ) from measurable_fst)
  refine ⟨⟨x,y,m.mul (fields d).1,m.mul (fields d).2,orig,?_,?_⟩,fun _ => rootEnergy _⟩
  · intro z w hz
    filter_upwards [d.slices,orig,hz] with r hr h₀ h₁
    have h' : IntervalIntegrable (b r) volume 0 T := by
      simpa only [inv_mul_cancel_left₀ (hp r)] using hr.1.const_mul ((p r)⁻¹)
    exact h₁.unique h₀ d.positive.le h'
  have e₁ : (fun r s => p r * x r s) = u := by
    funext r s
    exact mul_inv_cancel_left₀ (hp r) _
  have e₂ : (fun r s => p r * y r s) = v := by
    funext r s
    exact mul_inv_cancel_left₀ (hp r) _
  rw [e₁,e₂]
  exact (propagation d).2.2

#print axioms transferred

end NonLocalLib.Application.P3.Spectral
end
