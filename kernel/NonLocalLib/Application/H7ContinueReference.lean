module

public import NonLocalLib.Application.H7ContinueRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Time error in the original Hilbert space

Use the weak inverse form D_c^α (S u) + u = 0 of (1.1).
Only the derivative of S u enters the Caputo integral. This
formulation does not require integrability at zero of the strong
time derivative of an arbitrary rough-data solution.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Set MeasureTheory NonLocalLib.Kernel.CaputoCell
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S : H →L[ℝ] H} {u dw : ℝ → H} {Ax e : H} {X Z : ℕ → H}
  {α τ T μ : ℝ} {n : ℕ}

structure Reference (α T : ℝ) (S : H →L[ℝ] H) (u dw : ℝ → H) : Prop where
  cont : ContinuousOn u (Icc 0 T)
  deriv : ∀ t ∈ Ioc 0 T, HasDerivAt (fun s => S (u s)) (dw t) t
  finite : ∀ t ∈ Ioc 0 T, IntervalIntegrable (fun s => kernel α t s • dw s) volume 0 t
  eq : ∀ t ∈ Ioc 0 T,
    (Gamma (1-α))⁻¹ • (∫ s in (0:ℝ)..t, kernel α t s • dw s) + u t = 0

variable [CompleteSpace H]

theorem Reference.coefficient (r : Reference α T S u dw)
    (h : IdealGrid α (factor α τ) S (u 0) X Z) (he : Eigen S e μ)
    (hτ : 0 < τ) (hn : 0 < n) (ht : τ * n ≤ T) :
    |⟪e,u (τ*n)-X n⟫| ≤ K α * (τ * (τ*n)^(-1:ℝ)) * |⟪e,u 0⟫| ∧
    |⟪e,u (τ*n)-X n⟫| ≤ K α * Gamma (1-α) * (τ * (τ*n)^(α-1)) * |μ * ⟪e,u 0⟫| := by
  let d := fun t => μ * ⟪e,dw t⟫
  have hd (t : ℝ) (ht : t ∈ Ioc 0 T) :
      HasDerivAt (fun s => ⟪e,u s⟫) (d t) t := by
    have hh : HasDerivAt (fun s => ⟪e,S (u s)⟫) ⟪e,dw t⟫ t := by
      simpa only [inner_zero_left,add_zero] using
        (hasDerivAt_const t e).inner ℝ (r.deriv t ht)
    rw [show (fun s => ⟪e,u s⟫) = (fun s => μ * ⟪e,S (u s)⟫) from funext fun s => he.2 (u s)]
    exact hh.const_mul μ
  have hf (t : ℝ) : (fun s => kernel α t s * d s) =
      fun s => μ * (kernel α t s * ⟪e,dw s⟫) := by
    funext s
    unfold d
    ring
  have hi (t : ℝ) (ht : t ∈ Ioc 0 T) :
      IntervalIntegrable (fun s => kernel α t s * d s) volume 0 t := by
    rw [hf]
    apply IntervalIntegrable.const_mul
    rw [intervalIntegrable_iff]
    have hh := (innerSL ℝ e).integrable_comp (intervalIntegrable_iff.mp (r.finite t ht))
    simpa only [IntegrableOn,innerSL_apply_apply,real_inner_smul_right] using hh
  have hc (t : ℝ) (ht : t ∈ Ioc 0 T) : caputo α t d + μ * ⟪e,u t⟫ = 0 := by
    have hs := congrArg (fun w => ⟪e,w⟫) (r.eq t ht)
    rw [inner_add_right,real_inner_smul_right,inner_zero_right] at hs
    have hh := (innerSL ℝ e).intervalIntegral_comp_comm (r.finite t ht)
    simp only [innerSL_apply_apply,real_inner_smul_right] at hh
    rw [caputo,hf,intervalIntegral.integral_const_mul,hh,div_eq_inv_mul]
    linarith only [congrArg (fun x => μ * x) hs]
  rw [inner_sub_right]
  refine scalar_time (v := fun j => ⟪e,X j⟫) (u := fun s => ⟪e,u s⟫) (du := d)
    h.order h.subunit he.1.le hτ ht (continuousOn_const.inner r.cont) hd hi hc
    (by rw [h.initial]) ?_ hn le_rfl
  intro j _
  apply (recurrence h.subunit τ (fun k => ⟪e,X k⟫) (μ * ⟪e,X (j+1)⟫) j).mp
  rw [← mul_assoc]
  exact h.mode he j

theorem Reference.rough (r : Reference α T S u dw)
    (h : IdealGrid α (factor α τ) S (u 0) X Z)
    (hτ : 0 < τ) (hn : 0 < n) (ht : τ * n ≤ T) :
    ‖u (τ*n)-X n‖ ≤ K α * (τ * (τ*n)^(-1:ℝ)) * ‖u 0‖ := by
  have hk := K_pos h.order h.subunit
  exact h.inv.transfer (by positivity) fun _ _ he => (r.coefficient h he hτ hn ht).1

theorem Reference.regular (r : Reference α T S u dw)
    (h : IdealGrid α (factor α τ) S (u 0) X Z) (hx : S Ax = u 0)
    (hτ : 0 < τ) (hn : 0 < n) (ht : τ * n ≤ T) :
    ‖u (τ*n)-X n‖ ≤ K α * Gamma (1-α) * (τ * (τ*n)^(α-1)) * ‖Ax‖ := by
  have hk := K_pos h.order h.subunit
  have hg := Gamma_pos_of_pos (sub_pos.mpr h.subunit)
  apply h.inv.transfer (by positivity)
  intro e μ he
  have eh := he.2 Ax
  rw [hx] at eh
  rw [eh]
  exact (r.coefficient h he hτ hn ht).2

#print axioms Reference.rough
#print axioms Reference.regular

end NonLocalLib.Application.H7Continue
