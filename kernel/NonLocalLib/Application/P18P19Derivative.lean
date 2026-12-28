module

public import NonLocalLib.Kernel.ForceProjection
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The factor from differentiating the square in the bond potential
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18P19.Derivative
open Set Filter Topology MeasureTheory NonLocalLib.Kernel.BondLimit
open scoped RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {F V W : ℕ → Lp ℝ 2 ν} {v w : Lp ℝ 2 ν} {s : ℕ → X → ℝ} {D : ℕ → Set X}
    {B C M : ℝ} {p : ℝ → ℝ}

theorem derivativeLimit
    (hc : ContinuousWithinAt p (Ici 0) 0) (ha : ∀ r ≥ 0, |p r| ≤ M)
    (hb : 0 ≤ B) (hd : ∀ n, MeasurableSet (D n))
    (tiny : Tendsto (fun n => ν.real (D n)) atTop (𝓝 0))
    (norms : ∀ n, ‖V n‖^2 + ‖F n‖^2 ≤ C)
    (scale : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ᵐ x ∂ν, s n x ∈ Icc 0 δ)
    (test : ∀ n, ∀ᵐ x ∂ν, |W n x| ≤ B)
    (law : ∀ n, ∀ᵐ x ∂ν, (x ∈ D n → V n x = 0) ∧
      (x ∉ D n → F n x = 2*V n x*p (s n x*(V n x)^2)))
    (weak : ∀ q, Tendsto (fun n => ⟪V n,q⟫) atTop (𝓝 ⟪v,q⟫))
    (strong : Tendsto W atTop (𝓝 w)) :
    Tendsto (fun n => ⟪F n,W n⟫) atTop (𝓝 (2*p 0 * ⟪v,w⟫)) := by
  have lim : Tendsto (fun n => ⟪V n,W n - w⟫) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => Real.sqrt C * ‖W n - w‖) ?_ ?_
    · intro n
      have b : ‖V n‖ ≤ Real.sqrt C :=
        Real.le_sqrt_of_sq_le (by linarith [norms n,sq_nonneg ‖F n‖])
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp strong).const_mul (Real.sqrt C)
  have L : Tendsto (fun n => ⟪V n,W n⟫) atTop (𝓝 ⟪v,w⟫) := by
    simpa only [inner_sub_right,sub_add_cancel,zero_add] using lim.add (weak w)
  apply forceProjection (a := fun r => 2*p r) (M := 2*M) (s := s)
    (continuousWithinAt_const.mul hc) _ hb hd tiny norms scale test _ L
  · intro r hr
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (ha r hr) (by norm_num)
  · intro n
    filter_upwards [law n] with x h
    exact ⟨h.1,fun hx => by rw [h.2 hx]; ring⟩

-- claim: P18-t4-4@1
/-- (4.46) to (4.49). Use the actual force law on the stable bonds,
vanishing measure of the discarded set, uniform square bounds and
the angular moment. The weak strain identification is a separate input. -/
theorem scalarPair {μ G : ℝ}
    (hc : ContinuousWithinAt p (Ici 0) 0) (ha : ∀ r ≥ 0, |p r| ≤ M)
    (hb : 0 ≤ B) (hd : ∀ n, MeasurableSet (D n))
    (tiny : Tendsto (fun n => ν.real (D n)) atTop (𝓝 0))
    (norms : ∀ n, ‖V n‖^2 + ‖F n‖^2 ≤ C)
    (scale : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ᵐ x ∂ν, s n x ∈ Icc 0 δ)
    (test : ∀ n, ∀ᵐ x ∂ν, |W n x| ≤ B)
    (law : ∀ n, ∀ᵐ x ∂ν, (x ∈ D n → V n x = 0) ∧
      (x ∉ D n → F n x = 2*V n x*p (s n x*(V n x)^2)))
    (weak : ∀ q, Tendsto (fun n => ⟪V n,q⟫) atTop (𝓝 ⟪v,q⟫))
    (strong : Tendsto W atTop (𝓝 w))
    (moment : p 0 * ⟪v,w⟫ = μ * G) :
    Tendsto (fun n => ⟪F n,W n⟫) atTop (𝓝 (2*μ*G)) := by
  have h := derivativeLimit hc ha hb hd tiny norms scale test law weak strong
  rw [mul_assoc,moment,← mul_assoc] at h
  exact h

#print axioms derivativeLimit
#print axioms scalarPair
end NonLocalLib.Application.P18P19.Derivative
