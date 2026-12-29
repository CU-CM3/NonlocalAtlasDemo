module
public import NonLocalLib.Kernel.ChartBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Area distortion in a transversal chart
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inverse_lipschitz (he : ‖e‖ = 1) (ht : ⟪n,e⟫ ≠ 0) (hA : 1 < A)
    (hT : narrow T n e A) :
    LipschitzOnWith A.toNNReal (Function.invFunOn (hit e n 0) T) (hit e n 0 '' T) := by
  apply LipschitzOnWith.of_dist_le_mul
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have hi := (inverse_distance he ht hA hT).leftInvOn_invFunOn
  rw [hi hx,hi hy,Real.coe_toNNReal _ (zero_le_one.trans hA.le)]
  exact (length_control he ht hA hT hx hy).2

theorem comparison_area (hd : finrank ℝ E = k+1) (hn : ‖n‖ = 1) (he : ‖e‖ = 1)
    (ht : ⟪n,e⟫ ≠ 0) (hA : 1 < A) (hT : narrow T n e A) :
    volume (screenMap e '' T) ≤ (ENNReal.ofReal A)^k *
      (ENNReal.ofReal |⟪n,e⟫| * surface k E T) ∧
    ENNReal.ofReal |⟪n,e⟫| * surface k E T ≤ (ENNReal.ofReal A)^k *
      volume (screenMap e '' T) := by
  have hu := surface_image (chart_lipschitz he ht hA hT) k
  have hl := surface_image (inverse_lipschitz he ht hA hT) k
  rw [(inverse_distance he ht hA hT).leftInvOn_invFunOn.image_image] at hl
  rw [shadow_mass hd hn he ht 0,mul_left_comm ((ENNReal.ofReal A)^k),
      mul_left_comm ((ENNReal.ofReal A)^k) (ENNReal.ofReal |⟪n,e⟫|)]
  exact ⟨mul_le_mul_right hu _,mul_le_mul_right hl _⟩

/-- Cosine-weighted area, allowing infinite values. -/
def weighted (k : ℕ) (e : E) (N : E → E) (T : Set E) : ℝ≥0∞ :=
  ∫⁻ x in T, ENNReal.ofReal |⟪N x,e⟫| ∂surface k E

omit [FiniteDimensional ℝ E] in
theorem comparison_weight (k : ℕ) (hm : MeasurableSet T) (hA : 1 < A)
    (hc : ∀ x ∈ T, |⟪N x,e⟫| ≤ A*|⟪n,e⟫| ∧ |⟪n,e⟫| ≤ A*|⟪N x,e⟫|) :
    weighted k e N T ≤ ENNReal.ofReal A * (ENNReal.ofReal |⟪n,e⟫| * surface k E T) ∧
    ENNReal.ofReal |⟪n,e⟫| * surface k E T ≤ ENNReal.ofReal A * weighted k e N T := by
  have ha := zero_le_one.trans hA.le
  constructor
  · rw [weighted,← mul_assoc,← ENNReal.ofReal_mul ha,← setLIntegral_const]
    exact setLIntegral_mono' hm fun x hx => ENNReal.ofReal_le_ofReal (hc x hx).1
  rw [weighted,← setLIntegral_const,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' hm
  exact fun x hx => (ENNReal.ofReal_le_ofReal (hc x hx).2).trans_eq (ENNReal.ofReal_mul ha)

#print axioms inverse_lipschitz
#print axioms comparison_area
#print axioms comparison_weight

end NonLocalLib.Kernel.Slicing
