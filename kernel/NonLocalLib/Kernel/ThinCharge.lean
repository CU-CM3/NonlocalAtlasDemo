module
public import NonLocalLib.Kernel.CoreStarts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contribution from a small set of starting positions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
variable {f J : ℝ → ℝ} {a b M C K ε : ℝ} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)

/-- A set of starting positions with volume at most B times the horizon
contributes a bounded amount, even when the displacement crosses the boundary. -/
theorem Projection.thin_upper (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hp : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ J t) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (H : Potential (extend f) a b) (he : 0 < ε)
    {B : ℝ} (hs : volume O ≤ ENNReal.ofReal (B * ε)) :
    P.potential O C J f ε w ≤
      ENNReal.ofReal (C * K * b * B) * volume (ball (0:Body d) 1) := by
  rw [← P.potential_extend he,potential]
  have hb := H.cap.le
  calc
    _ ≤ ∫⁻ _x in O, ∫⁻ _ξ in ball (0:Body d) 1, ENNReal.ofReal (C*K*b / ε) := by
      apply lintegral_mono
      intro x
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ
      apply ENNReal.ofReal_le_ofReal
      have hj : ‖ξ‖ ∈ Ico (0:ℝ) 1 := ⟨norm_nonneg _,mem_ball_zero_iff.mp hξ⟩
      have hnn : 0 ≤ C * J ‖ξ‖ / ε := div_nonneg (mul_nonneg hC (hp _ hj)) he.le
      refine le_trans (mul_le_mul_of_nonneg_left (H.le (by positivity)) hnn) ?_
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hJ _ hj) hC) hb) he.le
    _ ≤ _ := by
      rw [setLIntegral_const,setLIntegral_const,mul_right_comm]
      refine le_trans (mul_le_mul_left (mul_le_mul_right hs _) _) ?_
      rw [← ENNReal.ofReal_mul (by positivity),
        show C*K*b / ε * (B*ε) = C*K*b*B by field_simp]

#print axioms Projection.thin_upper

end NonLocalLib.Kernel.SliceLimit
