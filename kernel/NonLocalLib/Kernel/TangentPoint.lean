module
public import NonLocalLib.Kernel.RadiusWeight
public import NonLocalLib.Kernel.RescaleBall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlling clipped directional differences by a ball remainder
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U : Set (Body d)} {δ : ℕ → ℝ}
  {q x ξ : Body d} {G : Body d → Body d} {w : Body d → ℝ}
  {μ : Measure (Body d)}

def along (q : Body d) (G : Body d → Body d) (y : Pair d) :=
  ⟪G y.2,direction q y.1⟫

theorem along_meas (q : Body d) (h : Measurable G) : Measurable (along q G) :=
  (readAlong_meas q).comp (measurable_fst.prodMk (h.comp measurable_snd))

theorem along_bound (hq : ‖q‖ = 1) (G : Body d → Body d) (y : Pair d) :
    |along q G y| ≤ ‖G y.2‖ := by
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [dir_unit hq,mul_one])

theorem tangent_point (hC : 0 ≤ C) (hJ : J ‖ξ‖ ∈ Icc 0 K)
    (he : 0 < ε) (w : Body d → ℝ) (G : Body d → Body d) (q x : Body d) :
    (weight C J ξ).toReal * clipped (chord (transverse d) ε w (ξ,x) - along q G (ξ,x)) ≤
      C*K*(|w (x+ε • ξ)-w x-⟪(x+ε • ξ)-x,G x⟫| / ε) := by
  have hn := hJ.1
  have hk := hn.trans hJ.2
  rw [weight,ENNReal.toReal_ofReal (by positivity)]
  by_cases hξ : ξ = 0
  · subst ξ
    rw [norm_zero,mul_zero,zero_mul]
    positivity
  have ht : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  refine (mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) _) (by positivity)).trans ?_
  have hd : chord (transverse d) ε w (ξ,x) - along q G (ξ,x) =
      (w (x+ε • ξ)-w x-⟪(x+ε • ξ)-x,G x⟫)/(ε*‖ξ‖) := by
    simp only [chord,transverse_increment,along,direction,radius,ite_eq_right hξ,add_sub_cancel_left,
      real_inner_smul_right,real_inner_smul_left]
    rw [real_inner_comm (G x) ξ]
    field_simp
  rw [hd,abs_div,abs_of_pos (mul_pos he ht)]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hJ.2 hC) (div_nonneg (abs_nonneg _) he.le))
  exact le_of_eq (by field_simp)

#print axioms along_meas
#print axioms along_bound
#print axioms tangent_point

end NonLocalLib.Kernel.BondPassage
