module

public import NonLocalLib.Application.I6FifthLapLoads
public import NonLocalLib.Application.I6FifthLipschitz
public import NonLocalLib.Application.I6FifthProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted gradient products and their dependence on the coefficient
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}

variable {c b : Plane d → ℝ} {θ ε : ℝ}
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (u v : Lp Z 2 (baseVol T))

def pairing (c : Plane d → ℝ) (u v : Lp Z 2 (baseVol T)) :=
  ∫ x, c x * ⟪u x,v x⟫ ∂baseVol T

theorem product_int (hc : Continuous c) (hb : ∀ᵐ x ∂baseVol T, |c x| ≤ θ) :
    Integrable (fun x => c x * ⟪u x,v x⟫) (baseVol T) := by
  have hi : Integrable (fun x => ⟪u x,v x⟫) (baseVol T) := L2.integrable_inner u v
  apply (hi.norm.const_mul θ).mono' (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards [hb] with x hx
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (c x)]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem product_diff (hc : Continuous c) (hb : Continuous b)
    (hθ : ∀ᵐ x ∂baseVol T, |c x| ≤ θ)
    (hε : ∀ x, dist (b x) (c x) ≤ ε) :
    |pairing c u v - pairing b u v| ≤ ε * ∫ x, ‖⟪u x,v x⟫‖ ∂baseVol T := by
  have hb' : ∀ᵐ x ∂baseVol T, |b x| ≤ ε + θ := by
    filter_upwards [hθ] with x hx
    have h := dist_triangle (b x) (c x) 0
    simpa only [Real.dist_eq,sub_zero] using h.trans (add_le_add (hε x)
      (by simpa using hx))
  have hi := product_int u v hc hθ
  have hj := product_int u v hb hb'
  rw [pairing,pairing,← integral_sub hi hj,← Real.norm_eq_abs,← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono ((hi.sub hj).norm) ((L2.integrable_inner u v).norm.const_mul ε)
  intro x
  change ‖c x * ⟪u x,v x⟫ - b x * ⟪u x,v x⟫‖ ≤ _
  rw [← sub_mul,norm_mul,← dist_eq_norm,dist_comm]
  exact mul_le_mul_of_nonneg_right (hε x) (norm_nonneg _)

theorem pairing_symm (c : Plane d → ℝ) : pairing c u v = pairing c v u := by
  unfold pairing
  simp_rw [real_inner_comm (u _) (v _)]

theorem pairing_expand (hc : Continuous c) (hb : ∀ᵐ x ∂baseVol T, |c x| ≤ θ) :
    pairing c (u+v) (u+v) = pairing c u u + 2*pairing c u v + pairing c v v := by
  have h₁ := product_int u u hc hb
  have h₂ := (product_int u v hc hb).const_mul 2
  have h₃ := product_int v v hc hb
  have h₄ : Integrable (fun x => c x * ⟪u x,u x⟫ + 2*(c x * ⟪u x,v x⟫)) (baseVol T) := h₁.add h₂
  rw [pairing,pairing,pairing,pairing,← integral_const_mul,← integral_add h₁ h₂,
    ← integral_add h₄ h₃]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add u v] with x hx
  simp only [hx,Pi.add_apply,inner_add_left,inner_add_right,real_inner_comm (v x) (u x)]
  ring

#print axioms product_diff
#print axioms pairing_expand

end NonLocalLib.Application.I6.Graded.Fifth
