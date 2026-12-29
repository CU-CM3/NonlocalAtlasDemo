module
public import NonLocalLib.Application.I6FluxProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Inverting a coefficient without assuming pointwise bounds off the domain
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
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
namespace Form.Gap

variable {D : Form T B A} (G : Gap D)

def floorVal : ℝ≥0 := ⟨A-G.θ,sub_nonneg.mpr G.strict.le⟩

theorem floor_pos : 0 < (G.floorVal:ℝ) := sub_pos.mpr G.strict

theorem direct_lip : LipschitzWith G.k (fun x => A-G.c x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_sub_left]
  exact G.lip.dist_le_mul x y

theorem ends : ∀ᵐ x ∂baseVol T, (G.floorVal:ℝ) ≤ A-G.c x ∧ |A-G.c x| ≤ A+G.θ := by
  filter_upwards [G.cap] with x hx
  have hl := sub_le_sub_left ((le_abs_self _).trans hx) A
  have hp : 0 < A-G.c x := G.floor_pos.trans_le hl
  exact ⟨hl,by rw [abs_of_pos hp]; linarith only [(abs_le.mp hx).1]⟩

/-- Take the reciprocal only on the set of ellipticity. An extension from that
set avoids evaluating a reciprocal at points where an extension could vanish. -/
theorem reciprocal :
    ∃ b : Plane d → ℝ, LipschitzWith (G.k / G.floorVal^2) b ∧
      (∀ᵐ x ∂baseVol T, |b x| ≤ (G.floorVal:ℝ)⁻¹) ∧
      (∀ᵐ x ∂baseVol T, b x * (A-G.c x) = 1) := by
  let S := {x | (G.floorVal:ℝ) ≤ A-G.c x}
  have hl : LipschitzOnWith (G.k / G.floorVal^2) (fun x => (A-G.c x)⁻¹) S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hx' : 0 < A-G.c x := G.floor_pos.trans_le hx
    have hy' : 0 < A-G.c y := G.floor_pos.trans_le hy
    rw [dist_inv_inv₀ hx'.ne' hy'.ne',Real.norm_of_nonneg hx'.le,Real.norm_of_nonneg hy'.le,
      NNReal.coe_div,NNReal.coe_pow,div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (G.direct_lip.dist_le_mul x y) (sq_pos_of_pos G.floor_pos)
      (by rw [sq]; exact mul_le_mul hx hy G.floor_pos.le hx'.le)
  obtain ⟨b,hb,he⟩ := hl.extend_real
  refine ⟨b,hb,?_,?_⟩
  · filter_upwards [G.ends] with x hx
    have hp := G.floor_pos.trans_le hx.1
    rw [← he (show x ∈ S from hx.1),abs_of_pos (inv_pos.mpr hp)]
    simpa only [one_div] using one_div_le_one_div_of_le G.floor_pos hx.1
  filter_upwards [G.ends] with x hx
  rw [← he (show x ∈ S from hx.1),inv_mul_cancel₀ (G.floor_pos.trans_le hx.1).ne']

#print axioms floor_pos
#print axioms direct_lip
#print axioms ends
#print axioms reciprocal

end Form.Gap

end NonLocalLib.Application.I6.Graded.Fifth
