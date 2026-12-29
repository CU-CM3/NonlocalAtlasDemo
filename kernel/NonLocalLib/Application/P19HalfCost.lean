module
public import NonLocalLib.Application.P19WorkData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · The price of a bond with one start in the body
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {d k : ℕ} {D U O : Set (Body d)} {w u : Body d → Body d}
variable {q e : Body d} {W f : ℝ → ℝ} {K a β M ε : ℝ} {δ : ℕ → ℝ}
open NonLocalLib.Application.P19.BoundedDeformation NonLocalLib.Application.P19
open NonLocalLib.Application.P18P19.BondFlow NonLocalLib.Kernel.Trajectory
variable {x u₀ v₀ : SliceField U (Body d)} {ρ T B C : ℝ} {load dload y : ℝ → SliceField U (Body d)}
variable {l : Radial} {p : Profile} {g : ℕ → Radial} {X V : ℕ → ℝ → SliceField U (Body d)}

/-- An internal jump is counted in full. A genuine boundary jump of the
zero extension is counted in one of the two orientations. -/
def bodyLimit [NeZero d] (k : ℕ) (x : SliceField U (Body d))
    (a β : ℝ) (W : ℝ → ℝ) :=
  lefm k U (⇑x) a β W + boundaryCost k U (zeroOutside x) β W / 2

theorem half_sum (u v : ℝ≥0∞) : (u+v+u)/2 = u + v/2 := by
  rw [add_right_comm,← two_mul,ENNReal.div_eq_inv_mul, mul_add,← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by simp),one_mul,ENNReal.div_eq_inv_mul]

theorem center_lefm [NeZero d] (hd : d = k + 1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O)
    (hM : 0 ≤ M) (hw : BoundedVersion x w M) :
    centerPrice hq U O W a β w =
      (lefm k O (zeroOutside x) a β W + lefm k U (⇑x) a β W)/2 := by
  rw [centerPrice,zero_lefm hd hk hq L hin hU hO hB hM hw,
    body_lefm hd hk hq L hin hU hb hM hw]

theorem center_formula [NeZero d] (hd : d = k + 1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hl : ThinLayer U B) (hM : 0 ≤ M) (hw : BoundedVersion x w M) :
    centerPrice hq U O W a β w = bodyLimit k x a β W := by
  rw [centerPrice,outer_price hd hk hq L hin hU hb hl hO hB hi hM hw,
    ← body_lefm hd hk hq L hin hU hb hM hw,charged,bodyLimit,half_sum]

theorem full_lower [NeZero d] (hd : d = k + 1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O)
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hM : 0 ≤ M) (hx : ∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M)
    {v : ℕ → SliceField U (Body d)} (hv : Tendsto v atTop (𝓝 x)) :
    (lefm k O (zeroOutside x) a β W + lefm k U (⇑x) a β W)/2 ≤
      liminf (fun n => ENNReal.ofReal (Horizon.PD (δ n) W f (v n))) atTop := by
  obtain ⟨w,hw⟩ := has_version hU hM hx
  rw [← center_lefm hd hk hq L hin hU hb hO hB hM hw]
  exact lower_price L hq hU hb hO hB hδ ht hM hw hv

/-- The interior lower bound for every bounded open body, every bounded
target, and every strong L² competitor, including unbounded sequences. -/
theorem interior_lower [NeZero d] (hd : d = k + 1) (hk : 0 < k)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hM : 0 ≤ M) (hx : ∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M)
    {v : ℕ → SliceField U (Body d)} (hv : Tendsto v atTop (𝓝 x)) :
    lefm k U (⇑x) a β W ≤
      liminf (fun n => ENNReal.ofReal (Horizon.PD (δ n) W f (v n))) atTop := by
  have hq := (axes d).norm_eq_one 0
  obtain ⟨O,hO,hB,hi⟩ := surrounding hb
  obtain ⟨w,hw⟩ := has_version hU hM hx
  have he := compare_windows L hq hU hb hO hB hδ ht hM hw hi
  rw [← zero_lefm hd hk hq L hin hU hO hB hM hw,
    ← body_lefm hd hk hq L hin hU hb hM hw] at he
  refine le_trans ?_ (full_lower hd hk hq L hin hU hb hO hB hδ ht hM hx hv)
  rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by simp)),mul_two]
  exact add_le_add he le_rfl

#print axioms half_sum
#print axioms center_lefm
#print axioms center_formula
#print axioms full_lower
#print axioms interior_lower

end NonLocalLib.Application.P19.IntegralGeometry
