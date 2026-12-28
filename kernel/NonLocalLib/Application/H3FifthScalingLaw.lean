module

public import NonLocalLib.Application.H3FifthStoppedLimit
public import NonLocalLib.Application.H3FifthUniformRatio

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · A marginal identity obtained directly from the attracting laws
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
namespace Variation
open Spatial LimitWalk
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {K : ℝ → E →L[ℝ] E} {n m L : ℕ} {C d a : ℝ}
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Y : ℕ → Ω → E} {A : W → ℝ → E} {V : W → E}

theorem fixed_time [Fintype I] [Nonempty I] (hs : SpatialMarginals I P Q B Y A)
    (ht : 0 ≤ t) :
    TendstoInDistribution (fun r ω => scaled B Y r ω t) atTop
      (fun w => A w t) (fun _ => P) Q := by
  let i : I := Classical.arbitrary I
  have h := (hs (fun _ => t)).continuous_comp (g := fun x : I → E => x i) (continuous_apply i)
  simpa only [Function.comp_def,vector,nonnegative,max_eq_left ht] using h

theorem fixed_ratio [SecondCountableTopology (E →L[ℝ] E)]
    [Fintype I] [Nonempty I] (hs : SpatialMarginals I P Q B Y A)
    (hn : 0 < n)
    (hr : Tendsto (fun m => atScale B m n) atTop (𝓝 (K n))) :
    Q.map (fun w => K n (A w 1)) = Q.map (fun w => A w (n:ℝ)⁻¹) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have h₁ := moving_operator (integer_law hs.one_time) hr
  have ht : Tendsto (fun m : ℕ => (n:ℝ)*m) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hp
  have h₂ := subsequence (fixed_time hs (inv_nonneg.mpr hp.le)) ht
  have he : (fun m ω => atScale B m n (normalized (integer B) Y m ω)) =
      (fun m : ℕ => fun ω => scaled B Y ((n:ℝ)*m) ω (n:ℝ)⁻¹) := by
    funext m ω
    unfold scaled
    rw [max_eq_left (inv_nonneg.mpr hp.le),mul_right_comm,
      mul_inv_cancel₀ hp.ne',one_mul,Nat.floor_natCast]
    change B ((n:ℝ)*m) ((B m).symm (B m (walk Y m ω))) = B ((n:ℝ)*m) (walk Y m ω)
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [he] at h₁
  exact tendstoInDistribution_unique _ h₁ h₂

#print axioms fixed_ratio

end Variation

end NonLocalLib.Application.H3Fifth
