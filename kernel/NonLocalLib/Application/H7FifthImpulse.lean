module

public import NonLocalLib.Application.H7FifthResponse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Integrated transfer identity on a narrow sector
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}
open NonLocalLib.Application
open NonLocalLib.Application.H9Continue
variable [CompleteSpace E] {p q a : ℝ} {x y : ℝ → E} {smooth : Bool}
variable (A : Narrow K d θ) (ha : 0 < α) (ha' : α < 1)
  (S : Sectorial T K) (hK : 0 < K)


include A ha ha' in
theorem slab_commute (t : ℝ) (v : E) :
    slab α S hK t (T v) = T (slab α S hK t v) := by
  let X := fun r => Complex.I • exponential t (transfer α S hK) (line 1 r)
  have hi : Integrable X := (transfer_decay A ha ha' S hK).vertical_integrable zero_lt_one t
  have hj : Integrable (fun r => X r v) := (ContinuousLinearMap.apply ℂ E v).integrable_comp hi
  have he : ∀ r, X r (T v) = continuousOperator S hK (X r v) := by
    intro r
    have hz : line 1 r ∈ sectorPoints θ := right_sector A.angle (by simp [line])
    simp only [X,exponential,clm_smul,transfer_commute A ha ha' S hK hz,map_smul]
    rfl
  rw [slab,bromwich,clm_smul,clm_smul,map_smul,ContinuousLinearMap.integral_apply hi,
    ContinuousLinearMap.integral_apply hi]
  change H9Continue.normalization • (∫ r, X r (T v)) =
    H9Continue.normalization • continuousOperator S hK (∫ r, X r v)
  rw [← ContinuousLinearMap.integral_comp_comm _ hj]
  exact congrArg (fun y => H9Continue.normalization • y) (integral_congr_ae (Eventually.of_forall he))

include A ha ha' in
theorem slab_left (t : ℝ) (v : E) :
    slab α S hK t (T v) + (fracI α (slab α S hK) t) v = gammaWeight (1+α) t • T v := by
  obtain ⟨_,h⟩ := (stable_sub (k := 1) le_rfl (by norm_num) ha ha').exists
  have hC := transfer_decay A ha ha' S hK
  have hd := hC.scaled ha (narrow_slit A)
  let X := fun r => Complex.I • exponential t
    (fun z => scalarMode α z • transfer α S hK z) (line 1 r)
  let Y := fun r => Complex.I • exponential t (transfer α S hK) (line 1 r)
  let Z := fun r => Complex.I • exponential t (scalarMode (1+α)) (line 1 r)
  have hi : Integrable X := hd.vertical_integrable zero_lt_one t
  have hj : Integrable Y := hC.vertical_integrable zero_lt_one t
  have hi' : Integrable (fun r => X r v) := (ContinuousLinearMap.apply ℂ E v).integrable_comp hi
  have hj' : Integrable (fun r => Y r (T v)) :=
    (ContinuousLinearMap.apply ℂ E (T v)).integrable_comp hj
  have hg : (∫ r, Y r (T v)) + (∫ r, X r v) = (∫ r, Z r) • T v := by
    rw [← integral_add hj' hi',← integral_smul_const]
    apply integral_congr_ae
    filter_upwards with r
    have hz : line 1 r ∈ sectorPoints θ := right_sector A.angle (by simp [line])
    have hx := transfer_left A ha ha' S hK hz v
    simp only [X,Y,Z,exponential,clm_smul,← smul_add,hx,smul_eq_mul,mul_smul]
  rw [← ContinuousLinearMap.integral_apply hj,← ContinuousLinearMap.integral_apply hi] at hg
  unfold slab
  rw [hC.frac_bromwich ha zero_lt_one t,← scalar_inverse h hC.order zero_lt_one t,
    bromwich,bromwich,bromwich,clm_smul,clm_smul,← smul_add]
  exact congrArg (fun w => H9Continue.normalization • w) hg |>.trans (smul_smul _ _ _)

#print axioms slab_commute
#print axioms slab_left

end NonLocalLib.Application.H7.Fifth
