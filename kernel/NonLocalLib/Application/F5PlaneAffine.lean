module

public import NonLocalLib.Application.F5PlaneBinary
public import NonLocalLib.Application.F5PlaneVanish
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subquadratic growth gives a global linear profile
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}

theorem jensen (ha : 0 ≤ α) (ha' : α < 1) (hg : Grows α f)
    (hf : ∀ u w, diff w (diff w (diff w (diff w f))) u = 0)
    (x h : H) : second f x h = 0 := by
  obtain ⟨K,hK,bound⟩ := hg.scale ha
  have u := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have l := (power_vanish (K:=10*K*gauge α h)
    (by linarith : 1+α-2 < 0)).comp u
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto l
  filter_upwards [u.eventually (eventually_ge_atTop 1),
    u.eventually (eventually_ge_atTop ‖x‖)] with n hR hx
  have k := bound.stretched hK ha'.le hR hx h
  rw [binary hf,abs_mul,abs_of_nonneg (sq_nonneg _)] at k
  simp only [Function.comp_apply]
  rw [Real.rpow_sub (by positivity),Real.rpow_two,← mul_div_assoc,le_div_iff₀' (by positivity)]
  exact k

omit [InnerProductSpace ℝ H] in
theorem additive (h0 : f 0 = 0) (h : ∀ x z, second f x z = 0) (x y : H) :
    f (x+y) = f x + f y := by
  have doub (x : H) : f (x+x) = 2*f x := by
    have u := h x x
    rw [second,sub_self,h0,add_zero] at u
    linarith
  have m := h (x+y) (x-y)
  rw [second,show x+y+(x-y)=x+x by abel,show x+y-(x-y)=y+y by abel,doub,doub] at m
  linarith

variable [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

theorem liouville (hs : 0 < s) (hs' : s < 1) (ha : 0 ≤ α) (ha' : α < s)
    (hf : Harmonic s α f) (h0 : f 0 = 0) :
    ∃ v : H, ∀ x, f x = ⟪v,x⟫ := by
  cases subsingleton_or_nontrivial H with
  | inl h => exact ⟨0,fun x => by rw [Subsingleton.elim x 0,h0,inner_zero_right]⟩
  | inr h =>
    have m := jensen ha (ha'.trans hs') hf.growth (fourth hs hs' ha ha' hf)
    let a : H →+ ℝ := ⟨⟨f,h0⟩,additive h0 m⟩
    let v := a.toRealLinearMap hf.con
    refine ⟨(InnerProductSpace.toDual ℝ H).symm v,fun x => ?_⟩
    rw [InnerProductSpace.toDual_symm_apply]
    rfl

#print axioms liouville

end NonLocalLib.Application.F5.Planar
