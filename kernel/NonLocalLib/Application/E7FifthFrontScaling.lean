module

public import NonLocalLib.Application.E7FifthFrontLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · The speed in physical variables

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 10–25.
The normalization ρ=√(a/L) is applied only to the scalar length.
The exponent identity is proved for arbitrary positive height and
curvature, with no restriction on the radius.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] {a b C L t s : ℝ}

def profile (a b : ℝ) (x : E) := a*(max (b-‖x‖) 0)^2

def advance (C L a s : ℝ) := C*L^((1/2:ℝ)+s)*a^((1/2:ℝ)-s)

theorem rescale_speed (hL : 0 < L) (ha : 0 < a) (C s : ℝ) :
    C * L * (√(a/L))^(1-2*s) = advance C L a s := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity : 0 ≤ a/L),
    show (1/2:ℝ)*(1-2*s) = 1/2-s by ring,Real.div_rpow ha.le hL.le]
  have h : L^(1/2+s) * L^(1/2-s) = L := by
    rw [← Real.rpow_add hL,show (1/2+s)+(1/2-s) = 1 by ring, Real.rpow_one]
  unfold advance
  rw [← mul_div_assoc,div_eq_iff (Real.rpow_pos_of_pos hL _).ne']
  calc
    C * L * a^(1/2-s) = C * (L^(1/2+s) * L^(1/2-s)) * a^(1/2-s) := by rw [h]
    _ = _ := by ring

theorem rescale_cap (hL : 0 < L) (ha : 0 < a) (b : ℝ) (x : E) :
    cap L (√(a/L)) b x = profile a b x := by
  have hρ : 0 < √(a/L) := by positivity
  unfold cap profile
  by_cases hx : 0 ≤ b-‖x‖
  · rw [max_eq_left (mul_nonneg hρ.le hx),max_eq_left hx,mul_pow,Real.sq_sqrt
      (by positivity : 0 ≤ a/L),← mul_assoc,mul_div_cancel₀ _ hL.ne']
  rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hρ.le (not_le.mp hx).le),
    max_eq_right (not_le.mp hx).le]
  ring

theorem profile_nonneg (ha : 0 < a) (b : ℝ) (x : E) : 0 ≤ profile a b x := by
  unfold profile
  positivity

theorem profile_mono (ha : 0 < a) (h : b ≤ C) (x : E) :
    profile a b x ≤ profile a C x := by
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (sub_le_sub h le_rfl) le_rfl) 2) ha.le

variable [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Nontrivial E] {U : ℝ → E → ℝ} {c k : ℝ}

theorem small_front (hs : s ∈ Ioo (0:ℝ) (1/2)) (hc : 0 < c) (hk : 0 < k)
    (hL : 0 < L) (ha : 0 < a) (hU : FromRegularized s c k L U)
    (h₀ : ∀ x, U 0 x ≤ profile a b x) (ht : 0 < t) (x : E) :
    precise (U t) x ≤
      profile a (b + advance (frontConstant E s c k) L a s*t) x := by
  have hρ : 0 < √(a/L) := by positivity
  have hv := low_speed E hs hc hk hL hρ (initialMass E L b)
  rw [rescale_speed hL ha] at hv
  have h₀' (x : E) : U 0 x ≤ cap L (√(a/L)) b x := by
    rw [rescale_cap hL ha]
    exact h₀ _
  exact (front_slice hL hρ hv hU h₀' ht x).trans_eq (rescale_cap hL ha _ _)

theorem all_front (hs : s ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hk : 0 < k)
    (hL : 0 < L) (ha : 0 < a) (b : ℝ) :
    ∃ C > (0:ℝ), ∀ U : ℝ → E → ℝ, FromRegularized s c k L U →
      (∀ x, U 0 x ≤ profile a b x) → ∀ t > 0, ∀ x,
      precise (U t) x ≤ profile a (b+C*t) x := by
  have hρ : 0 < √(a/L) := by positivity
  obtain ⟨C,hv⟩ := general_speed E hs hc hk hL hρ (initialMass E L b)
  refine ⟨C,hv.pos,?_⟩
  intro U hU h₀ t ht x
  have h₀' (y : E) : U 0 y ≤ cap L (√(a/L)) b y := by
    rw [rescale_cap hL ha]
    exact h₀ _
  exact (front_slice hL hρ hv hU h₀' ht x).trans_eq (rescale_cap hL ha _ _)

#print axioms small_front
#print axioms all_front

end NonLocalLib.Application.E7Fifth
