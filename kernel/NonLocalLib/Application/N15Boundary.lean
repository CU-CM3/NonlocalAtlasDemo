module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N15 · radial powers in the boundary-distance argument

After polar coordinates the radial Jacobian has already been
included. The outer measure is volume restricted to the domain.
The geometric estimate for its boundary-distance integral and
the pointwise regularity estimates remain inputs.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
namespace NonLocalLib.Application.N15.Boundary

def near (d a p : ℝ) := d^a * ∫ r in (0:ℝ)..d, r^(p-1)
def far (d b q : ℝ) := d^b * ∫ r in Ioi d, r^(-q-1)

theorem near_value {d p : ℝ} (hd : 0 < d) (hp : 0 < p) (a : ℝ) :
    near d a p = d^(a+p)/p := by
  unfold near
  rw [integral_rpow (Or.inl (by linarith)),sub_add_cancel,Real.zero_rpow hp.ne',
    sub_zero,Real.rpow_add hd]
  ring

theorem far_value {d q : ℝ} (hd : 0 < d) (hq : 0 < q) (b : ℝ) :
    far d b q = d^(b-q)/q := by
  unfold far
  rw [integral_Ioi_rpow_of_lt (by linarith) hd,sub_add_cancel,
    sub_eq_add_neg b, Real.rpow_add hd]
  ring

theorem common_power {d ε a b p q : ℝ}
    (hd : 0 < d) (he : 0 < ε) (hp : ε ≤ p) (hq : ε ≤ q)
    (ea : a+p = 2*ε-1) (eb : b-q = 2*ε-1) :
    near d a p + far d b q ≤ 2/ε * d^(2*ε-1) := by
  rw [near_value hd (he.trans_le hp), far_value hd (he.trans_le hq), ea,eb]
  have hz : 0 ≤ d^(2*ε-1) := by positivity
  have u := div_le_div_of_nonneg_left hz he hp
  have v := div_le_div_of_nonneg_left hz he hq
  calc
    _ ≤ d^(2*ε-1)/ε + d^(2*ε-1)/ε := add_le_add u v
    _ = _ := by ring

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {d E : X → ℝ} {ε C D s : ℝ}

structure Layer (μ : Measure X) (d : X → ℝ) (ε D : ℝ) : Prop where
  positive : ∀ᵐ x ∂μ, 0 < d x
  integrable : Integrable (fun x => (d x)^(2*ε-1)) μ
  cost : (∫ x, (d x)^(2*ε-1) ∂μ) ≤ D/ε

theorem bound (he : 0 < ε) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h : Layer μ d ε D) (hm : AEStronglyMeasurable E μ) (hE : 0 ≤ᵐ[μ] E)
    (maj : ∀ᵐ x ∂μ, E x ≤ C * (2/ε * (d x)^(2*ε-1))) :
    Integrable E μ ∧ √(∫ x, E x ∂μ) ≤ √(2*C*D)/ε := by
  have hi := (h.integrable.const_mul (2/ε)).const_mul C
  have he' : Integrable E μ := hi.mono' hm (by
    filter_upwards [maj,hE] with x hx hx'
    rw [Real.norm_eq_abs,abs_of_nonneg hx']
    exact hx)
  refine ⟨he',?_⟩
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [div_pow,Real.sq_sqrt (by positivity)]
  refine (integral_mono_ae he' hi maj).trans ?_
  rw [integral_const_mul,integral_const_mul]
  calc
    _ ≤ C * (2/ε * (D/ε)) := by gcongr; exact h.cost
    _ = _ := by ring

-- claim: N15-result-2@2
/-- Proposition 3.6, p. 9. Insert θ = s + 1/2 − ε and
β = 1/2 − s into the near and far radial bounds. Given those
bounds and the boundary-distance estimate, the square-root
energy costs at most a constant times 1/ε. No Hölder estimate
for a solution is presumed to follow from this integration. -/
theorem low_order (_hs : 0 < s) (_hs' : s < 1/2) (he : 0 < ε) (he' : ε ≤ 1/4)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (h : Layer μ d ε D)
    (hm : AEStronglyMeasurable E μ) (hE : 0 ≤ᵐ[μ] E)
    (maj : ∀ᵐ x ∂μ, E x ≤ C *
        (near (d x) (-2*(1/2-s+s)) (2*(1/2-s+2*s-(s+1/2-ε))) +
         far (d x) 0 (2*(s+1/2-ε-s)))) :
    Integrable E μ ∧ √(∫ x, E x ∂μ) ≤ √(2*C*D)/ε := by
  refine bound he hC hD h hm hE ?_
  filter_upwards [h.positive,maj] with x hx m
  exact m.trans (mul_le_mul_of_nonneg_left
    (common_power hx he (by linarith) (by linarith) (by ring) (by ring)) hC)

-- claim: N15-result-3@2
/-- Propositions 3.12 and 3.16. For α = 1/2 − ε, β = 1 − s
and ℓ = 1 + s − 2ε the near radial exponent is 4ε−1.
The far bound can include the zero-extension pairs. Both rows
leave the same distance exponent 2ε−1. This proves the cost
after the pointwise reductions, not the reductions themselves. -/
theorem weighted (hs : 1/2 < s) (_hs' : s < 1) (he : 0 < ε) (he' : ε ≤ 1/5)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (h : Layer μ d ε D)
    (hm : AEStronglyMeasurable E μ) (hE : 0 ≤ᵐ[μ] E)
    (maj : ∀ᵐ x ∂μ, E x ≤ C *
        (near (d x) (2*(1/2-ε-(1-s)-s)) (2*(1-s+2*s-(1+s-2*ε))) +
         far (d x) (2*(1/2-ε+s-1)) (2*(1+s-2*ε-1)))) :
    Integrable E μ ∧ √(∫ x, E x ∂μ) ≤ √(2*C*D)/ε := by
  refine bound he hC hD h hm hE ?_
  filter_upwards [h.positive,maj] with x hx m
  exact m.trans (mul_le_mul_of_nonneg_left
    (common_power hx he (by linarith) (by linarith) (by ring) (by ring)) hC)

#print axioms low_order
#print axioms weighted
end NonLocalLib.Application.N15.Boundary
