module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The radial supersolution near a label

Calder and Slepčev, arXiv:1810.04351v2, (11) on PDF p. 4 and
Proposition 2.9 on p. 12, as used for Theorem 2.10 on p. 13.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Barrier
open Real Module Filter Metric Topology
open scoped Gradient
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {x y : E} {ρ : E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem power_diff (p : ℝ) (h : x ≠ y) :
    HasFDerivAt (fun z : E => ‖z - y‖ ^ p)
      ((p * ‖x - y‖ ^ (p - 2)) • innerSL ℝ (x - y)) x := by
  have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hsq : HasFDerivAt (fun z : E => ‖z - y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - y)) x := by
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id, two_smul] using
      (hasStrictFDerivAt_norm_sq (x - y)).hasFDerivAt.comp x
        ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)
  have hp := hsq.rpow_const (p := p/2) (.inl (pow_ne_zero 2 hn.ne'))
  simp only [← Real.rpow_natCast_mul (norm_nonneg _), Nat.cast_ofNat, smul_smul,
    show 2 * (p / 2) = p by ring, show 2 * (p / 2 - 1) = p - 2 by ring,
    show p / 2 * ‖x-y‖ ^ (p-2) * 2 = p * ‖x-y‖ ^ (p-2) by ring] at hp
  exact hp

theorem power_grad (p : ℝ) (h : x ≠ y) :
    ∇ (fun z : E => ‖z - y‖ ^ p) x = (p * ‖x - y‖ ^ (p - 2)) • (x - y) := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert power_diff p h using 1
  ext z
  simp

/-- Divergence in an arbitrary finite dimensional real inner product space. -/
def div (F : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ F x).toLinearMap

theorem div_radial {f : E → ℝ} {L : E →L[ℝ] ℝ} (hf : HasFDerivAt f L x) (y : E) :
    div (fun z => f z • (z - y)) x = (finrank ℝ E : ℝ) * f x + L (x - y) := by
  have ht := (hf.smul ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)).fderiv
  unfold div
  rw [show fderiv ℝ (fun z => f z • (z - y)) x =
      f x • ContinuousLinearMap.id ℝ E + L.smulRight (x - y) from ht]
  change LinearMap.trace ℝ E (f x • LinearMap.id + L.toLinearMap.smulRight (x - y)) = _
  rw [map_add, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight]
  simp [mul_comm]

/-- The flux in (39), centered at y with length b from (11). -/
def flux (ρ : E → ℝ) (y : E) (b a β : ℝ) (z : E) : E :=
  (ρ z ^ 2 * (1 + (b / ‖z - y‖) ^ a)) • ∇ (fun v : E => ‖v - y‖ ^ β) z

def factor (ρ : E → ℝ) (y : E) (b a β : ℝ) (z : E) : ℝ :=
  β * (ρ z ^ 2 * (‖z-y‖ ^ (β-2) + b ^ a * ‖z-y‖ ^ (β-a-2)))

theorem flux_eq {b : ℝ} (hb : 0 < b) (a β : ℝ) (h : x ≠ y) :
    flux ρ y b a β x = factor ρ y b a β x • (x-y) := by
  have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [flux, power_grad β h, smul_smul, factor, Real.div_rpow hb.le hr.le,
    show β - a - 2 = (β-2)-a by ring, Real.rpow_sub hr (β-2) a]
  congr 1
  ring

omit [FiniteDimensional ℝ E] in
theorem power_radial (p : ℝ) (h : x ≠ y) :
    ((p * ‖x - y‖ ^ (p - 2)) • innerSL ℝ (x - y)) (x-y) = p * ‖x-y‖ ^ p := by
  have hr : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  change p * ‖x-y‖ ^ (p-2) * inner ℝ (x-y) (x-y) = _
  rw [real_inner_self_eq_norm_sq, Real.rpow_sub hr, Real.rpow_two]
  field_simp

theorem flux_div {b : ℝ} (hb : 0 < b) (a β : ℝ) (h : x ≠ y)
    (hρ : DifferentiableAt ℝ ρ x) :
    div (flux ρ y b a β) x =
      β * (ρ x ^ 2 * ((finrank ℝ E + β - 2) * ‖x-y‖ ^ (β-2)
        + (finrank ℝ E + β - a - 2) * b ^ a * ‖x-y‖ ^ (β-a-2)) +
        2 * ρ x * fderiv ℝ ρ x (x-y) * (‖x-y‖ ^ (β-2) + b ^ a * ‖x-y‖ ^ (β-a-2))) := by
  have he : flux ρ y b a β =ᶠ[𝓝 x] (fun z => factor ρ y b a β z • (z-y)) := by
    filter_upwards [eventually_ne_nhds h] with z hz using flux_eq hb a β hz
  have hf := ((hρ.hasFDerivAt.pow 2).mul
    ((power_diff (β-2) h).add ((power_diff (β-a-2) h).const_mul (b ^ a)))).const_mul β
  rw [show div (flux ρ y b a β) x = div (fun z => factor ρ y b a β z • (z-y)) x by
        unfold div
        rw [he.fderiv_eq]]
  rw [div_radial (f := factor ρ y b a β) hf]
  have hs (s : ℝ) (T : E →L[ℝ] ℝ) : (s • T) (x-y) = s * T (x-y) := rfl
  have ha (U V : E →L[ℝ] ℝ) : (U + V) (x-y) = U (x-y) + V (x-y) := rfl
  simp only [factor, Pi.add_apply, ↓power_radial _ h, hs, ha, Nat.reduceSub, pow_one, two_smul]
  ring

/-- The error after moving half the leading negative term to the left
and dividing out the positive factor β r^(β-a-2). -/
def excess (ρ : E → ℝ) (y : E) (b a β : ℝ) (z : E) : ℝ :=
  ρ z ^ 2 * ((finrank ℝ E + β - 2) * ‖z-y‖ ^ a -
    b ^ a * (a+2-β-finrank ℝ E) / 2) +
    2 * ρ z * fderiv ℝ ρ z (z-y) * (‖z-y‖ ^ a + b ^ a)

omit [FiniteDimensional ℝ E] in
theorem excess_negative {a b β : ℝ} (hb : 0 < b) (ha : 0 ≤ a)
    (hlt : β < a+2-finrank ℝ E) (hp : 0 < ρ y) :
    excess ρ y b a β y < 0 := by
  simp only [excess, sub_self, norm_zero, map_zero, mul_zero, zero_mul, add_zero]
  refine mul_neg_of_pos_of_neg (sq_pos_of_pos hp) ?_
  have hd : 0 < a+2-β-finrank ℝ E := by linarith
  rcases eq_or_lt_of_le ha with rfl|ha
  · rw [rpow_zero, rpow_zero]
    linarith
  · rw [zero_rpow ha.ne', mul_zero, zero_sub]
    exact neg_neg_of_pos (by positivity)

omit [FiniteDimensional ℝ E] in
theorem excess_continuous {a : ℝ} (ha : 0 ≤ a) (b β : ℝ) (hc : ContDiffAt ℝ 1 ρ y) :
    ContinuousAt (excess ρ y b a β) y := by
  have ht : ContinuousAt (fun z : E => z - y) y := continuousAt_id.sub continuousAt_const
  have hr := ht.norm.rpow_const (p := a) (.inr ha)
  have hder := (hc.continuousAt_fderiv one_ne_zero).clm_apply ht
  exact ((hc.continuousAt.pow 2).mul ((continuousAt_const.mul hr).sub continuousAt_const)).add
    (((continuousAt_const.mul hc.continuousAt).mul hder).mul (hr.add continuousAt_const))

theorem excess_identity {b : ℝ} (hb : 0 < b) (a β : ℝ) (h : x ≠ y)
    (hρ : DifferentiableAt ℝ ρ x) :
    div (flux ρ y b a β) x +
      β/2*(a+2-β-finrank ℝ E) * ρ x ^ 2 * b ^ a * ‖x-y‖ ^ (β-a-2) =
        β * ‖x-y‖ ^ (β-a-2) * excess ρ y b a β x := by
  have hr : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hw : ‖x-y‖ ^ (β-2) = ‖x-y‖ ^ a * ‖x-y‖ ^ (β-a-2) := by
    rw [← Real.rpow_add hr, show a + (β-a-2) = β - 2 by ring]
  rw [flux_div hb a β h hρ, hw, excess]
  ring

-- claim: G8-t2-10@2
/-- Equation (39) for the actual gradient and divergence, with an arbitrary
center and the length b from (11). The bound holds on a punctured ball
and includes the density factor. This is the supersolution used for (45),
not a regularity theorem for the weak solution. -/
theorem barrier {a b β : ℝ} (hb : 0 < b) (ha : 0 ≤ a)
    (hβ : 0 < β) (hlt : β < a+2-finrank ℝ E)
    (hc : ContDiffAt ℝ 1 ρ y) (hp : 0 < ρ y) :
    ∃ c > 0, ∀ x, 0 < ‖x-y‖ → ‖x-y‖ ≤ c →
      div (flux ρ y b a β) x ≤
      -(β/2*(a+2-β-finrank ℝ E) * ρ x ^ 2 * b ^ a * ‖x-y‖ ^ (β-a-2)) ∧
      div (flux ρ y b a β) x < 0 := by
  have he := (excess_continuous ha b β hc).eventually
    (gt_mem_nhds (excess_negative hb ha hlt hp))
  have hn := he.and (hc.eventually (by simp))
  obtain ⟨r,hr,H⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨r / 2, by positivity, ?_⟩
  intro x hx hx'
  have hxy := sub_ne_zero.mp (norm_pos_iff.mp hx)
  obtain ⟨he',hc'⟩ := H (show x ∈ ball y r by rw [mem_ball, dist_eq_norm]; linarith)
  have h₀ := excess_identity hb a β hxy hc'.differentiableAt_one
  have h₁ := mul_neg_of_pos_of_neg (mul_pos hβ (Real.rpow_pos_of_pos hx (β-a-2))) he'
  have hd : 0 < a+2-β-finrank ℝ E := by linarith
  have h₂ : 0 ≤ β/2*(a+2-β-finrank ℝ E) * ρ x ^ 2 * b ^ a * ‖x-y‖ ^ (β-a-2) :=
    by positivity
  constructor <;> linarith

#print axioms barrier

end NonLocalLib.Application.G8.Barrier
