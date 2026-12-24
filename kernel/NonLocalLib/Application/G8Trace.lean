module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G8 · Models for the trace and Hardy inequalities

Calder and Slepčev, arXiv:1810.04351v2, PDF pp. 9–12.
The retrieved PDF and the archived file have different checksums.
These are related models and carry no edition-level certification.
-/

public section
namespace NonLocalLib.Application.G8Trace
open MeasureTheory Real Filter Topology

-- claim: G8-t2-2@1
/-- Balance the two local terms at the prescribed radius in (34).
For D the L² distance and H the combined weighted seminorm,
include the degenerate case D = 0 by passing to the small-radius
limit. The underlying trace construction is an input. -/
theorem trace_interpolation {T C H D α d R : ℝ}
    (hD : 0 ≤ D) (hd : 0 < d) (ha : d < α + 2) (hr : 0 < R)
    (hs : D^(2/(α+2)) ≤ R/2)
    (hlocal : ∀ r : ℝ, 0 < r → r ≤ R/2 →
      T ≤ C * (r^(-(d/2)) * D + r^((α+2-d)/2) * H)) :
    T ≤ C * (1+H) * D^(1-d/(α+2)) := by
  have hα := hd.trans ha
  have he : 0 < 1-d/(α+2) := sub_pos.mpr ((div_lt_one hα).mpr ha)
  rcases hD.eq_or_lt with e|h
  · subst D
    rw [zero_rpow he.ne', mul_zero]
    have hp : 0 < (α+2-d)/2 := by linarith
    have hd' : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have ht := ((hd'.rpow_const (p := (α+2-d)/2) (Or.inr hp.le)).mul_const H).const_mul C
    rw [zero_rpow hp.ne', zero_mul, mul_zero] at ht
    apply ge_of_tendsto ht
    filter_upwards [hd'.eventually (gt_mem_nhds (show 0 < R/2 by positivity))] with n hn
    simpa only [mul_zero, zero_add] using hlocal (1/((n:ℝ)+1)) (by positivity) hn.le
  have h₁ : 2/(α+2)*(-(d/2)) + 1 = 1-d/(α+2) := by field_simp; ring
  have h₂ : 2/(α+2)*((α+2-d)/2) = 1-d/(α+2) := by field_simp
  have hi := hlocal _ (rpow_pos_of_pos h _) hs
  rw [← rpow_mul h.le, ← rpow_mul h.le, ← rpow_add_one h.ne', h₁, h₂] at hi
  linarith

#print axioms trace_interpolation

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

-- claim: G8-t2-4@1
/-- Shrinking label cutoffs. The gradient error is supported
within distance rₙ of the labels, and bounded by the local weighted
energy plus a Hardy term. Those two integrability estimates and the
a.e. exclusion of the label points imply vanishing of the error
integral. Smooth approximation off the labels is not included. -/
theorem cutoff_limit {r : ℕ → ℝ} {d E H : X → ℝ} {G : ℕ → X → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hd : ∀ᵐ x ∂ν, 0 < d x)
    (he : Integrable E ν) (hh : Integrable H ν)
    (hm : ∀ n, AEStronglyMeasurable (G n) ν)
    (ht : ∀ n, ∀ᵐ x ∂ν, r n < d x → G n x = 0)
    (hb : ∀ n, ∀ᵐ x ∂ν, ‖G n x‖ ≤ E x + H x) :
    Tendsto (fun n => ∫ x, G n x ∂ν) atTop (𝓝 0) := by
  have h : ∀ᵐ x ∂ν, Tendsto (fun n => G n x) atTop (𝓝 0) := by
    filter_upwards [hd, ae_all_iff.mpr ht] with x hx hz
    apply tendsto_const_nhds.congr'
    filter_upwards [hr.eventually (gt_mem_nhds hx)] with i hi
    exact (hz i hi).symm
  have t := tendsto_integral_of_dominated_convergence (fun x => E x + H x)
    hm (he.add hh) hb h
  simpa using t

#print axioms cutoff_limit

-- claim: G8-t2-6@1
/-- Hardy bound via annular approximants. Assume the annular
integration-by-parts and Cauchy estimates with a = α+2−d, D the
weighted gradient norm and bₙ a vanishing inner boundary term.
Absorb the mixed product and pass to the whole-ball integral by
Fatou's lemma, obtaining the coefficient 4/a². -/
theorem hardy {a D : ℝ} {Y b : ℕ → ℝ} {F : ℕ → X → ℝ} {f : X → ℝ}
    (ha : 0 < a) (hb : Tendsto b atTop (𝓝 0))
    (hF : ∀ n, AEStronglyMeasurable (F n) ν)
    (ht : ∀ᵐ x ∂ν, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hn : ∀ n, (∫⁻ x, ‖F n x‖ₑ ∂ν) ≤ ENNReal.ofReal ((Y n)^2))
    (h : ∀ n, a * (Y n)^2 ≤ 2*D*Y n + b n) :
    (∫⁻ x, ‖f x‖ₑ ∂ν) ≤ ENNReal.ofReal (4*D^2/a^2) := by
  have h₁ : (∫⁻ x, ‖f x‖ₑ ∂ν) ≤ ∫⁻ x, liminf (fun n => ‖F n x‖ₑ) atTop ∂ν := by
    apply lintegral_mono_ae
    filter_upwards [ht] with x hx
    exact hx.eNorm.liminf_eq.ge
  have bound (n : ℕ) : (Y n)^2 ≤ 4*D^2/a^2 + 2*b n/a := by
    field_simp
    linarith [sq_nonneg (a * Y n - 2*D), mul_le_mul_of_nonneg_left (h n) ha.le]
  have lim := ENNReal.tendsto_ofReal (((hb.const_mul 2).div_const a).const_add (4*D^2/a^2))
  rw [mul_zero, zero_div, add_zero] at lim
  refine h₁.trans ((lintegral_liminf_le' (μ := ν) (f := fun n x => ‖F n x‖ₑ)
    (fun n => (hF n).aemeasurable.eNorm)).trans ?_)
  exact (liminf_le_liminf (Eventually.of_forall fun n =>
    (hn n).trans (ENNReal.ofReal_le_ofReal (bound n)))).trans lim.liminf_eq.le

#print axioms hardy

-- claim: G8-t2-10@1
/-- Local sign for the barrier of Proposition 2.9, used in
Theorem 2.10. In the radial expansion of the weighted divergence,
bound the log-density derivative contribution by C r (1+r^α).
This yields the coefficient in (39) at all sufficiently small
positive radii. No boundary comparison or uniqueness is asserted. -/
theorem sign_near_label {α β d C : ℝ}
    (ha : 0 < α) (hb : β < α+2-d) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ z : ℝ, z ≤ C*r*(1+|r|^α) →
      z + (d+β-2)*|r|^α + d+β-α-2 ≤ -(α+2-β-d)/2 := by
  let F := fun r : ℝ => C*r*(1+|r|^α) + (d+β-2)*|r|^α
  have h : Continuous F := by
    have hp := continuous_id.abs.rpow_const (p := α) (fun _ => Or.inr ha.le)
    exact ((continuous_const.mul continuous_id).mul (continuous_const.add hp)).add
      (continuous_const.mul hp)
  have h0 : F 0 = 0 := by simp [F, zero_rpow ha.ne']
  have ht := h.continuousAt (x := 0)
  rw [ContinuousAt, h0] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < (α+2-β-d)/2 by linarith))]
    with r hr z hz
  unfold F at hr
  linarith

#print axioms sign_near_label

end NonLocalLib.Application.G8Trace
