module

public import NonLocalLib.Kernel.Threshold
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Corrected frequency with a power threshold

The derivative of a pointwise maximum can fail to exist. We construct a monotone
representative on the entire interval and identify it at differentiability points.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace NonLocalLib.Kernel.Frequency

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {r R d p B C : ℝ} {H D e : ℝ → ℝ} {U V : ℝ → E}

/-- A linear correction absorbs a flux defect bounded by a multiple of D. -/
def corrected (d C : ℝ) (H D : ℝ → ℝ) (r : ℝ) : ℝ :=
  (1 + C * r) * (d + 2 * ratio H D r)

/-- The chosen value on contact is the logarithmic derivative of the power branch
multiplied by the radial weight. -/
def truncated (d p C : ℝ) (H D : ℝ → ℝ) : ℝ → ℝ :=
  Threshold.select (fun r => H r - r ^ (d + p)) (corrected d C H D)
    (fun r => (1 + C * r) * (d + p))

/-- Mass with a power floor. -/
def envelope (d p : ℝ) (H : ℝ → ℝ) (r : ℝ) : ℝ := max (H r) (r ^ (d + p))

theorem RadialAt.corrected_derivative (h : RadialAt d H D e U V r)
    (hd : 0 ≤ d) (hB : 0 ≤ B) (hC : 2 * B ≤ C) (hr : C * r ≤ 1)
    (hD : 0 ≤ D r) (he : e r ≤ B * D r) :
    ∃ v, HasDerivAt (corrected d C H D) v r ∧ 0 ≤ v := by
  have h1 := ((hasDerivAt_id' r).const_mul C).const_add 1
  have h2 := (h.derivative.const_mul 2).const_add d
  refine ⟨_, h1.mul h2, ?_⟩
  have h0 := h.radius
  have hp := h.pos
  have hc0 : 0 ≤ C := by linarith
  have hweight : 0 ≤ 1 + C * r := by positivity
  have hbound : (1 + C * r) * e r ≤ C * D r := calc
    _ ≤ (1 + C * r) * (B * D r) := mul_le_mul_of_nonneg_left he hweight
    _ ≤ 2 * (B * D r) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hB hD)
    _ = (2 * B) * D r := by ring
    _ ≤ C * D r := mul_le_mul_of_nonneg_right hC hD
  have hsq := sq_nonneg ‖V r - (D r / H r) • U r‖
  have hq : 0 ≤ 2 * r / H r := by positivity
  have hsum := add_nonneg (add_nonneg (mul_nonneg hc0 hd)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hweight) (mul_nonneg hq hsq)))
    (mul_nonneg hq (sub_nonneg.mpr hbound))
  unfold ratio
  convert hsum using 1
  ring

/-- Control across arbitrarily many changes of branch, with the radial estimates
required only where the surface mass meets or exceeds the floor. -/
theorem monotone_truncated (hd : 0 ≤ d) (hp : 0 ≤ p) (hB : 0 ≤ B) (hC : 2 * B ≤ C)
    (hR : C * R ≤ 1) (hm : ContinuousOn H (Ioo 0 R))
    (h : ∀ r ∈ Ioo 0 R, r ^ (d + p) ≤ H r →
      RadialAt d H D e U V r ∧ 0 ≤ D r ∧ e r ≤ B * D r) :
    MonotoneOn (truncated d p C H D) (Ioo 0 R) := by
  have hc0 : 0 ≤ C := by linarith
  apply Threshold.monotone
  · exact hm.sub (fun x hx => (Real.continuousAt_rpow_const x (d + p)
      (Or.inl hx.1.ne')).continuousWithinAt)
  · intro x _ y _ hxy
    exact mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left hxy hc0) 1) (add_nonneg hd hp)
  · intro a b sub hg
    apply increasing (convex_Icc _ _)
    intro r hr
    have hI := sub hr
    obtain ⟨j, hD, he⟩ := h r hI (sub_nonneg.mp (hg r hr))
    exact j.corrected_derivative hd hB hC
      ((mul_le_mul_of_nonneg_left hI.2.le hc0).trans hR) hD he
  · intro r hr hzero
    have h0 := hr.1
    have hEq := sub_eq_zero.mp hzero
    have j := (h r hr hEq.ge).1
    let v := d / r * H r + 2 * D r - (d + p) * r ^ (d + p - 1)
    refine ⟨v, j.dMass.sub (Real.hasDerivAt_rpow_const (Or.inl h0.ne')), ?_⟩
    have hpos := j.pos
    have hw : 0 ≤ (1 + C * r) * r / H r := by positivity
    have he : corrected d C H D r - (1 + C * r) * (d + p) =
        ((1 + C * r) * r / H r) * v := by
      dsimp [corrected, ratio, v]
      rw [Real.rpow_sub_one h0.ne', ← hEq]
      field_simp
    constructor
    · intro hv
      exact sub_nonpos.mp (he.trans_le (mul_nonpos_of_nonneg_of_nonpos hw hv))
    · intro hv
      exact sub_nonneg.mp ((mul_nonneg hw hv).trans_eq he.symm)

/-- Agreement with the logarithmic formula whenever the envelope is differentiable.
At a contact point, touching the floor from above fixes its derivative. -/
theorem truncated_eq (hr : 0 < r)
    (h : r ^ (d + p) ≤ H r → RadialAt d H D e U V r)
    (hdiff : DifferentiableAt ℝ (envelope d p H) r) :
    truncated d p C H D r =
      (r + C * r ^ 2) * deriv (fun x => Real.log (envelope d p H x)) r := by
  unfold truncated Threshold.select
  by_cases hpos : r ^ (d + p) < H r
  · rw [ite_eq_left (sub_pos.mpr hpos)]
    have j := h hpos.le
    have hp := j.pos
    have heq : envelope d p H =ᶠ[𝓝 r] H := by
      filter_upwards [(Real.continuousAt_rpow_const r (d+p) (Or.inl hr.ne')).eventually_lt
        j.dMass.continuousAt hpos] with t ht
      exact max_eq_left ht.le
    have hder := j.dMass.congr_of_eventuallyEq heq
    have hev : envelope d p H r = H r := max_eq_left hpos.le
    rw [(hder.log (hev.trans_ne hp.ne')).deriv, hev, corrected, ratio]
    field_simp
  · have hle := le_of_not_gt hpos
    rw [ite_eq_right (not_lt.mpr (sub_nonpos.mpr hle))]
    have heq : envelope d p H r = r ^ (d + p) := max_eq_right hle
    have hp := Real.rpow_pos_of_pos hr (d+p)
    have hmin : IsLocalMin (envelope d p H - (fun x : ℝ => x ^ (d + p))) r := by
      filter_upwards with t
      simp only [Pi.sub_apply, heq, sub_self]
      exact sub_nonneg.mpr (le_max_right _ _)
    have hder := hmin.hasDerivAt_eq_zero
      (hdiff.hasDerivAt.sub (Real.hasDerivAt_rpow_const (Or.inl hr.ne')))
    rw [(hdiff.hasDerivAt.log (heq.trans_ne hp.ne')).deriv,
      sub_eq_zero.mp hder, heq, Real.rpow_sub_one hr.ne']
    field_simp

end NonLocalLib.Kernel.Frequency
