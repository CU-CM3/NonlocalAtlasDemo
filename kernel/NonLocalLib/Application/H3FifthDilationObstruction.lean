module

public import NonLocalLib.Application.H3FifthRealSymbol
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Excluding homogeneous operator exponents for the stable time mixture
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Real
namespace Orbit
variable {z : ℂ} {g d : ℝ → ℝ} {a b h L R p : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → ℝ} {T : V ≃L[ℝ] V} {B q : ℝ}
open Kinetic
variable [ProperSpace V] [Nontrivial V] {ψ φ : V → ℂ} {κ : ℝ}

/-- An operator-stable law has this form after passing to the real
part of a characteristic exponent. The translation in a non-strict
operator-stability identity disappears when taking the modulus. -/
def OperatorForm (φ : V → ℂ) : Prop :=
  ∃ F : V → ℝ, Scales F ∧ ∀ v, ‖φ v‖ = exp (-F v)

omit [Nontrivial V] in
theorem ray_escapes (h : Scales (fun v => (ψ v).re))
    (hz : 0 < z.re) {k : ℝ → V} (he : ∀ r > 0, ψ (k r) = (r:ℂ)*z)
    (R : ℝ) : ∀ᶠ r : ℝ in atTop, R ≤ ‖k r‖ := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:V) R).exists_bound_of_continuousOn
    h.continuous.continuousOn
  filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (C/z.re)] with r hr hR
  by_contra! hlt
  have hm : k r ∈ Metric.closedBall (0:V) R := by simpa using hlt.le
  have hh := (le_abs_self (ψ (k r)).re).trans (hC _ hm)
  rw [he _ hr,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hh
  exact ((div_lt_iff₀ hz).mp hR).not_ge hh

-- claim: H3-t4-3@1
/-- Journal pp. 633–634. An operator-scaled spatial exponent and
the stable mixture (4.9) exclude every positive real log-modulus
having linear operator scaling. The proof derives the two-sided
growth bounds and uses the time resolvent instead of (4.10). -/
theorem excludes_operator_form (hg : Stable g β κ) (ht : 0 < t)
    (hm : Mixture g β t ψ φ) (h : Scales (fun v => (ψ v).re))
    (hs : ∀ r : ℝ, 0 < r → ∃ T : V ≃L[ℝ] V, ∀ v, ψ (T v) = (r:ℂ)*ψ v) :
    ¬ OperatorForm φ := by
  rintro ⟨G,hG,hf⟩
  obtain ⟨b,p,R,hb,hp,hh⟩ := hG.fast hf
  obtain ⟨_,_,C,a,_,_,hc,ha,hc'⟩ := h.growth
  obtain ⟨v,hv⟩ := exists_ne (0:V)
  have hz : 0 < (ψ v).re := h.positive v hv
  have h₁ (r : ℝ) : ∃ u : V, 0 < r → ψ u = (r:ℂ)*ψ v := by
    by_cases hr : 0 < r
    · obtain ⟨T,hT⟩ := hs r hr
      exact ⟨T v,fun _ => hT _⟩
    exact ⟨0,fun h' => (hr h').elim⟩
  choose k hk using h₁
  refine orbit_no_decay hg hz.le ht (div_pos hp ha)
    (mul_pos hb (Real.rpow_pos_of_pos (div_pos hz hc) (p/a))) ?_
  filter_upwards [eventually_gt_atTop 0,ray_escapes h hz hk 1,
    ray_escapes h hz hk R] with r hr hl hR
  rw [← hm.on_ray hk hr]
  apply (hh _ hR).trans
  have hu := (hc' _ hl).2
  rw [hk r hr,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hu
  rw [Real.exp_le_exp,neg_mul,neg_mul,mul_assoc,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (power_lower hz ha hp hr (norm_nonneg _) hu hc) hb.le

#print axioms excludes_operator_form

end Orbit

end NonLocalLib.Application.H3Fifth
