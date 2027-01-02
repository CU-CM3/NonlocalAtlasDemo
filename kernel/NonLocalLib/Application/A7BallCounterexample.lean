module

public import NonLocalLib.Application.A7BallSlope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · A strictly interacting smooth-domain obstruction to (30)
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

open ProfileFlow RayleighFlow

variable {a c : ℝ} {J : Space → ℝ}

theorem datum_mean : (∫ x, datum x ∂μ) / μ.real univ = 5/7 := by
  change _ / V = _
  have := vol_pos
  rw [integral_congr_ae datum_ae,int_q]
  field_simp

def Violates (J : Space → ℝ) (A : Mass Ω →L[ℝ] Mass Ω) :=
  ∀ w, Mild A (forget μ datum) w → ∀ C : ℝ, 0 ≤ C → ∀ᶠ t in atTop,
    ¬ (∀ᵐ x ∂μ, |w t x-5/7| ≤ C*exp (-gap J Ω*t))

theorem Slope.violates {v : ℝ → State} {s : ℝ} {A : Mass Ω →L[ℝ] Mass Ω}
    (h : Slope J v s) (hs : 0 < s) (hv : Lifted Ω datum A v) : Violates J A := by
  intro w hw C hC
  filter_upwards [h.failure hs C hC,eventually_ge_atTop 0] with t ht h₀
  intro he
  apply ht
  filter_upwards [he,hv w hw t h₀,Lp.coeFn_sub (v t) (center datum),center_ae datum]
    with x hx hy hz hu
  rwa [hz,Pi.sub_apply,hu,datum_mean,hy]

-- claim: A7-t4-2@2
/-- Theorem 4.2. A continuous, compact radial density with strictly
positive internal interaction on a smooth connected ball. The L²
bound holds at (27). At precisely that exponent the rescaled uniform
norm grows linearly, even from the smooth datum |x|². -/
theorem sharp_threshold :
    ∃ (a c : ℝ) (J : Space → ℝ) (A : Mass Ω →L[ℝ] Mass Ω) (v : ℝ → State)
      (ha : Tuned a), Realizes a c J ∧ 0 < c ∧
      (∀ x ∈ Ω, ∀ y ∈ Ω, c ≤ J (x-y)) ∧
      Neumann J Ω A ∧ MassLaw Ω A ∧
      Represents Ω datum q ∧ (∀ x ∈ Ω, 0 ≤ q x ∧ q x < 1) ∧
      (∫ x, datum x ∂μ) / μ.real univ = 5/7 ∧
      Lifted Ω datum A v ∧ CenteredLaw J Ω datum v ∧
      0 < gap J Ω ∧ gap J Ω = rate a c ∧ gap J Ω = degree J Ω 0 ∧
      0 < slopeValue ha c ∧ Slope J v (slopeValue ha c) ∧ Violates J A := by
  obtain ⟨a,c,J,hJ⟩ := realize
  obtain ⟨_,A,hA,hM,hv⟩ := neumann_law opened bounded inhabited
    hJ.law.continuous hJ.law.base.nonneg hJ.law.base.even
  obtain ⟨v,hl,hc⟩ := hv datum
  have ht := hJ.slope hc
  refine ⟨a,c,J,A,v,hJ.tuned,hJ,hJ.pos,hJ.lower,hA,hM,⟨q_cont.continuousOn,datum_ae⟩,
    fun x hx => ⟨q_nonneg _,q_lt hx⟩,datum_mean,hl,hc,?_,hJ.gap_eq,?_,hJ.slope_pos,ht,
    ht.violates hJ.slope_pos hl⟩
  · rw [hJ.gap_eq,rate]
    exact mul_pos (mul_pos hJ.pos vol_pos) hJ.tuned.minimum_pos
  rw [hJ.degree_eq origin,hJ.gap_eq]
  simp [D,q]

#print axioms sharp_threshold

end NonLocalLib.Application.A7.Threshold
