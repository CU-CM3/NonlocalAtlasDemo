module

public import NonLocalLib.Application.M7KernelGradient
public import NonLocalLib.Application.M7Minimum
public import NonLocalLib.Kernel.CellBox
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace NonLocalLib.Application.M7.Phases.Smooth

open NonLocalLib.Kernel.Optimality

variable {X E : Type*} [MeasurableSpace X] {μ ν ρ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Phases μ ν E} (H : L.Smooth ρ)

/-- The two weak equations (P) in the gradient realization of the
mean-free dual. The first equation reads ∂ₜ(∇Gu) = -∇w. The second is
the full obstacle inequality, not just the comparison estimate. -/
structure Evolution (T m : ℝ) where
  u : ℝ → Phase μ
  w : ℝ → Phase μ
  dw : ℝ → Flux μ E
  ac : AbsolutelyContinuousOnInterval (fun t => L.D (u t)) 0 T
  weak : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
    L.P (box μ (-1) 1) (u t) (w t) ∧
    (∫ x, u t x ∂μ) = m ∧ H.grad (w t) (dw t) ∧
    HasDerivAt (fun r => L.D (u r)) (-dw t) t

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    [MeasurableSpace E] [BorelSpace E] {m T ξ : ℝ}
    {H} (a b : H.Evolution T m)

theorem mixed_power (gap : ∀ᵐ x ∂μ, ξ ≤ L.ξ x) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      deriv (fun s => ‖L.D (a.u s) - L.D (b.u s)‖^2) t / 2 + ξ * ‖a.u t-b.u t‖^2 ≤
      H.B * Real.sqrt H.ratio * ‖a.u t-b.u t‖ * ‖L.D (a.u t)-L.D (b.u t)‖ := by
  filter_upwards [a.weak,b.weak] with t ha hb
  obtain ⟨va,ma,ga,da⟩ := ha
  obtain ⟨vb,mb,gb,db⟩ := hb
  have z := zeroMean (u := a.u t) (v := b.u t) (m := m) ⟨va.1,ma⟩ ⟨vb.1,mb⟩
  have i := (L.time_test va vb).trans (H.mixed _ z)
  rw [inner_sub_left (a.w t),H.green _ _ _ z ga,H.green _ _ _ z gb] at i
  have d := (da.sub db).norm_sq.deriv
  change deriv (fun s => ‖L.D (a.u s) - L.D (b.u s)‖^2) t =
    2 * ⟪L.D (a.u t) - L.D (b.u t),-a.dw t - -b.dw t⟫ at d
  rw [d,← map_sub,real_inner_comm,inner_sub_left,inner_neg_left,inner_neg_left]
  linarith only [i,L.lower gap (a.u t-b.u t)]

-- claim: M7-result-6@2
/-- Theorem 4.2 (4.5). Compare two weak evolutions at equal mass. The
dual estimate holds on the whole interval, and the phase field is unique
almost everywhere in time. Chemical potentials need not coincide. -/
theorem stability (ht : 0 ≤ T) (pos : 0 < ξ) (gap : ∀ᵐ x ∂μ, ξ ≤ L.ξ x) :
    (∀ t ∈ Icc 0 T, ‖L.D (a.u t)-L.D (b.u t)‖^2 ≤
      Real.exp ((H.B * Real.sqrt H.ratio)^2 / (2*ξ) * T) *
         ‖L.D (a.u 0)-L.D (b.u 0)‖^2) ∧
    (a.u 0 = b.u 0 → ∀ᵐ t ∂volume.restrict (Ioc 0 T), a.u t = b.u t) := by
  have c := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval (a.ac.sub b.ac)
  have j : AbsolutelyContinuousOnInterval
      (fun s => ‖L.D (a.u s)-L.D (b.u s)‖^2) 0 T := by
    simp only [sq]
    exact c.mul c
  have q := mixed_power a b gap
  have e := fun t (t0 : 0 ≤ t) (tT : t ≤ T) =>
    continuousDependence (C := H.B * Real.sqrt H.ratio) t0 pos
      (fun s => L.D (a.u s)) (fun s => L.D (b.u s)) (fun s => ‖a.u s-b.u s‖)
      (j.mono (by rw [uIcc_of_le t0,uIcc_of_le ht]; exact Icc_subset_Icc_right tT))
      (q.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right tT) le_rfl)))
  constructor
  · intro t htt
    exact (e t htt.1 htt.2).1.trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left htt.2 (by positivity))) (sq_nonneg _))
  · intro h
    filter_upwards [a.weak,b.weak,ae_restrict_mem measurableSet_Ioc] with t ha hb tm
    have z := zeroMean (u := a.u t) (v := b.u t) (m := m)
      ⟨ha.1.1,ha.2.1⟩ ⟨hb.1.1,hb.2.1⟩
    exact sub_eq_zero.mp (H.separates _ z (by
      rw [map_sub,(e t tm.1.le tm.2).2 (congrArg L.D h),sub_self]))

#print axioms stability

end NonLocalLib.Application.M7.Phases.Smooth
end
