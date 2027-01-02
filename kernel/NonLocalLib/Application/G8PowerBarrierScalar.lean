module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8BarrierJets
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · a uniform cubic remainder for arbitrary real exponents
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

def thirdCoeff (a s : ℝ) := a*(a-1)*(a-1-1)*s^(a-1-1-1)

theorem scalar (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |u| ≤ 1/2 →
      |(1+u)^a - (1 + a*u + a*(a-1)*u^2/2)| ≤ C*|u|^3 := by
  have hc : ContinuousOn (thirdCoeff a) (Icc (1/2:ℝ) 2) := by
    intro s hs
    exact (continuousAt_const.mul (Real.continuousAt_rpow_const s _
      (.inl (by linarith [hs.1])))).continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨|C|,abs_nonneg _,?_⟩
  intro u hu
  let p := fun t : ℝ => 1+t*u
  have hm (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : p t ∈ Icc (1/2:ℝ) 2 := by
    have h := abs_mul t u
    have he : |t*u| ≤ 1*(1/2) := h.le.trans
      (mul_le_mul (abs_le.mpr ht) hu (abs_nonneg _) zero_le_one)
    unfold p
    constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2]
  have hd (b t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      HasDerivAt (fun t => p t ^ b) (u*b*p t^(b-1)) t := by
    have h : HasDerivAt p u t := by
      simpa [p] using (((hasDerivAt_id' t).mul_const u).const_add 1)
    exact h.rpow_const (.inl (by linarith [(hm t ht).1]))
  let g := fun t => u*a*p t^(a-1)
  let k := fun t => (u*a)*(u*(a-1))*p t^(a-1-1)
  have hg (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : HasDerivAt g (k t) t := by
    simpa only [g,k,mul_assoc] using (hd (a-1) t ht).const_mul (u*a)
  have hk (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      HasDerivAt k (thirdCoeff a (p t)*u^3) t := by
    convert (hd (a-1-1) t ht).const_mul ((u*a)*(u*(a-1))) using 1
    unfold thirdCoeff
    ring
  have hb (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) : |thirdCoeff a (p t)*u^3| ≤ |C| * |u|^3 := by
    rw [abs_mul,abs_pow]
    have h := hC _ (hm t ⟨ht.1.le,ht.2.le⟩)
    rw [Real.norm_eq_abs] at h
    exact mul_le_mul_of_nonneg_right (h.trans (le_abs_self _)) (by positivity)
  have h := Barrier.second (by positivity : 0 ≤ |C| * |u|^3) (hd a) hg hk hb
  simp only [p,k,one_mul,zero_mul,add_zero,Real.one_rpow,mul_one] at h
  convert h using 3
  ring

end NonLocalLib.Application.G8.PowerBarrier
