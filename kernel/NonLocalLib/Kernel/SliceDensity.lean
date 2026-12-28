module

public import NonLocalLib.Kernel.SliceDerivative
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Uniqueness of the absolutely continuous density off a finite set -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable (R S : Derivative D u)

def Test.smooth (v : ℝ → ℝ) (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v) (hc : HasCompactSupport v)
    (hd : tsupport v ⊆ D) : Test D where
  φ := v
  d := _root_.deriv v
  deriv x := (hv.differentiable (by simp) x).hasDerivAt
  continuous := hv.continuous_deriv (by simp)
  compact := hc
  inside := hd

theorem Derivative.no_atoms (q : Test D) (h : ∀ t ∈ R.J, q.φ t = 0) :
    -(∫ x in D, u x*q.d x) = ⟪R.g,q.field⟫ := by
  rw [R.weak q,inner_on,Finset.sum_eq_zero (fun i hi => by rw [h _ hi,mul_zero]),add_zero]

theorem deriv_pair (v w : ScalarField) (q : Test D) :
    (∫ x, q.φ x • (v x-w x)) = ⟪v,q.field⟫ - ⟪w,q.field⟫ := by
  rw [← inner_sub_left,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub v w,
    (q.cont.memLp_of_hasCompactSupport (p := 2) (μ := volume) q.compact).coeFn_toLp]
      with x hx hy
  rw [Real.inner_apply,smul_eq_mul,mul_comm]
  exact congrArg₂ (· * ·) hx.symm hy.symm

theorem Derivative.density_unique (hD : IsOpen D) :
    (R.g : ℝ → ℝ) =ᵐ[volume.restrict D] S.g := by
  let F := (↑(R.J ∪ S.J) : Set ℝ)
  have hF : F.Finite := Finset.finite_toSet _
  have hO := hD.sdiff hF.isClosed
  have hi := ((Lp.memLp R.g).sub (Lp.memLp S.g)).locallyIntegrable (by norm_num)
  have h : ∀ᵐ x ∂volume, x ∈ D \ F → (R.g x - S.g x) = 0 := by
    apply hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := fun x => R.g x-S.g x)
      (hi.locallyIntegrableOn _)
    intro v hv hc hs
    let q := Test.smooth v hv hc (fun _ hx => (hs hx).1)
    have hz (x : ℝ) (hx : x ∈ F) : q.φ x = 0 := by
      by_contra hn
      exact (hs (q.support hn)).2 hx
    have hr := R.no_atoms q (fun t ht => hz _ (Finset.mem_union.mpr (Or.inl ht)))
    have hs' := S.no_atoms q (fun t ht => hz _ (Finset.mem_union.mpr (Or.inr ht)))
    exact (deriv_pair R.g S.g q).trans (sub_eq_zero.mpr (hr.symm.trans hs'))
  have h₀ : ∀ᵐ x ∂volume, x ∉ F := by
    rw [ae_iff]
    simpa using hF.measure_zero (volume : Measure ℝ)
  rw [Filter.EventuallyEq,ae_restrict_iff' hD.measurableSet]
  filter_upwards [h,h₀] with x hx h₁ hy
  exact sub_eq_zero.mp (hx ⟨hy,h₁⟩)

#print axioms Derivative.no_atoms
#print axioms deriv_pair
#print axioms Derivative.density_unique
end NonLocalLib.Kernel.SliceLimit
