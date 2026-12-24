module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10Shift
import Mathlib.Tactic.Abel
public import Mathlib.Basic.Real.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional Metric
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

open scoped FourierTransform Real

namespace Inversion

variable {n : ℕ} {s t : ℝ}

open NonLocalLib.Application.C10.Derivative

/-- Work in the one-coordinate Euclidean line, with its canonical
positive unit vector. -/
def coord (x : Space 1) := ⟪axis 1,x⟫

theorem coord_id (x : Space 1) : coord x • axis 1 = x := by
  simpa only [Fin.sum_univ_one,coord,axis] using
    (EuclideanSpace.basisFun (Fin 1) ℝ).sum_repr' x

theorem coord_norm (x : Space 1) : |coord x| = ‖x‖ := by
  have h := congrArg norm (coord_id x)
  rw [norm_smul,unit,mul_one,Real.norm_eq_abs] at h
  exact h

def signedPower (s : ℝ) (x : ℝ) := |x|^(s-1) * Real.sign x

theorem scalarKernel (s : ℝ) (x : Space 1) :
    coord (recoveryKernel s x) = signedPower s (coord x) := by
  by_cases hx : x = 0
  · simp [hx,recoveryKernel,coord,signedPower]
  have he (u : ℝ) : u = |u| * Real.sign u := by
    rcases lt_trichotomy u 0 with h|h|h
    · rw [Real.sign_of_neg h,abs_of_neg h]; ring
    · simp [h]
    · rw [Real.sign_of_pos h,abs_of_pos h,mul_one]
  rw [recoveryKernel,coord,real_inner_smul_right]
  change _ * coord x = _
  rw [signedPower,coord_norm]
  conv_lhs => rw [he (coord x),coord_norm]
  rw [← mul_assoc,← Real.rpow_add_one
    (norm_ne_zero_iff.mpr hx)]
  congr 2
  push_cast
  ring

def atomFunction (s : ℝ) (a b x : Space 1) :=
  signedPower s (coord x - coord b) - signedPower s (coord x - coord a)

theorem atomFormula (s : ℝ) (a b x : Space 1) :
    atomFunction s a b x = coord (delta s (a-b) (x-b)) := by
  have he : x-b-(a-b) = x-a := by abel
  have h (y z : Space 1) : coord (y-z) = coord y - coord z := inner_sub_right _ _ _
  rw [atomFunction,delta,he,h,scalarKernel,scalarKernel,h,h]

theorem scalarGrad (s : ℝ) (φ : Space 1 → Space 1) (x : Space 1) :
    grad s (coord ∘ φ) x = div s φ x • axis 1 := by
  unfold grad gradient div divergence
  rw [← integral_smul_const]
  apply integral_congr_ae
  filter_upwards with z
  let k := kernel (normalization 1 s) s z
  change (coord (φ (x+z)) - coord (φ x)) • k = ⟪φ (x+z)-φ x,k⟫ • axis 1
  have he (u w : Space 1) : coord u • w = ⟪u,w⟫ • axis 1 := by
    have h : ⟪u,w⟫ = coord u * coord w := by
      calc
        _ = ⟪coord u • axis 1,w⟫ := by rw [coord_id]
        _ = _ := real_inner_smul_left _ _ _
    rw [h,mul_smul,coord_id]
  rw [← he]
  simp only [coord,inner_sub_right]

theorem atomValue (hs : 0 < s) (hs' : s < 1) (a b : Space 1)
    {φ : Space 1 → Space 1} (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    coord (φ a) - coord (φ b) = normalization 1 (-s) *
      ∫ x, atomFunction s a b x * div s φ x := by
  have hd' : ContDiff ℝ ∞ (coord ∘ φ) := contDiff_const.inner ℝ hd
  have hc' : HasCompactSupport (coord ∘ φ) := hc.comp_left (by simp [coord])
  apply (fundamentalTheorem hs hs' hd' hc' b a).trans
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [scalarGrad,real_inner_smul_right,atomFormula,delta,
    show x-b-(a-b)=x-a by abel,coord,real_inner_comm (axis 1),mul_comm]

-- claim: C10-t3-26@1
/-- Theorem 3.26, p. 27, (3.29). On the canonical one-coordinate
Euclidean line every pair of distinct points gives the signed power
difference in the paper. Its fractional gradient measure is precisely
the stated two-atom difference on all Borel sets, so this BV function
lies outside the distributional Sobolev space. -/
theorem twoAtoms (hs : 0 < s) (hs' : s < 1) {a b : Space 1} (hab : a ≠ b) :
    (∀ f : Space 1 → ℝ, WeakL1 s f → Integrable f ∧ BddAbove (tests s f)) ∧
    Integrable (atomFunction s a b) ∧ BddAbove (tests s (atomFunction s a b)) ∧
    (∃ D, Polar s (atomFunction s a b) D ∧
      ∀ A : Set (Space 1), MeasurableSet A →
        D A = (((Measure.dirac b).real A - (Measure.dirac a).real A) / normalization 1 (-s)) • axis 1) ∧
    ¬ WeakL1 s (atomFunction s a b) := by
  classical
  refine ⟨?_,?_⟩
  · rintro f ⟨hf,v,hv⟩
    exact ⟨hf,(boundedTests (polarOfRepresentation hv)).1⟩
  let c := normalization 1 (-s)
  have hc : 0 < c := normPos 1 (by linarith) (by linarith)
  have hi : Integrable (atomFunction s a b) := by
    have h := (shift hs hs' (a-b)).1.comp_sub_right b
    exact (h.const_inner (𝕜:=ℝ) (axis 1)).congr (ae_of_all _ fun x => (atomFormula s a b x).symm)
  let μ := Measure.dirac b + Measure.dirac a
  let w := fun x : Space 1 => if x = b then c⁻¹ • axis 1 else -(c⁻¹ • axis 1)
  have hw : represents s (atomFunction s a b) μ w := by
    refine ⟨(integrable_dirac (by finiteness)).add_measure (integrable_dirac (by finiteness)),?_⟩
    intro φ hd hcp
    have h := atomValue hs hs' a b hd hcp
    unfold μ
    rw [integral_add_measure (integrable_dirac (by finiteness))
      (integrable_dirac (by finiteness)),integral_dirac,integral_dirac]
    simp only [w,ite_eq_left rfl,ite_eq_right hab,inner_neg_right,real_inner_smul_right,
      real_inner_comm (axis 1)]
    change _ = -(c⁻¹ * coord (φ b) + -(c⁻¹ * coord (φ a)))
    rw [show -(c⁻¹ * coord (φ b) + -(c⁻¹ * coord (φ a))) =
      c⁻¹ * (coord (φ a) - coord (φ b)) by ring,h]
    change _ = c⁻¹ * (c * _)
    rw [inv_mul_cancel_left₀ hc.ne']
  let D := μ.withDensityᵥ w
  have hD : Polar s (atomFunction s a b) D := polarOfRepresentation hw
  have he (A : Set (Space 1)) (hA : MeasurableSet A) :
      D A = (((Measure.dirac b).real A - (Measure.dirac a).real A) / normalization 1 (-s)) • axis 1 := by
    unfold D
    rw [withDensityᵥ_apply hw.1 hA]
    unfold μ
    rw [← integral_indicator hA,
      integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness)),
      integral_dirac,integral_dirac]
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;>
      simp [ha,hb,Measure.real_def,w,hab,c,div_eq_mul_inv]
  refine ⟨hi,(boundedTests hD).1,⟨D,hD,he⟩,?_⟩
  rintro ⟨_,g,hg⟩
  have hz : D {b} = 0 := by
    rw [(variationIdentity hD hg).1,withDensityᵥ_apply hg.1 (measurableSet_singleton _)]
    exact setIntegral_measure_zero _ (measure_singleton _)
  rw [he _ (measurableSet_singleton _)] at hz
  have hu := congrArg norm hz
  have hne : normalization 1 (-s) ≠ 0 := hc.ne'
  simp [Measure.real_def,hab,norm_smul,unit,hne] at hu

#print axioms twoAtoms

end Inversion

end NonLocalLib.Application.C10
