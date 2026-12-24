module

public import NonLocalLib.Application.N10Scaling
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite-overlap estimate and the finite-dimensional loss from
the critical Sobolev exponent. These are different mechanisms. -/

@[expose] public section

noncomputable section
open Finset MeasureTheory
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.N10.Scaling

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
  {μ : Measure Ω} {M d s : ℝ}

lemma active (x b : ι → ℝ) (I : Finset ι) (count : (I.card : ℝ) ≤ M)
    (vanish : ∀ i, i ∉ I → b i = 0) :
    (∑ i, x i * b i)^2 ≤ M * ∑ i, (x i)^2 * (b i)^2 := by
  have sub : I ⊆ (univ : Finset ι) := subset_univ _
  have e1 := sum_subset (f := fun i => x i * b i) sub
    (fun i _ hi => by simp only [vanish i hi,mul_zero])
  have e2 := sum_subset (f := fun i => (x i)^2 * (b i)^2) sub
    (fun i _ hi => by simp [vanish i hi])
  rw [← e1,← e2]
  have h := sq_sum_le_card_mul_sum_sq (s := I) (f := fun i => x i * b i)
  simp only [mul_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_right count (Finset.sum_nonneg fun _ _ => by positivity))

lemma overlap (x : ι → ℝ) (b : ι → Ω → ℝ)
    (joint : Integrable (fun z => (∑ i, x i * b i z)^2) μ)
    (single : ∀ i, Integrable (fun z => (b i z)^2) μ)
    (locality : ∀ᵐ z ∂μ, ∃ I : Finset ι, (I.card : ℝ) ≤ M ∧
      ∀ i, i ∉ I → b i z = 0) :
    (∫ z, (∑ i, x i * b i z)^2 ∂μ) ≤ M * ∑ i, (x i)^2 * ∫ z, (b i z)^2 ∂μ := by
  let t := fun i z => (x i)^2 * (b i z)^2
  have it : ∀ i ∈ (univ : Finset ι), Integrable (t i) μ := fun i _ =>
    (single i).const_mul _
  have h : (∫ z, (∑ i, x i * b i z)^2 ∂μ) ≤ ∫ z, M * ∑ i, t i z ∂μ := by
    apply integral_mono_ae joint ((integrable_finsetSum _ it).const_mul _)
    filter_upwards [locality] with z hz
    obtain ⟨I,hI,hb⟩ := hz
    exact active x (fun i => b i z) I hI hb
  rw [integral_const_mul,integral_finsetSum _ it] at h
  simpa only [t,integral_const_mul] using h

lemma loss (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : 0 < s) (hd : 2*s < d) :
    (∑ i, x i) ≤ (Fintype.card ι : ℝ) ^ (2*s/d) *
      (∑ i, (x i) ^ (d / (d-2*s))) ^ ((d-2*s)/d) := by
  have pd : 0 < d := by linarith
  have hg : 0 < d - 2*s := by linarith
  have p : 1 ≤ d / (d-2*s) := (le_div_iff₀ hg).2 (by linarith)
  have n : 0 ≤ ∑ i, x i := sum_nonneg fun i _ => hx i
  have t := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := univ) (f := x)
    p (fun i _ => hx i)
  have u := Real.rpow_le_rpow (Real.rpow_nonneg n _) t
    (show 0 ≤ (d-2*s)/d from by positivity)
  have nn : 0 ≤ ∑ i, (x i) ^ (d / (d-2*s)) := sum_nonneg fun i _ =>
    Real.rpow_nonneg (hx i) _
  rw [← Real.rpow_mul n,show d/(d-2*s)*((d-2*s)/d) = 1 by field_simp,
    Real.rpow_one,Real.mul_rpow (by positivity) nn,
    ← Real.rpow_mul (by positivity : 0 ≤ ((univ : Finset ι).card : ℝ)),
    show (d/(d-2*s)-1)*((d-2*s)/d) = 2*s/d by field_simp; ring,
    card_univ] at u
  exact u

end NonLocalLib.Application.N10.Scaling
