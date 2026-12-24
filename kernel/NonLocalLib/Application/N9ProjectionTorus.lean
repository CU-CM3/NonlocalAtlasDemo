module

public import NonLocalLib.Application.N9ProjectionModes
public import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N9 · Three-dimensional torus and Euclidean spectral cutoff

Du and Tian, arXiv:1805.08261v2 (2019), pp. 5 and 16.
https://arxiv.org/pdf/1805.08261v2

Use unit-torus coordinates t = x/(2π) and normalized Haar measure,
so each Fourier coefficient already includes the volume normalization.
The Euclidean mode index remains the integer wavevector. Physical L²
norms differ by the same fixed factor (2π)^(3/2).
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N9.FixedHorizon
open MeasureTheory Set Real Filter Topology

variable {δ β ε c A : ℝ}

open UnitAddTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Torus := UnitAddTorus (Fin 3)
abbrev Signal := Lp ℂ 2 (volume : Measure Torus)

/-- The actual integral Fourier coefficient on the three-torus. -/
def coeff (f : Signal) (k : Freq) : ℂ := mFourierCoeff (fun x => f x) k

lemma coeff_repr (f : Signal) (k : Freq) : coeff f k = mFourierBasis.repr f k :=
  (mFourierBasis_repr f k).symm

lemma coeff_inner (f : Signal) (k : Freq) :
    coeff f k = inner ℂ (mFourierLp 2 k) f := by
  rw [coeff_repr, HilbertBasis.repr_apply_apply, coe_mFourierBasis]

lemma coeff_mean (f : Signal) : coeff f 0 = ∫ t, f t := by
  simp [coeff, mFourierCoeff, mFourier_zero]

lemma coeff_ext {f g : Signal} (h : ∀ k, coeff f k = coeff g k) : f = g := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext k
  exact (coeff_repr f k).symm.trans ((h k).trans (coeff_repr g k))

lemma coeff_square (f : Signal) : Summable fun k => ‖coeff f k‖ ^ 2 :=
  (hasSum_sq_mFourierCoeff f).summable

def cutoff (N : ℕ) : Finset Freq :=
  (Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) (N : ℤ))).filter
    (fun k => radius k ≤ (N : ℝ))

lemma cutoff_mem {k : Freq} {N : ℕ} : k ∈ cutoff N ↔ radius k ≤ N := by
  rw [cutoff, Finset.mem_filter, and_iff_right_iff_imp]
  intro hk
  rw [Fintype.mem_piFinset]
  have hi (i : Fin 3) : |k i| ≤ (N : ℤ) := by
    have h := Finset.single_le_sum (f := fun j => (k j : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [← radius_sq] at h
    have hr : 0 ≤ radius k := Real.sqrt_nonneg _
    have ht : |(k i : ℝ)| ≤ N := by nlinarith [sq_abs (k i : ℝ)]
    exact_mod_cast ht
  exact fun i => Finset.mem_Icc.mpr (abs_le.mp (hi i))

lemma cutoff_exhausts : Tendsto cutoff atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro s
  change ∀ᶠ N : ℕ in atTop, ∀ k ∈ s, k ∈ cutoff N
  rw [eventually_all_finset s]
  intro k _
  obtain ⟨N,hN⟩ := exists_nat_gt (radius k)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact cutoff_mem.mpr (hN.le.trans (by exact_mod_cast hn))

lemma signal_exists (a : Freq → ℂ) (ha : Summable fun k => ‖a k‖ ^ 2) :
    ∃ f : Signal, ∀ k, coeff f k = a k := by
  have h : Memℓp a 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa using ha
  let b : lp (fun _ : Freq => ℂ) 2 := ⟨a,h⟩
  refine ⟨mFourierBasis.repr.symm b, fun k => ?_⟩
  rw [coeff_repr, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Concrete trigonometric polynomial with the Euclidean frequency cutoff. -/
def polynomial (N : ℕ) (a : Freq → ℂ) : Signal :=
  ∑ k ∈ cutoff N, a k • mFourierLp 2 k

def project (N : ℕ) (f : Signal) := polynomial N (coeff f)

lemma polynomial_coeff (N : ℕ) (a : Freq → ℂ) (k : Freq) :
    coeff (polynomial N a) k = if radius k ≤ N then a k else 0 := by
  rw [coeff_inner, polynomial, inner_sum]
  simp only [inner_smul_right, orthonormal_iff_ite.mp orthonormal_mFourier,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, cutoff_mem]

lemma project_coeff (N : ℕ) (f : Signal) (k : Freq) :
    coeff (project N f) k = if radius k ≤ N then coeff f k else 0 :=
  polynomial_coeff N (coeff f) k

theorem project_tendsto (f : Signal) :
    Tendsto (fun N => ‖project N f - f‖) atTop (𝓝 0) := by
  rw [← tendsto_iff_norm_sub_tendsto_zero]
  have hh : Tendsto (fun s : Finset Freq => ∑ k ∈ s, coeff f k • mFourierLp 2 k)
      atTop (𝓝 f) := hasSum_mFourier_series_L2 f
  exact hh.comp cutoff_exhausts

abbrev VectorSignal := Fin 3 → Signal

def vectorCoeff (f : VectorSignal) (k : Freq) (j : Fin 3) := coeff (f j) k

/-- Homogeneous Fourier description of H^{-β} on zero-mean data.
Frequencies other than zero have Euclidean length at least one. -/
def SobolevLoad (β : ℝ) (f : VectorSignal) : Prop :=
  Summable fun k => (radius k ^ (-β) * magnitude (vectorCoeff f k)) ^ 2

lemma vector_square (f : VectorSignal) :
    Summable fun k => magnitude (vectorCoeff f k) ^ 2 := by
  simp only [magnitude_sq, vectorCoeff]
  exact summable_sum (fun j _ => coeff_square (f j))

/-- The L² norm of the three-component field. -/
def vectorNorm (u : VectorSignal) := Real.sqrt (∑ j, ‖u j‖ ^ 2)

theorem vector_project_tendsto (u : VectorSignal) :
    Tendsto (fun N => vectorNorm (fun j => project N (u j) - u j)) atTop (𝓝 0) := by
  have h (j : Fin 3) (_ : j ∈ Finset.univ) := (project_tendsto (u j)).pow 2
  have ht := (tendsto_finsetSum Finset.univ h).sqrt
  simpa only [vectorNorm, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
    Real.sqrt_zero] using ht

#print axioms signal_exists
#print axioms cutoff_exhausts
#print axioms polynomial_coeff
#print axioms project_tendsto
#print axioms vector_project_tendsto

end NonLocalLib.Application.N9.FixedHorizon
