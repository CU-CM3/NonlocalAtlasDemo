module

public import NonLocalLib.Application.N9ProjectionField
public import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N9 · Torus, weighted data and Euclidean Fourier truncation

Du and Tian, arXiv:1805.08261v2 (2019), pp. 5 and 16.
https://arxiv.org/pdf/1805.08261v2

Use unit-torus coordinates t = x/(2π) and normalized Haar measure,
so each Fourier coefficient already includes the volume normalization.
The Euclidean mode index remains the integer wavevector. Physical L²
norms differ by the same fixed factor (2π)^(d/2).
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N9.LocalLimit
open MeasureTheory Set Real Filter Topology

variable {d : ℕ} {σ C : ℝ}

open UnitAddTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Torus (d : ℕ) := UnitAddTorus (Fin d)
abbrev Signal (d : ℕ) := Lp ℂ 2 (volume : Measure (Torus d))

/-- The actual integral Fourier coefficient on the torus. -/
def coeff (f : Signal d) (k : Freq d) : ℂ := mFourierCoeff (fun x => f x) k

lemma coeff_repr (f : Signal d) (k : Freq d) : coeff f k = mFourierBasis.repr f k :=
  (mFourierBasis_repr f k).symm

lemma coeff_inner (f : Signal d) (k : Freq d) :
    coeff f k = inner ℂ (mFourierLp 2 k) f := by
  rw [coeff_repr, HilbertBasis.repr_apply_apply, coe_mFourierBasis]

lemma coeff_mean (f : Signal d) : coeff f 0 = ∫ t, f t := by
  simp [coeff, mFourierCoeff, mFourier_zero]

lemma coeff_ext {f g : Signal d} (h : ∀ k, coeff f k = coeff g k) : f = g := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext k
  exact (coeff_repr f k).symm.trans ((h k).trans (coeff_repr g k))

lemma coeff_square (f : Signal d) : Summable fun k => ‖coeff f k‖ ^ 2 :=
  (hasSum_sq_mFourierCoeff f).summable

def cutoff (N : ℕ) : Finset (Freq d) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ))).filter
    (fun k => radius k ≤ (N : ℝ))

lemma cutoff_mem {k : Freq d} {N : ℕ} : k ∈ cutoff N ↔ radius k ≤ N := by
  rw [cutoff, Finset.mem_filter, and_iff_right_iff_imp]
  intro hk
  rw [Fintype.mem_piFinset]
  have hi (i : Fin d) : |k i| ≤ (N : ℤ) := by
    have h := Finset.single_le_sum (f := fun j => (k j : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [← radius_sq] at h
    have hr : 0 ≤ radius k := Real.sqrt_nonneg _
    have ht : |(k i : ℝ)| ≤ N := by nlinarith [sq_abs (k i : ℝ)]
    exact_mod_cast ht
  exact fun i => Finset.mem_Icc.mpr (abs_le.mp (hi i))

lemma signal_exists (a : Freq d → ℂ) (ha : Summable fun k => ‖a k‖ ^ 2) :
    ∃ f : Signal d, ∀ k, coeff f k = a k := by
  have h : Memℓp a 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa using ha
  let b : lp (fun _ : Freq d => ℂ) 2 := ⟨a,h⟩
  refine ⟨mFourierBasis.repr.symm b, fun k => ?_⟩
  rw [coeff_repr, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Concrete trigonometric polynomial with the Euclidean frequency cutoff. -/
def polynomial (N : ℕ) (a : Freq d → ℂ) : Signal d :=
  ∑ k ∈ cutoff N, a k • mFourierLp 2 k

def project (N : ℕ) (f : Signal d) := polynomial N (coeff f)

lemma polynomial_coeff (N : ℕ) (a : Freq d → ℂ) (k : Freq d) :
    coeff (polynomial N a) k = if radius k ≤ N then a k else 0 := by
  rw [coeff_inner, polynomial, inner_sum]
  simp only [inner_smul_right, orthonormal_iff_ite.mp orthonormal_mFourier,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, cutoff_mem]

lemma project_coeff (N : ℕ) (f : Signal d) (k : Freq d) :
    coeff (project N f) k = if radius k ≤ N then coeff f k else 0 :=
  polynomial_coeff N (coeff f) k

abbrev VectorSignal (d : ℕ) := Fin d → Signal d

def vectorCoeff (f : VectorSignal d) (k : Freq d) (j : Fin d) := coeff (f j) k

/-- The L² norm of the vector field. -/
def vectorNorm (u : VectorSignal d) := Real.sqrt (∑ j, ‖u j‖ ^ 2)

abbrev Spectrum (d : ℕ) := Freq d → Vec d

lemma coeff_sub (f g : Signal d) (k : Freq d) :
    coeff (f - g) k = coeff f k - coeff g k := by
  simp only [coeff_inner, inner_sub_right]

lemma vector_sub (u v : VectorSignal d) (k : Freq d) :
    vectorCoeff (u - v) k = vectorCoeff u k - vectorCoeff v k := by
  funext j
  exact coeff_sub _ _ k

lemma vector_ext {u v : VectorSignal d} (h : vectorCoeff u = vectorCoeff v) : u = v := by
  funext j
  exact coeff_ext fun k => congrFun (congrFun h k) j

theorem scalar_parseval (f : Signal d) : HasSum (fun k => ‖coeff f k‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (mFourierBasis.repr f)
  simpa [coeff_repr] using h

theorem vector_parseval (u : VectorSignal d) :
    HasSum (fun k => magnitude (vectorCoeff u k) ^ 2) (vectorNorm u ^ 2) := by
  simp only [vectorNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    magnitude_sq, vectorCoeff]
  exact hasSum_sum fun j _ => scalar_parseval (u j)

lemma vector_exists (F : Spectrum d) (h : Summable fun k => magnitude (F k) ^ 2) :
    ∃ u : VectorSignal d, vectorCoeff u = F := by
  have hx (j : Fin d) : ∃ f : Signal d, ∀ k, coeff f k = F k j :=
    signal_exists _ (h.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun k => pow_le_pow_left₀ (norm_nonneg _) (component_le (F k) j) 2))
  choose u hu using hx
  exact ⟨u,funext fun k => funext fun j => hu j k⟩

def weighted (σ : ℝ) (F : Spectrum d) (k : Freq d) := radius k ^ σ * magnitude (F k)

lemma weighted_nonneg (σ : ℝ) (F : Spectrum d) (k : Freq d) : 0 ≤ weighted σ F k :=
  mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (mag_nonneg _)

/-- Homogeneous periodic Sobolev space in Fourier coordinates.
Negative indices allow distributional data without an extra L² hypothesis. -/
def Hs (σ : ℝ) (F : Spectrum d) : Prop :=
  Summable fun k => weighted σ F k ^ 2

def hsNorm (σ : ℝ) (F : Spectrum d) := Real.sqrt (∑' k, weighted σ F k ^ 2)

lemma hsNorm_sq (σ : ℝ) (F : Spectrum d) :
    hsNorm σ F ^ 2 = ∑' k, weighted σ F k ^ 2 :=
  Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)

lemma weighted_zero (F : Spectrum d) (k : Freq d) :
    weighted 0 F k = magnitude (F k) := by simp [weighted]

lemma vector_load (u : VectorSignal d) : Hs 0 (vectorCoeff u) := by
  simpa only [Hs,weighted_zero] using (vector_parseval u).summable

lemma hsNorm_vector (u : VectorSignal d) : hsNorm 0 (vectorCoeff u) = vectorNorm u := by
  simp only [hsNorm, weighted_zero, (vector_parseval u).tsum_eq,
    Real.sqrt_sq (show 0 ≤ vectorNorm u from Real.sqrt_nonneg _)]

def truncate (N : ℕ) (F : Spectrum d) : Spectrum d :=
  fun k => if radius k ≤ N then F k else 0

def vectorPolynomial (N : ℕ) (F : Spectrum d) : VectorSignal d :=
  fun j => polynomial N (fun k => F k j)

lemma vectorPolynomial_coeff (N : ℕ) (F : Spectrum d) :
    vectorCoeff (vectorPolynomial N F) = truncate N F := by
  funext k j
  simp [vectorCoeff, vectorPolynomial, polynomial_coeff, truncate, ite_apply]

lemma truncation_load (N : ℕ) (F : Spectrum d) (σ : ℝ) : Hs σ (truncate N F) := by
  apply summable_of_ne_finset_zero (s := cutoff (d := d) N)
  intro k hk
  simp [weighted, truncate, ← cutoff_mem, hk, magnitude]

variable {F : Spectrum d} {τ : ℝ}

lemma majorize {a : Freq d → ℝ} (hf : Hs σ F) (ha : ∀ k, 0 ≤ a k)
    (h : ∀ k, a k ≤ C * weighted σ F k) :
    Summable (fun k => a k ^ 2) ∧ (∑' k, a k ^ 2) ≤ (C * hsNorm σ F)^2 := by
  have hs := Summable.mul_left (C^2) hf
  have hb (k) : a k ^ 2 ≤ C ^ 2 * weighted σ F k ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (ha k) (h k) 2
  have hu := hs.of_nonneg_of_le (fun _ => sq_nonneg _) hb
  refine ⟨hu,(hu.tsum_le_tsum hb hs).trans_eq ?_⟩
  rw [tsum_mul_left, mul_pow, hsNorm_sq]

lemma estimate_Hs {U : Spectrum d} (hC : 0 ≤ C) (hf : Hs σ F)
    (h : ∀ k, weighted τ U k ≤ C * weighted σ F k) :
    Hs τ U ∧ hsNorm τ U ≤ C * hsNorm σ F := by
  have ha := majorize hf (weighted_nonneg τ U) h
  exact ⟨ha.1,le_of_sq_le_sq ((hsNorm_sq τ U).le.trans ha.2)
    (mul_nonneg hC (Real.sqrt_nonneg _))⟩

lemma estimate_vector {u : VectorSignal d} (hC : 0 ≤ C) (hf : Hs σ F)
    (h : ∀ k, magnitude (vectorCoeff u k) ≤ C * weighted σ F k) :
    vectorNorm u ≤ C * hsNorm σ F := by
  have ha := majorize hf (fun k => mag_nonneg (vectorCoeff u k)) h
  exact le_of_sq_le_sq ((vector_parseval u).tsum_eq.symm.le.trans ha.2)
    (mul_nonneg hC (Real.sqrt_nonneg _))

lemma estimate_scalar {p : Signal d} (hC : 0 ≤ C) (hf : Hs σ F)
    (h : ∀ k, ‖coeff p k‖ ≤ C * weighted σ F k) :
    ‖p‖ ≤ C * hsNorm σ F := by
  have ha := majorize hf (fun k => norm_nonneg (coeff p k)) h
  exact le_of_sq_le_sq ((scalar_parseval p).tsum_eq.symm.le.trans ha.2)
    (mul_nonneg hC (Real.sqrt_nonneg _))

#print axioms vector_parseval
#print axioms vector_exists
#print axioms hsNorm_vector
#print axioms truncation_load
#print axioms estimate_Hs
#print axioms estimate_vector
#print axioms estimate_scalar

end NonLocalLib.Application.N9.LocalLimit
