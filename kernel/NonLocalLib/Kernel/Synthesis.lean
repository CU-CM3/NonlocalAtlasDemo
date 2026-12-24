module

public import NonLocalLib.Kernel.Wiener
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reconstructing a continuous periodic representative

The reconstructed function has the prescribed coefficients and agrees
almost everywhere with the original L² class. Multiplication is pointwise
and convolution is justified by absolute summability.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.FourierWeight
open MeasureTheory Filter Real

local instance period : Fact (0 < 2*π) := ⟨by positivity⟩
abbrev Circle := AddCircle (2*π)
abbrev Space := Lp ℂ 2 (AddCircle.haarAddCircle (T := 2*π))

def term (a : ℤ → ℂ) (n : ℤ) (x : Circle) : ℂ := AddCircle.fourier n x * a n
def series (a : ℤ → ℂ) (x : Circle) : ℂ := ∑' n, term a n x

theorem term_norm (a : ℤ → ℂ) (n : ℤ) (x : Circle) : ‖term a n x‖ = ‖a n‖ := by
  have h : ‖AddCircle.fourier n x‖ = 1 := _root_.Circle.norm_coe _
  rw [term,norm_mul,h,one_mul]

variable {a b : ℤ → ℂ}

theorem absolute_series (ha : Summable fun n => ‖a n‖) (x : Circle) :
    Summable fun n => ‖term a n x‖ := by simpa only [term_norm] using ha

theorem series_continuous (ha : Summable fun n => ‖a n‖) : Continuous (series a) :=
  continuous_tsum (f := term a) (fun n => (AddCircle.fourier n).continuous.mul continuous_const)
    ha (fun n x => (term_norm a n x).le)

theorem series_coeff (ha : Summable fun n => ‖a n‖) : AddCircle.fourierCoeff (series a) = a :=
  AddCircle.fourierCoeff_tsum_fourier_smul ha

theorem reconstruct (u : Space) (ha : Summable fun n => ‖AddCircle.fourierCoeff u n‖) :
    series (AddCircle.fourierCoeff u) =ᵐ[AddCircle.haarAddCircle] (u : Circle → ℂ) := by
  let f := series (AddCircle.fourierCoeff u)
  have hf : MemLp f 2 AddCircle.haarAddCircle := by
    apply MemLp.of_bound (series_continuous ha).aestronglyMeasurable (∑' n, ‖AddCircle.fourierCoeff u n‖)
    filter_upwards with x
    apply (norm_tsum_le_tsum_norm (absolute_series ha x)).trans_eq
    exact tsum_congr fun n => term_norm _ _ _
  have h := AddCircle.hasSum_fourier_series_L2 (hf.toLp f)
  have coeff : AddCircle.fourierCoeff (hf.toLp f) = AddCircle.fourierCoeff u :=
    (AddCircle.fourierCoeff_congr_ae hf.coeFn_toLp).trans (series_coeff ha)
  rw [coeff] at h
  have eq := h.unique (AddCircle.hasSum_fourier_series_L2 u)
  exact hf.coeFn_toLp.symm.trans (EventuallyEq.of_eq (congrArg
    (fun v : Space => (v : Circle → ℂ)) eq))

theorem product (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖) (x : Circle) :
    series (mix a b) x = series a x * series b x := by
  let F := fun z : ℤ × ℤ => term a z.1 x * term b z.2 x
  have hF : Summable F := ((absolute_series ha x).mul_norm (absolute_series hb x)).of_norm
  have h := hF.comp_injective shear.injective
  unfold series
  rw [tsum_mul_tsum_of_summable_norm (absolute_series ha x) (absolute_series hb x)]
  change _ = ∑' z, F z
  rw [← shear.tsum_eq F]
  refine Eq.trans ?_ h.tsum_prod.symm
  apply tsum_congr
  intro n
  rw [term,mix,← tsum_mul_left]
  apply tsum_congr
  intro i
  change AddCircle.fourier n x * (a i * b (n-i)) = (AddCircle.fourier i x * a i) * (AddCircle.fourier (n-i) x * b (n-i))
  have hfourier : AddCircle.fourier i x * AddCircle.fourier (n-i) x = AddCircle.fourier n x := by
    rw [← AddCircle.fourier_add,add_sub_cancel]
  rw [← hfourier]
  ring

theorem series_sub (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖) (x : Circle) :
    series (fun n => a n - b n) x = series a x - series b x := by
  unfold series
  rw [← ((absolute_series ha x).of_norm).tsum_sub ((absolute_series hb x).of_norm)]
  exact tsum_congr fun _ => mul_sub _ _ _

theorem series_scale (z : ℂ) (a : ℤ → ℂ) (x : Circle) :
    series (fun n => z * a n) x = z * series a x := by
  unfold series
  rw [← tsum_mul_left]
  exact tsum_congr fun _ => mul_left_comm _ _ _

end NonLocalLib.Kernel.FourierWeight
