module

public import NonLocalLib.Kernel.SectorIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# H9: the corrected BDF error powers

Jin, Li and Zhou (2017), Theorems 2.4 and 3.4, Appendices C and E.
https://discovery.ucl.ac.uk/id/eprint/10023361/7/Jin_17m1118816.pdf
SHA-256 db75937dbe741c110b8b4f714585b368c1f7d94b31219a7558b927dfefb09a8d.

The contribution of each initial datum combines its truncated ray, arc,
and omitted tail. The final Taylor coefficient is grouped with the
initial data, as for I₄¹ on PDF p. 20. The compatible remainder is a
separate convolution. No pointwise complex symbol estimate is inferred
from the algebraic order conditions here.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9
open NonLocalLib.Kernel.SectorIntegral Real MeasureTheory Set

/-- One constant for all initial terms, independent of time and step. -/
def budget (c θ α C : ℝ) (k : ℕ) : ℝ :=
  C + ∑ j ∈ Finset.range (k+1), C * factor c θ ((k:ℝ) - j - α)

variable {c θ α C t τ R β : ℝ} {k j m : ℕ}

theorem base_le (g : Geometry c θ t τ R) (hC : 0 ≤ C) (α : ℝ) (k : ℕ) :
    C ≤ budget c θ α C k :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    mul_nonneg hC (factor_nonneg g.damping g.angle _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem term {a : E} {z : SectorPart E} (g : Geometry c θ t τ R) (hC : 0 ≤ C)
    (hj : j ≤ k)
    (hz : Controlled z c θ t τ R ((k:ℝ) - j - α) (C * ‖a‖) k) :
    ‖z.value θ‖ ≤ τ^k * budget c θ α C k * (t ^ (α + (j:ℝ) - k) * ‖a‖) := by
  have hf : C * factor c θ ((k:ℝ) - j - α) ≤ budget c θ α C k := by
    apply le_add_of_nonneg_of_le hC
    exact Finset.single_le_sum (f := fun i : ℕ => C * factor c θ ((k:ℝ) - i - α))
      (fun i _ => mul_nonneg hC (factor_nonneg g.damping g.angle _))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  refine (hz.bound g).trans ?_
  rw [show -((k:ℝ) - j - α) = α + j - k by ring]
  calc
    _ = τ^k * (C * factor c θ ((k:ℝ) - j - α)) * (t ^ (α + (j:ℝ) - k) * ‖a‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf
      (pow_nonneg g.step.le _)) (mul_nonneg (rpow_nonneg g.time.le _) (norm_nonneg _))

/-- An explicit sufficient condition for the compatibility term. We
require a pointwise bound on its time-parametrized integrand, stronger
than a bound only on the integrated error. -/
structure Compatible (e D : ℝ → E) (t τ C β : ℝ) (k : ℕ) : Prop where
  measurable : AEStronglyMeasurable e (volume.restrict (Ioo 0 t))
  weighted : IntegrableOn (fun s => (t-s)^β * ‖D s‖) (Ioo 0 t)
  pointwise : ∀ s ∈ Ioo 0 t, ‖e s‖ ≤ τ^k * C * ((t-s)^β * ‖D s‖)

theorem remainder {e D : ℝ → E} (g : Geometry c θ t τ R) (hC : 0 ≤ C)
    (hr : Compatible e D t τ C β k) (α : ℝ) :
    IntegrableOn e (Ioo 0 t) ∧
    ‖∫ s in Ioo 0 t, e s‖ ≤ τ^k * budget c θ α C k *
      ∫ s in Ioo 0 t, (t-s)^β * ‖D s‖ := by
  have hdom : ∀ᵐ s ∂volume.restrict (Ioo 0 t),
      ‖e s‖ ≤ τ^k * budget c θ α C k * ((t-s)^β * ‖D s‖) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (hr.pointwise s hs).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (base_le g hC α k) (pow_nonneg g.step.le _))
      (mul_nonneg (rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (norm_nonneg _)))
  have hi := Integrable.const_mul (μ := volume.restrict (Ioo 0 t))
    hr.weighted (τ^k * budget c θ α C k)
  refine ⟨hi.mono' hr.measurable hdom, ?_⟩
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le hi hdom

/-- A common assembly for the two evolution problems. -/
theorem assemble {e D : ℝ → E} {z : ℕ → SectorPart E} {a : ℕ → E} {u b : E} {B : ℝ}
    (g : Geometry c θ t τ R) (hC : 0 ≤ C) (hm : m ≤ k)
    (hb : ‖b‖ ≤ τ^k * budget c θ α C k * B)
    (hz : ∀ j ∈ Finset.Icc 1 m, Controlled (z j) c θ t τ R ((k:ℝ)-j-α) (C * ‖a j‖) k)
    (hr : Compatible e D t τ C β k)
    (hu : u = b + (∑ j ∈ Finset.Icc 1 m, (z j).value θ) + ∫ s in Ioo 0 t, e s) :
    ‖u‖ ≤ τ^k * budget c θ α C k * (B +
      (∑ j ∈ Finset.Icc 1 m, t ^ (α+(j:ℝ)-k) * ‖a j‖) +
      ∫ s in Ioo 0 t, (t-s)^β * ‖D s‖) := by
  have hsum : ‖∑ j ∈ Finset.Icc 1 m, (z j).value θ‖ ≤
      τ^k * budget c θ α C k * ∑ j ∈ Finset.Icc 1 m, t ^ (α+(j:ℝ)-k) * ‖a j‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    exact term g hC ((Finset.mem_Icc.mp hj).2.trans hm) (hz j hj)
  rw [hu, mul_add, mul_add]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hb hsum))
    (remainder g hC hr α).2)

-- claim: H9-t2-4@1
/-- Subdiffusion transfer for 0 < α < 1, with a j denoting the j-th
initial derivative of the forcing and D its k-th derivative. Assuming
the split error identity, measurable ray and arc bounds of the orders
in Appendix C, and the additional pointwise compatible remainder bound,
this proves the k-th order estimate with every time exponent. The BDF
symbol bounds, derivation of the splitting, correction coefficients and
regularity of the forcing are not proved here. -/
theorem subdiffusion {U u Av f0 : E} {e D : ℝ → E} {a : ℕ → E}
    {z₀ : SectorPart E} {z : ℕ → SectorPart E}
    (g : Geometry c θ t τ R) (hC : 0 ≤ C)
    (h₀ : Controlled z₀ c θ t τ R ((k:ℝ)-α) (C * ‖Av + f0‖) k)
    (hz : ∀ j ∈ Finset.Icc 1 (k-1),
      Controlled (z j) c θ t τ R ((k:ℝ)-j-α) (C * ‖a j‖) k)
    (hr : Compatible e D t τ C (α-1) k)
    (hu : U - u = z₀.value θ + (∑ j ∈ Finset.Icc 1 (k-1), (z j).value θ) +
      ∫ s in Ioo 0 t, e s) :
    ‖U - u‖ ≤ τ^k * budget c θ α C k * (t ^ (α-(k:ℝ)) * ‖Av + f0‖ +
      (∑ j ∈ Finset.Icc 1 (k-1), t ^ (α+(j:ℝ)-k) * ‖a j‖) +
      ∫ s in Ioo 0 t, (t-s)^(α-1) * ‖D s‖) := by
  apply assemble g hC (Nat.sub_le _ _) _ hz hr hu
  simpa only [Nat.cast_zero, add_zero] using
    term (a := Av + f0) (z := z₀) (α := α) g hC (Nat.zero_le k) (by simpa using h₀)

#print axioms subdiffusion

-- claim: H9-t3-4@1
/-- Diffusion-wave transfer for 1 < α < 2, keeping the initial
velocity Ab distinct, the k−2 derivative sum and the kernel of power
α−2 against the (k−1)-st derivative D. Assumes the corresponding
integrand estimates, split error identity and a pointwise bound on the
compatible remainder. The stability alternative in Condition 3.1,
resolvent estimate (42), starting corrections and identification of the
forcing derivatives remain analytic inputs. -/
theorem diffusion_wave {U u Av f0 Ab : E} {e D : ℝ → E} {a : ℕ → E}
    {z₀ z₁ : SectorPart E} {z : ℕ → SectorPart E}
    (g : Geometry c θ t τ R) (hC : 0 ≤ C) (hk : 2 ≤ k)
    (h₀ : Controlled z₀ c θ t τ R ((k:ℝ)-α) (C * ‖f0 + Av‖) k)
    (h₁ : Controlled z₁ c θ t τ R ((k:ℝ)-1-α) (C * ‖Ab‖) k)
    (hz : ∀ j ∈ Finset.Icc 1 (k-2),
      Controlled (z j) c θ t τ R ((k:ℝ)-j-α) (C * ‖a j‖) k)
    (hr : Compatible e D t τ C (α-2) k)
    (hu : U - u = (z₀.value θ + z₁.value θ) +
      (∑ j ∈ Finset.Icc 1 (k-2), (z j).value θ) + ∫ s in Ioo 0 t, e s) :
    ‖U - u‖ ≤ τ^k * budget c θ α C k * (t ^ (α-(k:ℝ)) * ‖f0 + Av‖ +
      t ^ (α+1-(k:ℝ)) * ‖Ab‖ + (∑ j ∈ Finset.Icc 1 (k-2), t ^ (α+(j:ℝ)-k) * ‖a j‖) +
      ∫ s in Ioo 0 t, (t-s)^(α-2) * ‖D s‖) := by
  apply assemble g hC (Nat.sub_le _ _) _ hz hr hu
  rw [mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [Nat.cast_zero, add_zero] using
      term (a := f0 + Av) (z := z₀) (α := α) g hC (Nat.zero_le k) (by simpa using h₀)
  · simpa only [Nat.cast_one] using
      term (a := Ab) (z := z₁) (α := α) g hC (show 1 ≤ k by omega) (by simpa using h₁)

#print axioms diffusion_wave

end NonLocalLib.Application.H9
