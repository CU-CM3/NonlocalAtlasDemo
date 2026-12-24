module

public import NonLocalLib.Application.C9
public import NonLocalLib.Kernel.WeakMinimum
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Kernel.WeakMinimum
open scoped RealInnerProductSpace NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.C9

variable {n : ℕ}
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

-- claim: C9-t1-17@1
/-- Theorem 1.17, p = 2. Given a closed convex class of admissible
fields, weak lower semicontinuity of the integral, an affine Poincaré
bound and a continuous loading, the pointwise quadratic lower bound
controls the sublevel and yields a minimizer. Verifying these functional
hypotheses on the fractional space and the general p case remain open. -/
theorem energyMinimum {K : Set Z} (hclosed : IsClosed K) (hcv : Convex ℝ K)
    {y : Z} (hy : y ∈ K) (D : Z → Space n → Space n) (f : Space n → Space n → ℝ)
    (g : StrongDual ℝ Z) (γ : Space n → ℝ) (hγ : Integrable γ)
    {c a b : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hD : ∀ u ∈ K, Integrable (fun x => ‖D u x‖ ^ 2))
    (hi : ∀ u ∈ K, Integrable (fun x => f x (D u x)))
    (hp : ∀ u ∈ K, a * ‖u‖ ^ 2 ≤ (∫ x, ‖D u x‖ ^ 2) + b)
    (hg : ∀ᵐ x ∂volume, ∀ z, c * ‖z‖ ^ 2 + γ x ≤ f x z)
    (hl : LowerSemicontinuousOn (fun w : WeakDual ℝ Z => ∫ x, f x (D (point w) x))
      (point ⁻¹' K)) :
    ∃ u ∈ K, IsMinOn (fun v => (∫ x, f x (D v x)) - g v) K u := by
  let J := fun v => (∫ x, f x (D v x)) - g v
  let R := J y + c * b - (∫ x, γ x)
  have hca := mul_pos hc ha
  have bound (u : Z) (hu : u ∈ K) (hj : J u ≤ J y) :
      ‖u‖ ≤ Real.sqrt ((2 * R + ‖g‖ ^ 2 / (c*a)) / (c*a)) := by
    have low : c * (∫ x, ‖D u x‖ ^ 2) + (∫ x, γ x) ≤ ∫ x, f x (D u x) := by
      rw [← integral_const_mul, ← integral_add ((hD u hu).const_mul c) hγ]
      exact integral_mono_ae (((hD u hu).const_mul c).add hγ) (hi u hu)
        (hg.mono fun x h => h (D u x))
    have load : g u ≤ ‖g‖ * ‖u‖ := (le_abs_self _).trans (g.le_opNorm u)
    have main : (c*a) * ‖u‖ ^ 2 ≤ R + ‖g‖ * ‖u‖ := by
      unfold R
      change (∫ x, f x (D u x)) - g u ≤ J y at hj
      linarith only [low, hj, load, mul_le_mul_of_nonneg_left (hp u hu) hc.le]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hca, add_comm (2 * R), ← sub_le_iff_le_add, le_div_iff₀ hca]
    nlinarith only [mul_le_mul_of_nonneg_right main hca.le, sq_nonneg ((c*a)*‖u‖ - ‖g‖)]
  apply minimum hclosed hcv J hy bound
  simp only [J, sub_eq_add_neg]
  exact hl.add ((test g).neg.lowerSemicontinuous.lowerSemicontinuousOn _)
#print axioms energyMinimum

-- claim: C9-t1-18@1
/-- Theorem 1.18, first variation in a fixed admissible direction.
D and V represent the fractional gradients of the minimizer and test.
Differentiate the integral along D + t V and use minimality for both
signs of t. Existence, admissibility and the integrable majorant for
the directional derivative are supplied by the caller. -/
theorem directionalEquation (D V : Space n → Space n) (f : Space n → Space n → ℝ)
    (df : Space n → Space n → Space n) (Ω : Set (Space n)) (g v : Space n → ℝ)
    (F : ℝ → Space n → ℝ)
    (hF : ∀ t x, F t x = f x (D x + t • V x))
    (hmin : ∀ t : ℝ, (∫ x, F 0 x) ≤ (∫ x, F t x) - t * ∫ x in Ω, g x * v x)
    (hm : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) volume)
    (hi : Integrable (F 0)) (hdf : AEStronglyMeasurable (fun x => ⟪df x (D x), V x⟫) volume)
    (hd : ∀ᵐ x ∂volume, ∀ z, HasFDerivAt (f x) (InnerProductSpace.toDual ℝ _ (df x z)) z)
    {m : Space n → ℝ} (him : Integrable m)
    (hb : ∀ᵐ x ∂volume, ∀ t : ℝ, t ∈ Ioo (-1) 1 → ‖⟪df x (D x + t • V x), V x⟫‖ ≤ m x) :
    (∫ x, ⟪df x (D x), V x⟫) = ∫ x in Ω, g x * v x := by
  let F' := fun t : ℝ => fun x => ⟪df x (D x + t • V x), V x⟫
  have hd' : ∀ᵐ x ∂volume, ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (F · x) (F' t x) t := by
    filter_upwards [hd] with x hx
    intro t _
    have ha : HasDerivAt (fun a : ℝ => D x + a • V x) (V x) t := by
      simpa using ((hasDerivAt_id' t).smul_const (V x)).const_add (D x)
    simp_rw [hF]
    exact (hx _).comp_hasDerivAt t ha
  have hfm : AEStronglyMeasurable (F' 0) volume := by simpa [F'] using hdf
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one) hm hi hfm hb him hd').2
  let L := ∫ x in Ω, g x * v x
  have hloc : IsLocalMin (fun t => (∫ x, F t x) - t * L) 0 := by
    exact Eventually.of_forall fun t => by simpa [L] using hmin t
  have hzero := hloc.hasDerivAt_eq_zero (h.sub ((hasDerivAt_id' (0 : ℝ)).mul_const L))
  simpa [F', L] using sub_eq_zero.mp hzero

#print axioms directionalEquation

end NonLocalLib.Application.C9
