module

public import NonLocalLib.Application.P19
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Filter Topology Set MeasureTheory NonLocalLib.Kernel
open scoped RealInnerProductSpace ENNReal

namespace NonLocalLib.Application.P19Geometry

variable {S H : Type*} [MeasurableSpace S] [MeasurableSpace H]
    {σ : Measure S} {μ : Measure H}

-- claim: P19-t6-10@1
/-- Theorem 6.10. For a fixed Borel set, take μ to be surface measure
restricted to the part of the jump set in that set. Assume a coarea
representation of the projected counts for almost every direction and
the angular integral of the absolute normal component. Derive the
normalization in (6.129) by Fubini, for finite jump measure. This does
not establish the coarea representation or rectifiability. -/
theorem projectedCount [SFinite σ] [IsFiniteMeasure μ]
    {N : S → ℝ} {p : S → H → ℝ} {ω : ℝ} (hw : 0 < ω)
    (hc : ∀ᵐ e ∂σ, N e = ∫ x, |p e x| ∂μ)
    (hi : Integrable (Function.uncurry (fun e x => |p e x|)) (σ.prod μ))
    (hn : ∀ᵐ x ∂μ, (∫ e, |p e x| ∂σ) = 2*ω) :
    (∫ e, N e ∂σ) / (2*ω) = μ.real univ := by
  rw [integral_congr_ae hc, integral_integral_swap hi, integral_congr_ae hn,
    integral_const, smul_eq_mul, mul_div_cancel_right₀ _ (by positivity)]
#print axioms projectedCount

-- claim: P19-t2-1@2
/-- Theorem 2.1, passage from (6.127) to an upper bound of the form
(6.134). In product coordinates, integrate the per-slice upper bound,
exchange bulk integrations and convert the average number of jumps to
area. Here σ absorbs the angular and radial weights, c is the projected
normal integral against σ, and θ carries transverse slice measure.
Coordinates, the slice comparison, projection formula, integrability
and bulk identification are external. -/
theorem integratedUpper [SFinite σ] [IsFiniteMeasure μ]
    {Z : Type*} [MeasurableSpace Z] {θ : Measure Z} [SFinite θ]
    {E D J : S → Z → ℝ} {p : S → H → ℝ} {B c : ℝ}
    (he : Integrable (Function.uncurry E) (σ.prod θ))
    (hd : Integrable (Function.uncurry D) (σ.prod θ))
    (hj : Integrable (Function.uncurry J) (σ.prod θ))
    (hu : ∀ᵐ e ∂σ, ∀ᵐ z ∂θ, E e z ≤ D e z + B * J e z)
    (hproj : ∀ᵐ e ∂σ, (∫ z, J e z ∂θ) = ∫ x, |p e x| ∂μ)
    (hi : Integrable (Function.uncurry (fun e x => |p e x|)) (σ.prod μ))
    (hn : ∀ᵐ x ∂μ, (∫ e, |p e x| ∂σ) = c) :
    (∫ e, ∫ z, E e z ∂θ ∂σ) ≤
      (∫ z, ∫ e, D e z ∂σ ∂θ) + (B*c) * μ.real univ := by
  have h : (∫ e, ∫ z, E e z ∂θ ∂σ) ≤
      ∫ e, (∫ z, D e z ∂θ) + B * (∫ z, J e z ∂θ) ∂σ := by
    refine integral_mono_ae he.integral_prod_left
      (hd.integral_prod_left.add (hj.integral_prod_left.const_mul B)) ?_
    filter_upwards [hu, he.prod_right_ae, hd.prod_right_ae, hj.prod_right_ae] with e hE a b d
    change Integrable (E e) θ at a
    change Integrable (D e) θ at b
    change Integrable (J e) θ at d
    rw [← integral_const_mul, ← integral_add b (d.const_mul _)]
    exact integral_mono_ae a (b.add (d.const_mul B)) hE
  have hd' : Integrable (fun e => ∫ z, D e z ∂θ) σ := hd.integral_prod_left
  have hj' : Integrable (fun e => ∫ z, J e z ∂θ) σ := hj.integral_prod_left
  rw [integral_add hd' (hj'.const_mul B),
    integral_const_mul, integral_congr_ae hproj, integral_integral_swap hi,
    integral_congr_ae hn, integral_const, smul_eq_mul, integral_integral_swap hd] at h
  exact h.trans_eq (by ring)
#print axioms integratedUpper

-- claim: P19-t6-4@1
/-- Theorem 6.4, energy part. From the simultaneous slice liminf bound
for almost every direction and transverse location, apply Fatou twice
to the nonnegative sliced densities. With the fixed change of variables
and the Griffith identification assumed, no uniform integrability or
finite-energy limit is required. Neither SBD membership nor existence of
a common subsequence with the slice bounds follows from this lemma. -/
theorem slicedLower {E : ℕ → S → H → ℝ≥0∞} {G : S → H → ℝ≥0∞}
    {P : ℕ → ℝ≥0∞} {L : ℝ≥0∞}
    (hE : ∀ n, ∀ᵐ e ∂σ, AEMeasurable (E n e) μ)
    (hI : ∀ n, AEMeasurable (fun e => ∫⁻ x, E n e x ∂μ) σ)
    (hs : ∀ᵐ e ∂σ, ∀ᵐ x ∂μ, G e x ≤ liminf (fun n => E n e x) atTop)
    (hp : ∀ n, P n = ∫⁻ e, ∫⁻ x, E n e x ∂μ ∂σ)
    (hg : L = ∫⁻ e, ∫⁻ x, G e x ∂μ ∂σ) :
    L ≤ liminf P atTop := by
  rw [hg, funext hp]
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le' hI)
  filter_upwards [hs, ae_all_iff.mpr hE] with e he hi
  exact (lintegral_mono_ae he).trans (lintegral_liminf_le' hi)
#print axioms slicedLower

end NonLocalLib.Application.P19Geometry
