module

public import NonLocalLib.Kernel.CubicSpline
public import NonLocalLib.Kernel.Consistency
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local pieces of the consistency estimates of Leng–Tian–Trask–Foster,
arXiv:2001.00649v2, manuscript pp. 16–20 and 25–28. -/

public section
namespace NonLocalLib.Application.S12
open NonLocalLib.Kernel CubicSpline MeasureTheory

-- claim: S12-L4.6@1
/-- One coordinate cell for (24)–(25). We differentiate the four cubic
weights and prove synchronized orders for the value and two derivatives.
Bounds for the sampled Taylor remainders are hypotheses. Tensor products,
mixed derivatives and assembly across cells remain to be checked. -/
theorem synchronizedCell {t h : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hh : 0 < h)
    (f : ℝ → ℝ) (a b c d : ℝ) {A B C : ℝ}
    (h0 : Bound (fun j => f j - jet h t a b 0 0 j) (A * h ^ 2))
    (h1 : Bound (fun j => f j - jet h t a b c 0 j) (B * h ^ 3))
    (h2 : Bound (fun j => f j - jet h t a b c d j) (C * h ^ 4)) :
    HasDerivAt (fun s => value s f) (slope t f) t ∧
    HasDerivAt (fun s => slope s f) (curvature t f) t ∧
    |value t f - a| ≤ A * h ^ 2 ∧
    |slope t f / h - b| ≤ 2 * B * h ^ 2 ∧
    |curvature t f / h ^ 2 - c| ≤ 4 * C * h ^ 2 :=
  ⟨(derivatives t f).1, (derivatives t f).2, synchronized ht ht' hh f a b c d h0 h1 h2⟩
#print axioms synchronizedCell

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

-- claim: S12-L4.7@2
/-- The singular bond estimate (42)–(44). Here e is one component of the
interpolation error and a is a bounded directional projection. The estimate
uses only the second moment and an input centered-difference bound. The
composite dilatation and restriction to the grid are separate. -/
theorem bondConsistency {w r a : X → ℝ} (plus minus : X → X) (x : X) (e : X → ℝ)
    {h C M : ℝ} (hC : 0 ≤ C) (hi : Integrable (fun s => w s * r s ^ 2) μ)
    (hm : (∫ s, w s * r s ^ 2 ∂μ) ≤ M) (hw : ∀ᵐ s ∂μ, 0 ≤ w s)
    (ha : ∀ᵐ s ∂μ, |a s| ≤ 1)
    (hd : ∀ᵐ s ∂μ, |e (plus s) + e (minus s) - 2 * e x| ≤ C * h ^ 2 * r s ^ 2)
    (hf : AEStronglyMeasurable
      (fun s => w s * a s * (e (plus s) + e (minus s) - 2 * e x)) μ) :
    |∫ s, w s * a s * (e (plus s) + e (minus s) - 2 * e x) ∂μ| ≤ C * M * h ^ 2 :=
  (Consistency.projected (B := C * h ^ 2) (by positivity) hi hm hf hw ha hd).2.trans_eq
    (by ring)
#print axioms bondConsistency

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Keep physical coefficients explicit when combining the bond and
gradient-divergence parts of the Navier operator. -/
theorem combine (α β : ℝ) (p q r s : V) {A B : ℝ}
    (ha : ‖p - q‖ ≤ A) (hb : ‖r - s‖ ≤ B) :
    ‖(α • p + β • r) - (α • q + β • s)‖ ≤ |α| * A + |β| * B := by
  rw [add_sub_add_comm, ← smul_sub, ← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hb (abs_nonneg _))

-- claim: S12-L4.9@2
/-- Assemble consistency I from the two component discretization estimates
and continuum localization. Coefficients include the normalization in (8).
The separate analytic bounds must be uniform in the horizon and mesh. -/
theorem exactConsistency (α β : ℝ) (p q r s localLoad : V) {A B C h δ : ℝ}
    (bond : ‖p - q‖ ≤ A * h ^ 2) (dilatation : ‖r - s‖ ≤ B * h ^ 2)
    (model : ‖α • q + β • s - localLoad‖ ≤ C * δ ^ 2) :
    ‖α • p + β • r - localLoad‖ ≤ (|α| * A + |β| * B) * h ^ 2 + C * δ ^ 2 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (α • q + β • s) _).trans ?_
  exact (add_le_add (combine α β p q r s bond dilatation) model).trans_eq (by ring)
#print axioms exactConsistency

-- claim: S12-L5.4@2
/-- A paired quadrature component, after odd terms cancel. Exactness on
the quadratic part and a fourth-order Taylor bound imply an O(δ²) error.
The moment tensor identities and the separate composed term are inputs
or outstanding work, not replaced by scalar mass normalization. -/
theorem componentQuadrature {ι : Type*} (s : Finset ι) (ω : ι → ℝ) (z : ι → X)
    {w r f p : X → ℝ} {M Q C δ : ℝ} (hC : 0 ≤ C)
    (hi : Integrable (fun x => w x * r x ^ 2) μ)
    (hf : Integrable (fun x => w x * f x) μ) (hp : Integrable (fun x => w x * p x) μ)
    (hm : (∫ x, w x * r x ^ 2 ∂μ) ≤ M) (hq : (∑ i ∈ s, |ω i| * r (z i) ^ 2) ≤ Q)
    (reproduce : (∑ i ∈ s, ω i * p (z i)) = ∫ x, w x * p x ∂μ)
    (cont : ∀ᵐ x ∂μ, 0 ≤ w x ∧ |r x| ≤ δ ∧ |f x - p x| ≤ C * r x ^ 4)
    (disc : ∀ i ∈ s, |r (z i)| ≤ δ ∧ |f (z i) - p (z i)| ≤ C * r (z i) ^ 4) :
    |(∑ i ∈ s, ω i * f (z i)) - ∫ x, w x * f x ∂μ| ≤ C * (M + Q) * δ ^ 2 := by
  have aux (x : X) (hx : |r x| ≤ δ) (hy : |f x - p x| ≤ C * r x ^ 4) :
      |f x - p x| ≤ C * δ ^ 2 * r x ^ 2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hsq
    exact hy.trans (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq hC) (sq_nonneg (r x))))
  refine (Consistency.compare s ω z (B := C * δ ^ 2) (by positivity) hi hf hp hm hq
    reproduce ?_ (fun i hi => aux _ (disc i hi).1 (disc i hi).2)).trans_eq (by ring)
  filter_upwards [cont] with x hx
  rw [abs_mul, abs_of_nonneg hx.1]
  exact (mul_le_mul_of_nonneg_left (aux _ hx.2.1 hx.2.2) hx.1).trans_eq (by ring)
#print axioms componentQuadrature

-- claim: S12-L5.5@2
/-- Consistency II with three distinct errors from (74), Lemma 5.4 and
continuum localization. The local target is shared. We assume component
estimates and do not infer an admissible quadrature family from this sum. -/
theorem quasiConsistency (α β : ℝ) (p q r s exactLoad localLoad : V)
    {A B C D h δ : ℝ} (bond : ‖p - q‖ ≤ A * h ^ 2)
    (dilatation : ‖r - s‖ ≤ B * h ^ 2)
    (quad : ‖α • q + β • s - exactLoad‖ ≤ C * δ ^ 2)
    (model : ‖exactLoad - localLoad‖ ≤ D * δ ^ 2) :
    ‖α • p + β • r - localLoad‖ ≤
      (|α| * A + |β| * B) * h ^ 2 + (C + D) * δ ^ 2 := by
  apply exactConsistency α β p q r s localLoad bond dilatation
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ exactLoad _).trans (add_le_add quad model)
#print axioms quasiConsistency

end NonLocalLib.Application.S12
