module

public import NonLocalLib.Application.G1Pixels
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# G1 · Noise along a deterministic image tangent

Buades, Coll and Morel (2005), pp. 496–497. Parameterize the line
by arc length, assigning shared edges to just one of the square pixels.
A finite window may truncate the line. The omitted tail can only
decrease the variance bound.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G1Directional
open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal ProbabilityTheory

def density (h t : ℝ) := (1 / (√(2*π)*h)) * exp (-(1/(2*h^2))*t^2)

theorem density_sq {h : ℝ} (hh : 0 < h) :
    (fun t : ℝ => (density h t)^2) =
      fun t => (1 / (2*π*h^2)) * exp (-(1/h^2)*t^2) := by
  funext t
  rw [density, mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity),
    sq (Real.exp _), ← Real.exp_add]
  congr 2
  field_simp
  ring

theorem density_L2 {h : ℝ} (hh : 0 < h) :
    Integrable (fun t => (density h t)^2) ∧ (∫ t, (density h t)^2) = 1/(2*√π*h) := by
  rw [density_sq hh]
  refine ⟨(integrable_exp_neg_mul_sq (by positivity : 0 < 1/h^2)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_gaussian, div_div_eq_mul_div, div_one, Real.sqrt_mul pi_pos.le,
    Real.sqrt_sq hh.le]
  have hp : 0 < √π := by positivity
  field_simp
  nlinarith [Real.sq_sqrt pi_pos.le]

theorem line_pixel {ε x y v w a b : ℝ} {s : Set ℝ} (he : 0 < ε)
    (unit : v^2 + w^2 = 1)
    (inside : ∀ t ∈ s, x + v*t ∈ Set.Icc a (a+ε) ∧ y + w*t ∈ Set.Icc b (b+ε)) :
    volume s ≤ ENNReal.ofReal (√2*ε) := by
  apply (Real.volume_le_diam s).trans
  apply Metric.ediam_le_of_forall_dist_le
  intro t ht r hr
  obtain ⟨⟨t₁,t₂⟩,⟨t₃,t₄⟩⟩ := inside t ht
  obtain ⟨⟨r₁,r₂⟩,⟨r₃,r₄⟩⟩ := inside r hr
  have xbd : |v*(t-r)| ≤ ε := by
    rw [abs_le, mul_sub]
    constructor <;> linarith
  have ybd : |w*(t-r)| ≤ ε := by
    rw [abs_le, mul_sub]
    constructor <;> linarith
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [Real.dist_eq, sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]
  calc
    (t-r)^2 = (v*(t-r))^2 + (w*(t-r))^2 := by
      rw [mul_pow, mul_pow, ← add_mul, unit, one_mul]
    _ ≤ ε^2 + ε^2 := add_le_add (sq_le_sq.mpr (xbd.trans (le_abs_self _)))
        (sq_le_sq.mpr (ybd.trans (le_abs_self _)))
    _ = _ := by ring

theorem square_average {s : Set ℝ} {D : ℝ} (hD : 0 < D)
    (hs : volume s ≤ ENNReal.ofReal D) {f : ℝ → ℝ}
    (fi : Integrable f) (fi₂ : Integrable (fun t => (f t)^2)) :
    (∫ t in s, f t)^2 ≤ D * ∫ t in s, (f t)^2 := by
  let z := ∫ t in s, f t
  have finite : volume s ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs
  have m : volume.real s ≤ D := ENNReal.toReal_le_of_le_ofReal hD.le hs
  have const : IntegrableOn (fun _ => z^2 / D) s volume := integrableOn_const finite
  have pt (t : ℝ) : 2*z*f t - z^2 / D ≤ D * (f t)^2 := by
    field_simp
    nlinarith [sq_nonneg (D * f t - z)]
  have est := integral_mono ((fi.integrableOn.const_mul (2*z)).sub const)
    (fi₂.integrableOn.const_mul D) pt
  simp only [Pi.sub_apply] at est
  rw [integral_sub (fi.integrableOn.const_mul (2*z)) const, integral_const_mul,
    setIntegral_const, smul_eq_mul, integral_const_mul] at est
  change 2*z*z - volume.real s * (z^2 / D) ≤ _ at est
  have rem : volume.real s * (z^2 / D) ≤ z^2 := by
    rw [← mul_div_assoc, div_le_iff₀ hD, mul_comm (z^2)]
    exact mul_le_mul_of_nonneg_right m (sq_nonneg _)
  change z^2 ≤ _
  linarith

-- claim: G1-t2-4@1
/-- Theorem 2.4. A fixed unit line crosses square pixels of side ε.
Each cell is the measurable arc-length set on that line assigned to its
pixel. Using the exact Gaussian weights, bound the variance for every
positive spacing and bandwidth. The proof allows an arbitrary finite
grid, disjoint cell boundaries by convention, and pairwise independence. -/
theorem variance_bound {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ι → Ω → ℝ} (S : Finset ι) (cell : ι → Set ℝ) (a b : ι → ℝ)
    (x y v w σ : ℝ) {ε h : ℝ} (he : 0 < ε) (hh : 0 < h) (unit : v^2 + w^2 = 1)
    (meas : ∀ i ∈ S, MeasurableSet (cell i))
    (disj : Set.Pairwise (↑S : Set ι) fun i j => Disjoint (cell i) (cell j))
    (inside : ∀ i ∈ S, ∀ t ∈ cell i,
      x + v*t ∈ Set.Icc (a i) (a i+ε) ∧ y + w*t ∈ Set.Icc (b i) (b i+ε))
    (hi : ∀ i ∈ S, MemLp (N i) 2 P)
    (ind : Set.Pairwise (↑S : Set ι) fun i j => IndepFun (N i) (N j) P)
    (var : ∀ i ∈ S, Var[N i;P] = σ^2) :
    Var[∑ i ∈ S, fun ω => (∫ t in cell i, density h t) * N i ω;P] ≤
      ε / (√(2*π) * h) * σ^2 := by
  obtain ⟨L2,mass⟩ := density_L2 hh
  have L1 : Integrable (density h) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 1/(2*h^2))).const_mul _
  refine G1Pixels.line_variance (fun i => ∫ t in cell i, density h t)
    (fun _ => √2 * ε) (fun i => ∫ t in cell i, (density h t)^2)
    he.le hh hi ind var ?_ (fun _ _ => le_rfl) ?_ ?_
  · exact fun i mem => square_average (by positivity) (line_pixel he unit (inside i mem)) L1 L2
  · exact fun _ _ => integral_nonneg (fun _ => sq_nonneg _)
  · rw [← integral_biUnion_finset S meas disj (fun _ _ => L2.integrableOn), ← mass]
    exact setIntegral_le_integral L2 (Filter.Eventually.of_forall fun _ => sq_nonneg _)

#print axioms variance_bound

end NonLocalLib.Application.G1Directional
