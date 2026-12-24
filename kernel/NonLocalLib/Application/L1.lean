module

public import NonLocalLib.Kernel.KernelPerturbation
public import NonLocalLib.Kernel.Quadrature
public import NonLocalLib.Kernel.Variational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# L1 · A strict sufficient test for a signed kernel perturbation

You et al., arXiv:2005.10076v1, pp. 7–10, (3.4), (3.10) and (3.11)–(3.14).
https://arxiv.org/pdf/2005.10076v1

The energy space and the representation of each admissible state have to
be supplied. We prove a forward solvability theorem under a strict row
budget and derive a conservative certificate for finite-measure Bernstein
models. The regression problem itself is not solved here.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.L1

open MeasureTheory NonLocalLib.Kernel NonLocalLib.Kernel.KernelPerturbation

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A model on an already constrained real Hilbert space. The inequality
with κ has the direction of (3.4). The perturbation uses the full ordered
pair integral, equivalently the factor-two symmetric operator convention. -/
structure Model (μ : Measure X) (k : X → X → ℝ) (J : E → X → ℝ)
    (B P : E →L[ℝ] E →L[ℝ] ℝ) (c κ : ℝ) : Prop where
  measurable : ∀ u, Measurable (J u)
  square : ∀ u, Integrable (fun x => J u x ^ 2) μ
  lower : ∀ u, c * ‖u‖ ^ 2 ≤ B u u
  poincare : ∀ u, (∫ x, J u x ^ 2 ∂μ) ≤ κ * B u u
  perturbation : ∀ u, P u u = energy μ k (J u)

variable {μ : Measure X} {k : X → X → ℝ} {J : E → X → ℝ}
    {B P : E →L[ℝ] E →L[ℝ] ℝ} {c κ A G : ℝ}

/-- The loss in the coercivity constant is controlled by the two row bounds.
This remains a non-strict energy estimate at the budget endpoint. -/
theorem coerciveEstimate [SFinite μ] (h : Model μ k J B P c κ)
    (hr : Rows μ k A G) (hκ : 0 < κ) (hN : 0 ≤ A + G)
    (hbudget : A + G ≤ 1 / (2 * κ)) (u : E) :
    (1 - 2 * (A + G) * κ) * c * ‖u‖ ^ 2 ≤ (B + P) u u := by
  have hmargin : 0 ≤ 1 - 2 * (A + G) * κ := by
    rw [le_div_iff₀ (by positivity)] at hbudget
    linarith only [hbudget]
  have hp := (hr.energy_estimate (h.measurable u) (h.square u)).2
  rw [← h.perturbation] at hp
  have he := (abs_le.mp hp).1
  have hL := mul_le_mul_of_nonneg_left (h.poincare u) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hN)
  have hb := mul_le_mul_of_nonneg_left (h.lower u) hmargin
  change _ ≤ B u u + P u u
  linarith only [he, hL, hb]

variable [CompleteSpace E]

-- claim: L1-result-1@2
/-- A sufficient strict-budget version of the forward solvability assertion.
Assume a continuous base form on a complete constrained real Hilbert space,
coercivity with c > 0, the L² bound (3.4), and a continuous correction form
represented by the symmetric jump energy. If the unsigned and signed row
bounds satisfy A + G < 1/(2κ), every continuous load has a unique solution
with an explicit norm bound. The endpoint in (3.10), construction of the
energy space and uniqueness of learned coefficients remain outside this result. -/
theorem strictSolvability [SFinite μ] (h : Model μ k J B P c κ)
    (hr : Rows μ k A G) (hc : 0 < c) (hκ : 0 < κ) (hN : 0 ≤ A + G)
    (hbudget : A + G < 1 / (2 * κ)) (ℓ : StrongDual ℝ E) :
    (∃! u, ∀ v, (B + P) u v = ℓ v) ∧
    ∀ u, (∀ v, (B + P) u v = ℓ v) →
      ‖u‖ ≤ ‖ℓ‖ / ((1 - 2 * (A + G) * κ) * c) := by
  have hmargin : 0 < 1 - 2 * (A + G) * κ := by
    rw [lt_div_iff₀ (by positivity)] at hbudget
    linarith only [hbudget]
  have hpos := mul_pos hmargin hc
  have hl := coerciveEstimate h hr hκ hN hbudget.le
  have hco : IsCoercive (B + P) :=
    ⟨_, hpos, fun u => by rw [mul_assoc, ← sq]; exact hl u⟩
  refine ⟨Variational.existsUnique _ hco ℓ, ?_⟩
  intro u hu
  rw [Variational.eq_solve _ hco ℓ hu]
  exact Variational.solve_norm_le _ hco ℓ hpos hl

/-- Bernstein basis on the unit interval, with degree n. -/
def basis (n : ℕ) (r : ℝ) (i : ℕ) : ℝ :=
  r ^ i * (1 - r) ^ (n - i) * n.choose i

def profile (n : ℕ) (C : ℕ → ℝ) (r : ℝ) : ℝ :=
  Quadrature.eval (Finset.range (n+1)) (basis n r) C

lemma basis_nonneg {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (n i : ℕ) : 0 ≤ basis n r i :=
  mul_nonneg (mul_nonneg (pow_nonneg hr.1 _) (pow_nonneg (sub_nonneg.mpr hr.2) _))
    (Nat.cast_nonneg _)

theorem profile_nonneg {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) {C : ℕ → ℝ} (hC : ∀ i ≤ n, 0 ≤ C i) : 0 ≤ profile n C r :=
  Finset.sum_nonneg fun i hi =>
    mul_nonneg (basis_nonneg hr _ _) (hC i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

/-- Bounding the absolute signed coefficients gives a uniform profile bound.
The proof uses the exact partition of unity and quadrature variation. -/
theorem profile_bound {r H : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) {D : ℕ → ℝ} (hD : ∀ i ≤ n, |D i| ≤ H) : |profile n D r| ≤ H := by
  have hv : Quadrature.variation (Finset.range (n+1)) (basis n r) = 1 := by
    rw [(Quadrature.variation_eq_mass_iff _ _).mpr (fun i _ => basis_nonneg hr n i)]
    unfold basis
    rw [← add_pow, add_sub_cancel, one_pow]
  refine (Quadrature.abs_eval_le_variation _ _ _ (ε := H)
    (fun i hi => hD i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))).trans_eq ?_
  rw [hv, one_mul]

section Radial

variable [PseudoMetricSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {δ H : ℝ} {n d : ℕ} {D : ℕ → ℝ}

/-- A zero extension outside the interaction radius for the radial correction
in (3.12). The exponent d + 2 is the supplied dimensional scaling. -/
def correction (δ : ℝ) (n d : ℕ) (D : ℕ → ℝ) (x y : X) : ℝ :=
  if dist x y ≤ δ then profile n D (dist x y / δ) / δ ^ (d + 2) else 0

omit [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] in
theorem correction_bound (hδ : 0 < δ) (hD : ∀ i ≤ n, |D i| ≤ H) (d : ℕ) (x y : X) :
    |correction δ n d D x y| ≤ H / δ ^ (d + 2) := by
  have hH := (abs_nonneg _).trans (hD 0 (Nat.zero_le _))
  rw [correction]
  split
  · rename_i hxy
    have hr : dist x y / δ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg dist_nonneg hδ.le, (div_le_one hδ).mpr hxy⟩
    rw [abs_div, abs_of_pos (pow_pos hδ _)]
    exact div_le_div_of_nonneg_right (profile_bound hr n hD) (pow_pos hδ _).le
  · rw [abs_zero]
    positivity

/-- A computable conservative row bound on a finite measure domain. -/
def rowBudget (μ : Measure X) (δ H : ℝ) (d : ℕ) : ℝ :=
  H / δ ^ (d + 2) * μ.real Set.univ

theorem correction_rows [IsFiniteMeasure μ] (hδ : 0 < δ) (hD : ∀ i ≤ n, |D i| ≤ H) (d : ℕ) :
    Rows μ (correction δ n d D) (rowBudget μ δ H d) (rowBudget μ δ H d) := by
  have hm : Measurable (Function.uncurry (correction δ n d D : X → X → ℝ)) := by
    apply Measurable.ite (measurableSet_le measurable_dist measurable_const) _ measurable_const
    apply Measurable.div_const
    refine Finset.measurable_sum (Finset.range (n+1))
      (f := fun i (p : X × X) => basis n (dist p.1 p.2 / δ) i * D i) ?_
    intro i _
    have hr := (measurable_dist (α := X)).div_const δ
    exact (((hr.pow_const i).mul (((measurable_const (a := (1 : ℝ))).sub hr).pow_const (n-i))).mul_const
      (n.choose i : ℝ)).mul_const (D i)
  have hb (x : X) : ∀ᵐ y ∂μ, ‖correction δ n d D x y‖ ≤ H / δ ^ (d+2) :=
    Filter.Eventually.of_forall fun y => correction_bound hδ hD d x y
  refine ⟨hm, ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [correction, correction, dist_comm]
  · exact Filter.Eventually.of_forall fun x => Integrable.of_bound
      (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable _ (hb x)
  · refine Filter.Eventually.of_forall fun x => ?_
    have h := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun y => |correction δ n d D x y|) (C := H / δ ^ (d+2))
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_abs]
        exact correction_bound hδ hD d x y)
    exact (le_abs_self _).trans h
  · exact Filter.Eventually.of_forall fun x => norm_integral_le_of_norm_le_const (hb x)

/-- A concrete coefficient-level certificate. It requires no sign condition
on D and uses the measure of the entire domain in both row bounds. -/
theorem bernsteinSolvability [IsFiniteMeasure μ] (hδ : 0 < δ) (hD : ∀ i ≤ n, |D i| ≤ H)
    (h : Model μ (correction δ n d D) J B P c κ) (hc : 0 < c) (hκ : 0 < κ)
    (hbudget : 2 * rowBudget μ δ H d < 1 / (2 * κ)) (ℓ : StrongDual ℝ E) :
    ∃! u, ∀ v, (B + P) u v = ℓ v := by
  have hH := (abs_nonneg _).trans (hD 0 (Nat.zero_le _))
  have hr : 0 ≤ rowBudget μ δ H d :=
    mul_nonneg (div_nonneg hH (pow_pos hδ _).le) measureReal_nonneg
  rw [two_mul] at hbudget
  exact (strictSolvability h (correction_rows hδ hD d) hc hκ (add_nonneg hr hr) hbudget ℓ).1

end Radial

#print axioms strictSolvability
#print axioms profile_nonneg
#print axioms bernsteinSolvability

end NonLocalLib.Application.L1
