module

public import Applications.N5
public import NonlocalKernel.Quadrature
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N5 · Sharp stability and a conditional three-node bound

This companion analysis uses the disk, affine constraints and optimizer of
`Applications.N5`. It isolates the size of the signed rule and adds explicit
*extra* conditions for a bound. The interpretation of the original paper's
quantifiers is unchanged. No statement for a whole mesh family is assumed.
-/

@[expose] public section

noncomputable section
namespace Applications.N5Weights

open Applications.N5 NonlocalKernel.Quadrature MeasureTheory Real
open scoped ContDiff

/-- Index the previously defined three coordinates without altering their order. -/
def index {A : Type} (p : Triple A) (i : Fin 3) : A :=
  if i = 0 then p.left else if i = 1 then p.mid else p.right

lemma eval_eq_sample (x : Triple ℂ) (w : Triple ℝ) (f : ℂ → ℝ) :
    eval Finset.univ (index w) (f ∘ index x) = sample x w f := by
  norm_num [eval, Fin.sum_univ_three, index, sample]

lemma eval_cost (w : Triple ℝ) :
    ∑ i : Fin 3, index w i ^ 2 = cost w := by
  norm_num [Fin.sum_univ_three, index, cost]

lemma mass_of_exact {x : Triple ℂ} {w : Triple ℝ} (hw : exactOnAffine x w) :
    ∑ i : Fin 3, index w i = mass := by
  have h := hw 1 0 0
  rw [integral_affine] at h
  norm_num [Fin.sum_univ_three, index, sample, affine] at h ⊢
  exact h

/-- A nonnegative feasible comparison rule suffices to control the optimizer
in this three-coordinate setting. Positivity of the optimizer is not needed. -/
theorem stabilityOfComparator {x : Triple ℂ} {w v : Triple ℝ}
    (hw : optimizer x w) (hv : exactOnAffine x v) (hpos : ∀ i, 0 ≤ index v i) :
    variation Finset.univ (index w) ≤ √3 * mass := by
  have hcost : ∑ i : Fin 3, index w i ^ 2 ≤ ∑ i : Fin 3, index v i ^ 2 := by
    rw [eval_cost, eval_cost]
    exact hw.2 v hv
  have h := variation_le_of_cost Finset.univ (index w) (index v) hcost (fun i _ => hpos i)
  rw [mass_of_exact hv] at h
  simpa using h

variable {t η : ℝ}

/-- This extra feasibility assumption fails for every member of the family. -/
theorem noNonnegativeComparator (ht : 1 < t) :
    ¬ ∃ v : Triple ℝ, exactOnAffine (nodes (height t)) v ∧ ∀ i, 0 ≤ index v i := by
  rintro ⟨v, hv, hpos⟩
  rw [unique_weights (height_bounds ht).1 hv (feasible ht)] at hpos
  have hneg : -mass * t < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr mass_pos)
    (zero_lt_one.trans ht)
  exact hneg.not_ge (by simpa [index, weights] using hpos 1)

/-- The rule has signed mass `M` but total absolute weight `M(2t+1)`. -/
theorem absoluteWeights (ht : 1 < t) :
    variation Finset.univ (index (weights t)) = mass * (2 * t + 1) := by
  have hm := mass_pos
  have ht0 := zero_lt_one.trans ht
  have hp : 0 < mass * (t + 1) / 2 := by positivity
  norm_num [variation, Fin.sum_univ_three, index, weights, abs_of_pos hp, abs_of_pos hm,
    abs_of_pos ht0]
  ring

/-- A single smooth real function takes the sign of each weight at its node
for every height in this family. Its global absolute value is at most one. -/
def extremizer (z : ℂ) : ℝ := -cos (4 * π * z.re)

lemma extremizerSmooth : ContDiff ℝ 2 extremizer :=
  (contDiff_const.mul Complex.reCLM.contDiff).cos.neg

lemma extremizerBound (z : ℂ) : |extremizer z| ≤ 1 := by
  rw [extremizer, abs_neg]
  exact Real.abs_cos_le_one _

lemma extremizerValue (t : ℝ) :
    sample (nodes (height t)) (weights t) extremizer = mass * (2 * t + 1) := by
  simp only [sample, nodes, weights, extremizer, mul_zero, cos_zero,
    show 4 * π * (-1 / 4) = -π by ring, show 4 * π * (1 / 4) = π by ring,
    cos_neg, cos_pi]
  ring

/-- The exact stability constant is already attained by a globally bounded
smooth function. This also checks that independent signs at the three
indices are realizable by a single function of the spatial variable. -/
theorem sharpStability (ht : 1 < t) (C : ℝ) :
    mass * (2 * t + 1) ≤ C ↔
      ∀ f : ℂ → ℝ, ContDiff ℝ 2 f → (∀ z, |f z| ≤ 1) →
        |sample (nodes (height t)) (weights t) f| ≤ C := by
  constructor
  · intro h f _ hf
    rw [← eval_eq_sample]
    rw [← absoluteWeights ht] at h
    exact (variation_le_iff _ _ _).mp h _ (fun _ _ => hf _)
  · intro h
    have hf := h extremizer extremizerSmooth extremizerBound
    rw [extremizerValue] at hf
    exact (le_abs_self _).trans hf

/-- Total variation is controlled if the middle node stays a prescribed
positive distance above the line of the other two. -/
theorem stabilityOfGap (ht : 1 < t) (hη : 0 < η) (hgap : η ≤ height t - 1/4) :
    variation Finset.univ (index (weights t)) ≤ mass * (1 + 1 / (2 * η)) := by
  have ht0 := zero_lt_one.trans ht
  have h : height t - 1/4 = 1 / (4 * t) := by
    rw [height]
    field_simp
    ring
  rw [h, le_div_iff₀ (by positivity)] at hgap
  rw [absoluteWeights ht]
  apply mul_le_mul_of_nonneg_left _ mass_pos.le
  rw [add_comm (2 * t)]
  exact add_le_add (le_refl _) ((le_div_iff₀ (by positivity)).mpr (by linarith))

/-- An affine approximation with uniform error ε on the disk gives an actual
integral error estimate under the additional geometric gap η. This bound
applies only to the stated one-parameter family and deteriorates as η → 0. -/
theorem errorOfGap (ht : 1 < t) (hη : 0 < η) (hgap : η ≤ height t - 1/4)
    {f : ℂ → ℝ} (hf : IntegrableOn f disk volume) {a b c ε : ℝ} (hε : 0 ≤ ε)
    (happrox : ∀ z ∈ disk, |f z - affine a b c z| ≤ ε) :
    |(∫ z in disk, f z) - sample (nodes (height t)) (weights t) f| ≤
      (2 + 1 / (2 * η)) * mass * ε := by
  let x := nodes (height t)
  let w := weights t
  have hi : |(∫ z in disk, f z) - (∫ z in disk, affine a b c z)| ≤ ε * mass := by
    rw [← integral_sub hf (affine_integrable a b c), ← Real.norm_eq_abs]
    apply norm_setIntegral_le_of_norm_le_const (show volume disk < ⊤ from measure_ball_lt_top)
    intro z hz
    rw [Real.norm_eq_abs]
    exact happrox z hz
  have hx : ∀ i ∈ (Finset.univ : Finset (Fin 3)), index x i ∈ disk := by
    have hh := height_bounds ht
    obtain ⟨hl, hm, hr⟩ := (valid_nodes hh.1 hh.2).1
    intro i _
    fin_cases i <;> norm_num [index, x] <;> assumption
  have he : eval Finset.univ (index w) (affine a b c ∘ index x) =
      ∫ z in disk, affine a b c z := by
    rw [eval_eq_sample]
    exact feasible ht a b c
  rw [← eval_eq_sample]
  have hq := error_of_reproduction Finset.univ (index w) (f ∘ index x)
    (affine a b c ∘ index x) he hi (ε := ε) (fun i hi => happrox _ (hx i hi))
  refine hq.trans ((add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_right (stabilityOfGap ht hη hgap) hε)).trans_eq ?_)
  ring

#print axioms stabilityOfComparator
#print axioms noNonnegativeComparator
#print axioms sharpStability
#print axioms errorOfGap

end Applications.N5Weights
