module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

open MeasureTheory Metric
open scoped ContDiff

/-!
# N5 · Theorem 2.1 of Trask, You, Yu & Parks, CMAME 343 (2019), 154–156

Three-point construction for the unrestricted placement model. Check the paper-to-model assumptions separately.
Specialize (2.2) to x = 0, d = 2, δ = 1, K = 1 on the ball, α = 0,
m = n = 1 and p = 2. Both reproduction families reduce to all affine
functions. The factor δ^(n+1−α+d) is 1. No sign constraint occurs in (2.2).

The unit disk, constant kernel and quadratic test are fixed. Only the locations
of the three points vary. Families with additional stability constraints
are outside the scope of this construction.
-/

noncomputable section
namespace Applications.N5

/-- The complex plane carries its two-dimensional real Lebesgue measure. -/
def disk : Set ℂ := ball 0 1

def mass : ℝ := volume.real disk

def test (z : ℂ) : ℝ := z.re ^ 2

def affine (a b c : ℝ) (z : ℂ) : ℝ := a + (b * z.re + c * z.im)

lemma mass_pos : 0 < mass := by
  unfold mass disk
  rw [measureReal_def]
  exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne

lemma integrable_disk {f : ℂ → ℝ} (hf : Continuous f) :
    IntegrableOn f disk volume := by
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set
    ball_subset_closedBall

/-- Reflection through the origin cancels every odd integrand. -/
lemma odd_integral (f : ℂ → ℝ) (odd : ∀ z, f (-z) = -f z) :
    (∫ z in disk, f z) = 0 := by
  have flip (z : ℂ) : disk.indicator f (-z) = -disk.indicator f z := by
    simp only [Set.indicator, disk, mem_ball, dist_zero_right, norm_neg, odd]
    split <;> simp
  have changeVar := Measure.integral_comp_smul (volume : Measure ℂ) (disk.indicator f) (-1)
  simp only [neg_smul, one_smul, flip, integral_neg, abs_inv, abs_pow, abs_neg, abs_one,
    one_pow, inv_one] at changeVar
  rw [← integral_indicator (show MeasurableSet disk from measurableSet_ball)]
  exact self_eq_neg.mp changeVar.symm

/-- All affine moments are evaluated on the actual disk. Its exact area
    and its quadratic moment are unnecessary for the counterexample. -/
lemma integral_affine (a b c : ℝ) : (∫ z in disk, affine a b c z) = mass * a := by
  let g := fun z : ℂ => b * z.re + c * z.im
  have hg : Continuous g :=
    (continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im)
  have hg0 := odd_integral g (by intro z; simp only [g, Complex.neg_re, Complex.neg_im, mul_neg, neg_add])
  unfold affine
  rw [integral_add (integrable_disk (continuous_const (y := a))) (integrable_disk hg),
    setIntegral_const, hg0, add_zero]
  rfl

lemma affine_integrable (a b c : ℝ) : IntegrableOn (affine a b c) disk volume := by
  apply integrable_disk
  exact continuous_const.add
    ((continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im))

lemma test_smooth : ContDiff ℝ 2 test := by
  exact Complex.reCLM.contDiff.pow 2

/-- A triple of nodes or weights. -/
@[ext]
structure Triple (A : Type) where
  left : A
  mid : A
  right : A

def sample (x : Triple ℂ) (w : Triple ℝ) (f : ℂ → ℝ) : ℝ :=
  w.left * f x.left + w.mid * f x.mid + w.right * f x.right

def cost (w : Triple ℝ) : ℝ := w.left ^ 2 + w.mid ^ 2 + w.right ^ 2

def exactOnAffine (x : Triple ℂ) (w : Triple ℝ) : Prop :=
  ∀ a b c : ℝ, sample x w (affine a b c) = ∫ z in disk, affine a b c z

/-- Equation (2.2) for this instance. Positivity is not imposed. -/
def optimizer (x : Triple ℂ) (w : Triple ℝ) : Prop :=
  exactOnAffine x w ∧ ∀ v, exactOnAffine x v → cost w ≤ cost v

/-- All nodes are distinct, noncentral and strictly inside the disk.
    The affine interpolation problem is unisolvent as well. -/
def admissible (x : Triple ℂ) : Prop :=
  (x.left ∈ disk ∧ x.mid ∈ disk ∧ x.right ∈ disk) ∧
  (x.left ≠ 0 ∧ x.mid ≠ 0 ∧ x.right ≠ 0) ∧
  (x.left ≠ x.mid ∧ x.left ≠ x.right ∧ x.mid ≠ x.right) ∧
  ∀ a b c : ℝ, affine a b c x.left = 0 → affine a b c x.mid = 0 →
    affine a b c x.right = 0 → a = 0 ∧ b = 0 ∧ c = 0

/-- For 1/4 < r < 1/2, the middle node is just above the two others. -/
def nodes (r : ℝ) : Triple ℂ :=
  ⟨⟨-1/4, 1/4⟩, ⟨0, r⟩, ⟨1/4, 1/4⟩⟩

lemma in_disk (z : ℂ) (h : z.re * z.re + z.im * z.im < 1) : z ∈ disk := by
  rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq] at h
  rw [disk, mem_ball, dist_zero_right]
  nlinarith

lemma valid_nodes {r : ℝ} (lo : 1/4 < r) (hi : r < 1/2) :
    admissible (nodes r) := by
  constructor
  · refine ⟨in_disk _ ?_, in_disk _ ?_, in_disk _ ?_⟩
    · norm_num [nodes]
    · simp only [nodes, zero_mul, zero_add]
      nlinarith
    · norm_num [nodes]
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      have d := congrArg Complex.re h
      norm_num [nodes] at d
    · intro h
      have d := congrArg Complex.im h
      simp only [nodes, Complex.zero_im] at d
      linarith
    · intro h
      have d := congrArg Complex.re h
      norm_num [nodes] at d
  constructor
  · norm_num [nodes, Complex.ext_iff]
  intro a b c l m g
  simp only [affine, nodes, mul_zero, zero_add] at l m g
  have hc : c = 0 := by
    have eq : c * (r - 1/4) = 0 := by linarith
    exact (mul_eq_zero.mp eq).resolve_right (sub_pos.mpr lo).ne'
  exact ⟨by linarith, by linarith, hc⟩

/-- Use t = 1/(4ε), so the height is 1/4 + ε. -/
def height (t : ℝ) : ℝ := (t + 1) / (4 * t)

def weights (t : ℝ) : Triple ℝ :=
  ⟨mass * (t + 1) / 2, -mass * t, mass * (t + 1) / 2⟩

lemma height_bounds {t : ℝ} (ht : 1 < t) :
    1/4 < height t ∧ height t < 1/2 := by
  have hp : 0 < 4 * t := by linarith
  unfold height
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith

/-- Exactness for every affine function, hence for both constraint
    families in (2.2) when the kernel equals one on the disk. -/
lemma feasible {t : ℝ} (ht : 1 < t) :
    exactOnAffine (nodes (height t)) (weights t) := by
  intro a b c
  rw [integral_affine]
  have ht0 : t ≠ 0 := by linarith
  have moment : height t * t = (t + 1) / 4 := by
    unfold height
    field_simp
  have tagged := congrArg (fun y => mass * c * y) moment
  simp only [sample, affine, nodes, weights]
  linarith only [tagged]

/-- The three independent moments force uniqueness. -/
lemma unique_weights {r : ℝ} (lo : 1/4 < r) {w v : Triple ℝ}
    (hw : exactOnAffine (nodes r) w) (hv : exactOnAffine (nodes r) v) : w = v := by
  have one := (hw 1 0 0).trans (hv 1 0 0).symm
  have x := (hw 0 1 0).trans (hv 0 1 0).symm
  have y := (hw 0 0 1).trans (hv 0 0 1).symm
  simp only [sample, affine, nodes] at one x y
  have mid : w.mid = v.mid := by
    have eq : (w.mid - v.mid) * (r - 1/4) = 0 := by linarith only [one, y]
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sub_pos.mpr lo).ne')
  exact Triple.ext (by linarith only [one, x, mid]) mid (by linarith only [one, x, mid])

/-- The unique feasible vector minimizes the original sum of squares. -/
lemma optimal {t : ℝ} (ht : 1 < t) :
    optimizer (nodes (height t)) (weights t) := by
  refine ⟨feasible ht, ?_⟩
  intro v hv
  rw [unique_weights (height_bounds ht).1 hv (feasible ht)]

lemma sample_test (t : ℝ) :
    sample (nodes (height t)) (weights t) test = mass * (t + 1) / 16 := by
  simp only [sample, test, nodes, weights]
  ring

-- claim: N5-T2.1@1
/-- For every proposed constant there is an admissible three-node
    arrangement whose unique optimizer exceeds the claimed error bound.
    The kernel and smooth test function stay fixed. The disk integral is
    a fixed real number, so no formula for its value is required.
    The construction uses the unique solution of the constrained optimization problem. -/
theorem noUniformBound :
    ContDiff ℝ 2 test ∧ IntegrableOn test disk volume ∧
    (∀ a b c : ℝ, IntegrableOn (affine a b c) disk volume) ∧
    ∀ C : ℝ, 0 ≤ C → ∃ (x : Triple ℂ) (w : Triple ℝ),
      admissible x ∧ optimizer x w ∧ w.mid < 0 ∧
      (∀ v, exactOnAffine x v → v = w) ∧
      C < |(∫ z in disk, test z) - sample x w test| := by
  refine ⟨test_smooth, integrable_disk test_smooth.continuous, affine_integrable, ?_⟩
  intro C hC
  let I := ∫ z in disk, test z
  let t := 2 + 16 * (|I| + C) / mass
  have hM := mass_pos
  have ht : 1 < t := by
    have pos : 0 ≤ 16 * (|I| + C) / mass := by positivity
    unfold t
    linarith
  obtain ⟨lo, hi⟩ := height_bounds ht
  refine ⟨nodes (height t), weights t, valid_nodes lo hi, optimal ht,
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr hM) (by linarith : 0 < t),
    fun v hv => unique_weights lo hv (feasible ht), ?_⟩
  rw [sample_test]
  have value : mass * (t + 1) / 16 = 3 * mass / 16 + |I| + C := by
    unfold t
    field_simp
    ring
  rw [value, abs_sub_comm]
  apply lt_of_lt_of_le _ (le_abs_self _)
  change C < 3 * mass / 16 + |I| + C - I
  linarith [le_abs_self I]

#print axioms noUniformBound

end Applications.N5
