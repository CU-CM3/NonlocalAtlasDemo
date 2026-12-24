module

public import NonLocalLib.Application.T2Entropy
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# T2 · The signed spatial term of the pair-interaction equation

Du, Huang and LeFloch, arXiv:1611.08726v1, (1.3) and Theorem 2.3.
The interaction rate is a measure on displacements (ωδ(h)/h dh).
Only the divergence must be integrable against the product measure.
The two fluxes need not be separately integrable in the jump variable.
This is a direct comparison for strong solutions. There is no change
between the two different shifted mollifiers in the doubled variables.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.T2.Flow
open MeasureTheory Set Filter Topology Function Entropy

structure Flux (g : ℝ → ℝ → ℝ) (L : ℝ) : Prop where
  measurable : Measurable (uncurry g)
  coeff : 0 ≤ L
  lip : ∀ a b c d, |g a b - g c d| ≤ L * (|a - c| + |b - d|)
  up : ∀ b, Monotone fun a => g a b
  down : ∀ a, Antitone (g a)

/-- An L¹ profile plus a constant background. Includes constant barriers. -/
structure Slice (u : ℝ → ℝ) (a : ℝ) : Prop where
  meas : Measurable u
  tail : Integrable fun x => u x - a

def test (u v : ℝ → ℝ) (x : ℝ) : ℝ := if v x < u x then 1 else 0

def bond (g : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (h x : ℝ) := g (u x) (u (x+h))

def jump (g : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (h x : ℝ) := bond g u h x - bond g u h (x-h)

def rate (μ : Measure ℝ) (g : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :=
  ∫ h, jump g u h x ∂μ

variable {g : ℝ → ℝ → ℝ} {L : ℝ} {u v : ℝ → ℝ} {a b : ℝ}

lemma test_meas (p : Slice u a) (q : Slice v b) : Measurable (test u v) :=
  Measurable.ite (measurableSet_lt q.meas p.meas) measurable_const measurable_const

lemma test_bound (u v : ℝ → ℝ) (x : ℝ) : ‖test u v x‖ ≤ 1 := by
  unfold test
  split <;> simp

lemma pair_term (f : Flux g L) (u v : ℝ → ℝ) (h x : ℝ) :
    test u v (x+h) * (bond g u h x - bond g v h x) ≤
      test u v x * (bond g u h x - bond g v h x) := by
  unfold test bond
  by_cases r : v x < u x <;> by_cases s : v (x+h) < u (x+h) <;>
    simp only [r, s, ite_true, ite_false, one_mul, zero_mul, le_refl]
  · exact sub_nonneg.mpr ((f.up _ r.le).trans (f.down _ (le_of_not_gt s)))
  · exact sub_nonpos.mpr ((f.up _ (le_of_not_gt r)).trans (f.down _ s.le))

lemma tested_bond (f : Flux g L) (p : Slice u a) (q : Slice v b)
    (ab : a ≤ b) (h k : ℝ) :
    Integrable fun x => test u v x * (bond g u h (x+k) - bond g v h (x+k)) := by
  let e := fun x => |u x - a| + |v x - b|
  have ell : Integrable e := p.tail.abs.add q.tail.abs
  have major : Integrable (fun x => L * (e (x+k) + e (x+k+h) + 2 * e x)) :=
    (((ell.comp_add_right k).add ((ell.comp_add_right h).comp_add_right k)).add
      (ell.const_mul 2)).const_mul L
  have mh : ∀ w : ℝ → ℝ, Measurable w → Measurable (fun x => bond g w h (x+k)) := by
    intro w hw
    have m : Measurable (fun x : ℝ => x+k) := measurable_id.add measurable_const
    exact f.measurable.comp ((hw.comp m).prodMk (hw.comp (m.add measurable_const)))
  apply major.mono' (((test_meas p q).mul ((mh u p.meas).sub (mh v q.meas))).aestronglyMeasurable)
  filter_upwards with x
  change ‖test u v x * (bond g u h (x+k) - bond g v h (x+k))‖ ≤ _
  rw [Real.norm_eq_abs, test]
  split
  next hv =>
    rw [one_mul]
    refine (f.lip _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ f.coeff)
    have diff : ∀ y, |u y - v y| ≤ e y + (b-a) := by
      intro y
      unfold e
      exact abs_le.mpr ⟨by linarith [le_abs_self (v y - b), neg_le_abs (u y - a)],
        by linarith [neg_le_abs (v y - b), le_abs_self (u y - a)]⟩
    have z : b-a ≤ e x := by
      unfold e
      linarith [le_abs_self (u x - a), neg_le_abs (v x - b)]
    linarith [diff (x+k), diff (x+k+h)]
  next =>
    rw [zero_mul, abs_zero]
    have ne : ∀ y, 0 ≤ e y := fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    exact mul_nonneg f.coeff (add_nonneg (add_nonneg (ne _) (ne _)) (mul_nonneg (by norm_num) (ne _)))

/-- Use the same spatial variable before and after a single translation. -/
lemma single_jump (f : Flux g L) (p : Slice u a) (q : Slice v b)
    (ab : a ≤ b) (h : ℝ) :
    0 ≤ ∫ x, test u v x * (jump g u h x - jump g v h x) := by
  let G := fun x => bond g u h x - bond g v h x
  let A := fun x => test u v x * G x
  let B := fun x => test u v x * G (x-h)
  have hA : Integrable A := by simpa [A, G] using tested_bond f p q ab h 0
  have hB : Integrable B := by simpa [B, G, sub_eq_add_neg] using tested_bond f p q ab h (-h)
  have hg : ∀ x, test u v x * (jump g u h x - jump g v h x) = A x - B x := by
    intro x
    unfold jump A B G
    ring
  simp_rw [hg]
  rw [integral_sub hA hB, ← integral_add_right_eq_self B h]
  apply sub_nonneg.mpr
  apply integral_mono (hB.comp_add_right h) hA
  intro x
  simpa [A, B, G] using pair_term f u v h x

variable {μ : Measure ℝ} [SFinite μ]

def FiniteJump (μ : Measure ℝ) (g : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :=
  Integrable (uncurry (jump g u)) (μ.prod volume)

/-- Integrate the signed divergence without requiring a finite total jump rate. -/
theorem spatial (f : Flux g L) (p : Slice u a) (q : Slice v b)
    (ab : a ≤ b) (hu : FiniteJump μ g u) (hv : FiniteJump μ g v) :
    0 ≤ ∫ x, test u v x * (rate μ g u x - rate μ g v x) := by
  unfold FiniteJump at hu hv
  let D := fun h x => test u v x * (jump g u h x - jump g v h x)
  have hd : Integrable (uncurry D) (μ.prod volume) :=
    (hu.sub hv).bdd_mul (f := fun z : ℝ × ℝ => test u v z.2) (c := 1)
      ((test_meas p q).comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => test_bound _ _ z.2)
  have he : (fun x => test u v x * (rate μ g u x - rate μ g v x)) =ᵐ[volume]
      fun x => ∫ h, D h x ∂μ := by
    filter_upwards [hu.prod_left_ae, hv.prod_left_ae] with x hx hy
    unfold rate D
    rw [integral_const_mul, integral_sub (show Integrable (fun h => jump g u h x) μ from hx)
      (show Integrable (fun h => jump g v h x) μ from hy)]
  rw [integral_congr_ae he, ← integral_integral_swap hd]
  exact integral_nonneg (single_jump f p q ab)

end NonLocalLib.Application.T2.Flow
