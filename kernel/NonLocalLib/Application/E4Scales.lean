module

public import NonLocalLib.Kernel.EGHLevelIteration
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# E4 · Normalization, interpolation and finite gains

Brasco, Lindgren and Schikorra, CVGMT revision 3, PDF pp. 3,
11–12, 16, 28–29, 32–34 and 40. All radii and norms below are real.
-/

public section
namespace NonLocalLib.Application.E4Scales
open Real

-- claim: E4-t1-4@1
/-- The load in the normalization on p. 40 stays below the target
threshold after rescaling to every smaller radius. Here a = sp−N/q,
F is the outer load norm and F' a restricted norm. Assume the change
of variables for the equation. The improvement of oscillation and
the interior Hölder estimate remain to be supplied. -/
theorem small_load {R r a δ p η F F' U T : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hr1 : r ≤ 1)
    (hp : 1 < p) (hδ : δ < a/(p-1)) (hη : 0 < η)
    (hF' : 0 ≤ F') (hsub : F' ≤ F) (hu : 0 ≤ U) (ht : 0 ≤ T) :
    let B := U + T + (R^a * F / η)^((p-1)⁻¹)
    (R*r)^a * F' ≤ η * (B*r^δ)^(p-1) := by
  intro B
  have hm := sub_pos.mpr hp
  have hF := hF'.trans hsub
  have hM : 0 ≤ R^a * F / η := by positivity
  have hB : (R^a * F / η)^((p-1)⁻¹) ≤ B := le_add_of_nonneg_left (add_nonneg hu ht)
  have hB₀ := (rpow_nonneg hM ((p-1)⁻¹)).trans hB
  have h := rpow_le_rpow (rpow_nonneg hM _) hB hm.le
  rw [rpow_inv_rpow hM hm.ne', div_le_iff₀ hη] at h
  have h' := rpow_le_rpow_of_exponent_ge hr hr1 ((lt_div_iff₀ hm).mp hδ).le
  rw [mul_rpow hR.le hr.le, mul_rpow hB₀ (rpow_nonneg hr.le _), ← rpow_mul hr.le]
  calc
    _ = (R^a * F') * r^a := by ring
    _ ≤ (B^(p-1) * η) * r^(δ*(p-1)) := mul_le_mul
      ((mul_le_mul_of_nonneg_left hsub (by positivity)).trans h) h' (by positivity)
      (by positivity)
    _ = _ := by ring

#print axioms small_load

-- claim: E4-t2-8@1
/-- Interpolate two bounds on a whole-space mean oscillation Y.
At scale r, use the translation estimate of order β and the plain
L^q estimate B. This gives the claimed power of each norm without
an intersection-volume lower bound. The passage from translation
norms to mean oscillation and the Campanato embedding are inputs. -/
theorem interpolation {Y A B N q α β r : ℝ}
    (hY : 0 ≤ Y) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hN : 0 < N) (hq : 0 < q) (hα : 0 < α) (hg : α < β - N/q)
    (hr : 0 < r) (diff : Y ≤ A * r^β) (plain : Y ≤ B) :
    let θ := (α*q+N)/(β*q)
    Y ≤ A^θ * B^(1-θ) * r^(α+N/q) := by
  intro θ
  have hb : 0 < β := by linarith [div_pos hN hq]
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ' : θ < 1 := by
    unfold θ
    rw [div_lt_iff₀ (by positivity)]
    have h : N/q < β-α := by linarith
    linarith [(div_lt_iff₀ hq).mp h]
  have he : β*θ = α + N/q := by unfold θ; field_simp
  calc
    Y = Y^θ * Y^(1-θ) := by
      rw [← rpow_add_of_nonneg hY hθ.le (sub_nonneg.mpr hθ'.le),
        show θ + (1-θ) = 1 by ring, rpow_one]
    _ ≤ (A * r^β)^θ * B^(1-θ) :=
      mul_le_mul (rpow_le_rpow hY diff hθ.le) (rpow_le_rpow hY plain (sub_nonneg.mpr hθ'.le))
        (rpow_nonneg hY _) (by positivity)
    _ = _ := by
      rw [mul_rpow hA (rpow_nonneg hr.le _), ← rpow_mul hr.le, he]
      ring

#print axioms interpolation

open MeasureTheory Filter NonLocalLib.Kernel.LevelIteration

-- claim: E4-t3-2@1
/-- A sufficient level-set criterion for the three-term bound.
On the inner ball, assume a superlinear estimate for the measures
of the superlevel sets at the indicated cutoffs and a small initial
measure. The essential supremum estimate follows. Deriving this
criterion from the equation or the cited local bound remains open. -/
theorem local_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (u : X → ℝ) {C M T R p a F A D b q β : ℝ}
    (hc : 0 ≤ C) (hm : 0 ≤ M) (ht : 0 ≤ T) (hr : 0 < R) (hf : 0 ≤ F)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hb : 0 ≤ b)
    (hq : 0 < q) (hq1 : q < 1) (hg : 0 < β)
    (gain : b * q^β ≤ 1) (small : D * A^β ≤ q) :
    let L := C * (M + T + (R^a * F)^((p-1)⁻¹))
    let E := fun n : ℕ => {x | L*(1-q^n) < |u x|}
    (∀ n, μ (E n) ≠ ⊤) →
    (μ (E 0)).toReal ≤ A →
    (∀ n, (μ (E (n+1))).toReal ≤ D * b^n * (μ (E n)).toReal * (μ (E n)).toReal^β) →
    ∀ᵐ x ∂μ, |u x| ≤ L := by
  intro L E hfin h0 step
  have hL : 0 ≤ L := by unfold L; positivity
  have h := (superlinear (Y := fun n => (μ (E n)).toReal) ha hd hb hq hq1 hg
    gain small (fun _ => ENNReal.toReal_nonneg) h0 step).2
  rw [ae_iff]
  refine le_bot_iff.mp ?_
  have ht' := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at ht'
  apply ge_of_tendsto ht'
  refine Eventually.of_forall fun n => ?_
  rw [ENNReal.ofReal_toReal (hfin n)]
  apply measure_mono
  intro x hx
  change L*(1-q^n) < |u x|
  exact lt_of_le_of_lt
    (mul_le_of_le_one_right hL (sub_le_self _ (pow_nonneg hq.le _))) (lt_of_not_ge hx)

#print axioms local_bound

-- claim: E4-t4-2@1
/-- Choose a finite number of integrability gains to reach a given
subcritical target. Construct all intermediate radii, including the
cutoff margins of Proposition 4.1, and telescope any corresponding
one-step bounds. The estimates of the second differences themselves
and the final embedding are outside this result. -/
theorem finite_gains {N p s δ : ℝ} (hp : 0 < p) (hg : δ < s) :
    ∃ (n : ℕ) (h : ℝ) (R : ℕ → ℝ), 0 < n ∧ N/(p+n) < s-δ ∧ 0 < h ∧
      R 0 + 4*h = 7/8 ∧ R n + 4*h = 3/4 ∧
      (∀ i, i < n → 4*h < R i ∧ R i ≤ 1-5*h ∧ R i-4*h = R (i+1)+4*h) ∧
      ∀ (Y : ℕ → ℝ) (C : ℝ), 0 ≤ C → (∀ i, 0 ≤ Y i) →
        (∀ i, i < n → Y (i+1) ≤ C * (Y i + 1)) →
        Y n + 1 ≤ (C+1)^n * (Y 0+1) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (N/(s-δ) - p))
  obtain ⟨hn₁, hn₂⟩ := max_lt_iff.mp hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  let h := 1 / (64 * (n : ℝ))
  let R := fun i : ℕ => 7/8 - 4 * (2*(i : ℝ)+1) * h
  have h0 : 0 < h := by unfold h; positivity
  have he : 64 * (n : ℝ) * h = 1 := by unfold h; field_simp
  refine ⟨n, h, R, by exact_mod_cast hn₀, ?_, h0, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    have ha : N/(s-δ) < p+n := by linarith
    linarith [(div_lt_iff₀ (sub_pos.mpr hg)).mp ha]
  · unfold R
    simp only [Nat.cast_zero]
    ring
  · unfold R
    linarith
  · intro i hi
    have hle : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    have hi' : 0 ≤ (i : ℝ) := by positivity
    unfold R
    rw [Nat.cast_add, Nat.cast_one]
    refine ⟨?_, ?_, by ring⟩
    · linarith [mul_le_mul_of_nonneg_right hle h0.le]
    · linarith [mul_nonneg hi' h0.le, mul_le_mul_of_nonneg_right hn₁.le h0.le]
  · intro Y C hc hy step
    have bound (i : ℕ) (hi : i ≤ n) : Y i + 1 ≤ (C+1)^i * (Y 0 + 1) := by
      induction i with
      | zero => simp
      | succ i ih =>
        have H := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hi))
          (show 0 ≤ C+1 by positivity)
        rw [pow_succ]
        linarith [step i hi, hy i]
    exact bound n le_rfl

#print axioms finite_gains

-- claim: E4-t5-2@1
/-- Solve the coupled order and integrability recursion of pp. 32–33.
The explicit formula yields a finite crossing of the Morrey target.
When sp exceeds p−1, the separate argument for reducing the order
of a difference quotient is still needed. No regularity of a solution
is inferred merely from the arithmetic of its exponents. -/
theorem order_gain {N s p δ : ℝ} {β θ : ℕ → ℝ}
    (hp : 1 < p) (hg : δ < s*p/(p-1))
    (hb : β 0 = p) (ht : θ 0 = s - 1/p)
    (sb : ∀ i, β (i+1) = β i + p-1)
    (st : ∀ i, θ (i+1) = (θ i * β i + s*p) / β (i+1)) :
    (∀ i, β i = p + i*(p-1) ∧ θ i * β i = s*p*(i+1)-1) ∧
    ∃ i, 0 < i ∧ δ < 1/β i + θ i - N/β i := by
  have hp₀ : 0 < p := by linarith
  have hm := sub_pos.mpr hp
  have f (i : ℕ) : β i = p + i*(p-1) ∧ θ i * β i = s*p*(i+1)-1 := by
    induction i with
    | zero =>
      rw [ht, hb]
      simp only [Nat.cast_zero]
      constructor <;> field_simp <;> ring
    | succ i ih =>
      have h : 0 < β (i+1) := by rw [sb, ih.1]; nlinarith [(show 0 ≤ (i:ℝ) by positivity)]
      rw [st, div_mul_cancel₀ _ h.ne', sb, ih.2, ih.1, Nat.cast_succ]
      constructor <;> ring
  refine ⟨f, ?_⟩
  have d := sub_pos.mpr ((lt_div_iff₀ hm).mp hg)
  obtain ⟨i, hi⟩ := exists_nat_gt (max 0 ((δ*p+N-s*p)/(s*p-δ*(p-1))))
  obtain ⟨h0, hi⟩ := max_lt_iff.mp hi
  have hb' : 0 < β i := by rw [(f i).1]; positivity
  refine ⟨i, by exact_mod_cast h0, ?_⟩
  have h := (div_lt_iff₀ d).mp hi
  apply (mul_lt_mul_iff_left₀ hb').mp
  rw [sub_mul, add_mul, div_mul_cancel₀ _ hb'.ne', div_mul_cancel₀ _ hb'.ne', (f i).2, (f i).1]
  linarith

#print axioms order_gain

end NonLocalLib.Application.E4Scales
