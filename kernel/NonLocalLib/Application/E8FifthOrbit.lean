module

public import NonLocalLib.Application.E8FifthClock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E8 · Duhamel identity and endpoint inequalities

Bonforte, Sire and Vázquez, journal version (2015), pp. 4–19.
We work with positive-time representatives of the potential
equation following (11) and (27). The scaling inequality is the
order input of (47), made explicit. No limiting profile, absolute
bound or regularity modulus is assumed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open scoped NNReal ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {G : X → X → ℝ} {u : ℝ → X → ℝ} {f g S T : X → ℝ}
    {m a b c h t τ K M B A δ ε p q r x y z : ℝ}

structure Equation (μ : Measure X) (G : X → X → ℝ) (m : ℝ)
    (u : ℝ → X → ℝ) : Prop where
  meas : ∀ t > 0, Measurable (u t)
  pos : ∀ t > 0, ∀ x, 0 ≤ u t x
  int : ∀ t > 0, Integrable (u t) μ
  row : ∀ t > 0, ∀ x, Integrable (fun y => G x y * u t y) μ
  time : ∀ a b, 0 < a → a < b → ∀ x, IntegrableOn (fun t => u t x ^ m) (Icc a b)
  balance : ∀ a b, 0 < a → a < b → ∀ x,
    (∫ t in Icc a b, u t x ^ m) =
      potential μ G (u a) x - potential μ G (u b) x

def ScaleOrder (m : ℝ) (u : ℝ → X → ℝ) : Prop :=
  ∀ a b, 0 < a → a ≤ b → ∀ x, v m u a x ≤ v m u b x

def Active (μ : Measure X) (u : ℝ → X → ℝ) : Prop :=
  ∃ t > 0, 0 < ∫ x, u t x ∂μ

omit [IsFiniteMeasure μ] in
theorem Equation.scaled_pos (h : Equation μ G m u) (ht : 0 < t) (x : X) :
    0 ≤ v m u t x := mul_nonneg (Real.rpow_nonneg ht.le _) (h.pos _ ht _)

omit [IsFiniteMeasure μ] in
theorem Equation.scaled_row (h : Equation μ G m u) (ht : 0 < t) (x : X) :
    Integrable (fun y => G x y * v m u t y) μ := by
  have he (y : X) : G x y * v m u t y = t^(exponent m)*(G x y * u t y) := by
    unfold v
    ring
  simp_rw [he]
  exact (h.row _ ht x).const_mul _

theorem potential_v (μ : Measure X) (G : X → X → ℝ) (m : ℝ) (u : ℝ → X → ℝ)
    (t : ℝ) (x : X) :
    potential μ G (v m u t) x = t^(exponent m)*potential μ G (u t) x := by
  unfold potential v
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by ring)

omit [IsFiniteMeasure μ] in
theorem Equation.between (h : Equation μ G m u) (hm : 1 < m) (ho : ScaleOrder m u)
    (ht : 0 < t) (x : X) :
    2 * potential μ G (v m u t) x - potential μ G (v m u (step m*t)) x ∈
      Icc ((m-1)*v m u t x^m) ((m-1)*v m u (step m*t) x^m) := by
  have ht' := step_lt hm ht
  have ht₀ := ht.trans ht'
  let b := step m*t
  have he : 2 * potential μ G (v m u t) x - potential μ G (v m u b) x =
      (2*t^(exponent m))*(∫ τ in Icc t b, u τ x^m) := by
    rw [h.balance t b ht ht' x,potential_v,potential_v]
    unfold b
    rw [double hm ht]
    ring
  rw [he]
  have h₁ := h.time t b ht ht' x
  have h₂ : 0 ≤ 2*t^(exponent m) := by positivity
  have hm₀ := zero_le_one.trans hm.le
  constructor
  · rw [← step_integral hm ht (h.scaled_pos ht x)]
    apply mul_le_mul_of_nonneg_left _ h₂
    refine setIntegral_mono_on (clock_int hm ht b _) h₁ measurableSet_Icc ?_
    intro τ hτ
    have hτ₀ := ht.trans_le hτ.1
    apply Real.rpow_le_rpow (div_nonneg (h.scaled_pos ht x) (by positivity)) _ hm₀
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hτ₀ _),mul_comm]
    exact ho t τ ht hτ.1 x
  rw [← step_integral hm ht (h.scaled_pos ht₀ x)]
  apply mul_le_mul_of_nonneg_left _ h₂
  refine setIntegral_mono_on h₁ (clock_int hm ht b _) measurableSet_Icc ?_
  intro τ hτ
  have hτ₀ := ht.trans_le hτ.1
  apply Real.rpow_le_rpow (h.pos _ hτ₀ _) _ hm₀
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hτ₀ _),mul_comm]
  exact ho τ b hτ₀ hτ.2 x

theorem Equation.bounded (h : Equation μ G m u) (hm : 1 < m) (hk : Green μ G K)
    (ho : ScaleOrder m u) (ht : 0 < t) :
    Box (v m u t) (limitHeight m K) := by
  refine hk.absolute hm ((h.int _ ht).const_mul _) ((h.meas _ ht).const_mul _)
    (h.scaled_pos ht) (h.scaled_row ht) ?_
  intro x
  have h' := step_lt hm ht
  have hh : potential μ G (v m u t) x ≤ potential μ G (v m u (step m*t)) x :=
    integral_mono (h.scaled_row ht x) (h.scaled_row (ht.trans h') x)
      (fun y => mul_le_mul_of_nonneg_left (ho _ _ ht h'.le y) (hk.nonneg _ _))
  linarith only [(h.between hm ho ht x).1,hh]

#print axioms Equation.between
#print axioms Equation.bounded

end NonLocalLib.Application.E8Fifth
