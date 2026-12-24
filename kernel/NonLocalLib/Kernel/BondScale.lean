module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing a long bond to short ones

In a convex region every subsegment of a bond remains admissible. An
integer subdivision, Cauchy–Schwarz and translation invariance bound
the energy at larger scales by the energy at the original horizon.
Taking the region to be the entire space handles zero extensions.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Metric Set
open scoped Classical

namespace NonLocalLib.Kernel.BondScale

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {u : E → ℝ}

/-- A bond contributes only if both endpoints lie in the region. -/
def increment (S : Set E) (u : E → ℝ) (z x : E) :=
  if x ∈ S ∧ x + z ∈ S then u (x + z) - u x else 0

omit [NormedSpace ℝ E] in
theorem abs_bound (S : Set E) (u : E → ℝ) (z x : E) :
    increment S u z x ^ 2 ≤ 2 * (u (x + z) ^ 2 + u x ^ 2) := by
  unfold increment
  split
  · linarith only [sq_nonneg (u (x + z) + u x)]
  · rw [zero_pow (by decide : 2 ≠ 0)]
    positivity

/-- A chain with m steps costs at most m times the sum of the squared
increments. No regularity of the function is needed. -/
theorem chain (hs : Convex ℝ S) {m : ℕ} (hm : 0 < m) (u : E → ℝ) (z x : E) :
    increment S u (m • z) x ^ 2 ≤
      m * ∑ i ∈ Finset.range m, increment S u z (x + i • z) ^ 2 := by
  by_cases both : x ∈ S ∧ x + m • z ∈ S
  · have step (i : ℕ) (hi : i ≤ m) : x + i • z ∈ S := by
      have pos : 0 < (m : ℝ) := by exact_mod_cast hm
      have frac : (i : ℝ) / m ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one pos).mpr (by exact_mod_cast hi)⟩
      have mem := hs.lineMap_mem both.1 both.2 frac
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℝ m,
        smul_smul, div_mul_cancel₀ _ pos.ne', Nat.cast_smul_eq_nsmul, add_comm] at mem
      exact mem
    have telescope : (∑ i ∈ Finset.range m, increment S u z (x + i • z)) =
        increment S u (m • z) x := by
      calc
        _ = ∑ i ∈ Finset.range m, (u (x + (i + 1) • z) - u (x + i • z)) := by
          apply Finset.sum_congr rfl
          intro i hi
          have lt := Finset.mem_range.mp hi
          have next := step (i + 1) lt
          rw [add_smul, one_smul, ← add_assoc] at next ⊢
          simp only [increment, step i lt.le, next, and_self, ↓reduceIte]
        _ = _ := by
          rw [Finset.sum_range_sub (fun i => u (x + i • z))]
          simp only [zero_smul, add_zero, increment, both, and_self, ↓reduceIte]
    rw [← telescope]
    simpa only [Finset.card_range] using sq_sum_le_card_mul_sum_sq
      (s := Finset.range m) (f := fun i => increment S u z (x + i • z))
  · rw [increment, ite_eq_right both, zero_pow (by decide : 2 ≠ 0)]
    positivity

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Set E} {u : E → ℝ} {k : ℝ → ℝ} {a c δ R : ℝ}

/-- Work with measurable representatives on a fixed ambient space. -/
structure Square (u : E → ℝ) : Prop where
  measurable : Measurable u
  finite : Integrable (fun x => u x ^ 2)

def mass (u : E → ℝ) := ∫ x, u x ^ 2

def shift (S : Set E) (u : E → ℝ) (z : E) := ∫ x, increment S u z x ^ 2

def scatter (S : Set E) (u : E → ℝ) (R : ℝ) :=
  ∫ z : E, if ‖z‖ ≤ R then shift S u z else 0

def scaled (d : ℕ) (k : ℝ → ℝ) (δ r : ℝ) := k (r / δ) / δ ^ (d + 2)

def energy (S : Set E) (u : E → ℝ) (k : ℝ → ℝ) (δ : ℝ) :=
  ∫ z : E, scaled (finrank ℝ E) k δ ‖z‖ * shift S u z

/-- A fixed positive lower bound on a nonzero inner ball suffices.
Monotonicity outside the inner ball is not used. -/
structure Core (k : ℝ → ℝ) (a c : ℝ) : Prop where
  radius : 0 < a
  unit : a ≤ 1
  lower : 0 < c
  nonneg : ∀ r, 0 ≤ r → 0 ≤ k r
  positive : ∀ r ∈ Ioc 0 a, c ≤ k r

/-- Bochner integrability rules out a zero value returned by convention. -/
def FiniteEnergy (S : Set E) (u : E → ℝ) (k : ℝ → ℝ) (δ : ℝ) : Prop :=
  Integrable (fun z : E => scaled (finrank ℝ E) k δ ‖z‖ * shift S u z)

theorem shift_nonneg (S : Set E) (u : E → ℝ) (z : E) : 0 ≤ shift S u z :=
  integral_nonneg fun _ => sq_nonneg _

theorem Square.meas (hu : Square u) (s : MeasurableSet S) :
    Measurable (Function.uncurry (increment S u)) := by
  have add : Measurable (fun z : E × E => z.2 + z.1) := measurable_snd.add measurable_fst
  exact Measurable.ite ((measurable_snd s).inter (add s))
    ((hu.measurable.comp add).sub (hu.measurable.comp measurable_snd)) measurable_const

theorem Square.meas_shift (hu : Square u) (s : MeasurableSet S) : Measurable (shift S u) :=
  (StronglyMeasurable.integral_prod_right
    ((hu.meas s).pow_const (2 : ℕ)).stronglyMeasurable).measurable

theorem Square.integrable (hu : Square u) (s : MeasurableSet S) (z : E) :
    Integrable (fun x => increment S u z x ^ 2) := by
  have m := (hu.meas s).comp (measurable_const (a := z) |>.prodMk measurable_id)
  exact (((hu.finite.comp_add_right z).add hu.finite).const_mul 2).mono'
    ((m.pow_const (2 : ℕ)).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => by
      change ‖increment S u z x ^ 2‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact abs_bound _ _ _ _)

theorem shift_bound (hu : Square u) (s : MeasurableSet S) (z : E) :
    shift S u z ≤ 4 * mass u := by
  have right : Integrable (fun x => u (x + z) ^ 2) := hu.finite.comp_add_right z
  have h := integral_mono (hu.integrable s z) ((right.add hu.finite).const_mul 2)
    (abs_bound S u z)
  change shift S u z ≤ ∫ x, 2 * (u (x + z) ^ 2 + u x ^ 2) at h
  rw [integral_const_mul, integral_add right hu.finite,
    integral_add_right_eq_self (fun x => u x ^ 2) z] at h
  unfold mass
  linarith only [h]

theorem shift_mul (hu : Square u) (s : MeasurableSet S) (hs : Convex ℝ S)
    {m : ℕ} (hm : 0 < m) (z : E) : shift S u (m • z) ≤ (m : ℝ) ^ 2 * shift S u z := by
  let F (i : ℕ) (x : E) := increment S u z (x + i • z) ^ 2
  have hi (i : ℕ) : Integrable (F i) := (hu.integrable s z).comp_add_right (i • z)
  have sum : Integrable (fun x => ∑ i ∈ Finset.range m, F i x) :=
    integrable_finsetSum _ (fun i _ => hi i)
  have bound := integral_mono (hu.integrable s (m • z)) (sum.const_mul (m : ℝ)) (chain hs hm u z)
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)] at bound
  have same (i : ℕ) : (∫ x, F i x) = shift S u z :=
    integral_add_right_eq_self (fun x => increment S u z x ^ 2) _
  simp_rw [same] at bound
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq, mul_assoc, shift] using bound

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] in
theorem Core.scaled_nonneg (core : Core k a c) (hδ : 0 < δ) (d : ℕ)
    {r : ℝ} (hr : 0 ≤ r) : 0 ≤ scaled d k δ r :=
  div_nonneg (core.nonneg _ (div_nonneg hr hδ.le)) (by positivity)

theorem energy_nonneg (core : Core k a c) (hδ : 0 < δ) (S : Set E) (u : E → ℝ) :
    0 ≤ energy S u k δ :=
  integral_nonneg fun z => mul_nonneg (core.scaled_nonneg hδ _ (norm_nonneg _))
    (shift_nonneg S u z)

theorem core_of_moment (nonneg : ∀ r, 0 ≤ r → 0 ≤ k r)
    (cutoff : ∀ r, 1 < r → k r = 0) (mono : AntitoneOn k (Ioc 0 1))
    (positive : 0 < ∫ z : E, k ‖z‖ * ‖z‖ ^ 2) :
    ∃ a c, Core k a c := by
  have found : ∃ r ∈ Ioc (0 : ℝ) 1, 0 < k r := by
    by_contra! bad
    have zero : (∫ z : E, k ‖z‖ * ‖z‖ ^ 2) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with z
      change k ‖z‖ * ‖z‖ ^ 2 = 0
      rcases eq_or_ne z 0 with rfl | hz
      · simp
      rcases le_or_gt ‖z‖ 1 with small | large
      · rw [le_antisymm (bad _ ⟨norm_pos_iff.mpr hz, small⟩)
          (nonneg _ (norm_nonneg z)), zero_mul]
      · rw [cutoff _ large, zero_mul]
    exact positive.ne' zero
  obtain ⟨a, ha, pos⟩ := found
  exact ⟨a, k a, ha.1, ha.2, pos, nonneg, fun r hr =>
    mono ⟨hr.1, hr.2.trans ha.2⟩ ha hr.2⟩

theorem shift_zero (S : Set E) (u : E → ℝ) : shift S u 0 = 0 := by
  simp [shift, increment]

private theorem short (core : Core k a c) (hδ : 0 < δ)
    (hu : Square u) (s : MeasurableSet S) (hs : Convex ℝ S)
    {m : ℕ} (hm : 0 < m) (step : R ≤ (m : ℝ) * (a * δ)) (z : E) :
    (if ‖(m : ℝ) • z‖ ≤ R then shift S u ((m : ℝ) • z) else 0) ≤
      ((m : ℝ) ^ 2 * δ ^ (finrank ℝ E + 2) / c) *
        (scaled (finrank ℝ E) k δ ‖z‖ * shift S u z) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have cpos := core.lower
  have nonneg := shift_nonneg S u z
  split
  · rename_i hz
    rcases eq_or_ne z 0 with rfl | nz
    · simp [shift_zero]
    rw [norm_smul, Real.norm_of_nonneg hm'.le] at hz
    have small : ‖z‖ / δ ∈ Ioc (0 : ℝ) a :=
      ⟨div_pos (norm_pos_iff.mpr nz) hδ, (div_le_iff₀ hδ).mpr
        (le_of_mul_le_mul_left (hz.trans step) hm')⟩
    rw [Nat.cast_smul_eq_nsmul]
    apply (shift_mul hu s hs hm z).trans
    unfold scaled
    field_simp
    exact mul_le_mul_of_nonneg_left (core.positive _ small) nonneg
  · exact mul_nonneg (by positivity) (mul_nonneg (core.scaled_nonneg hδ _ (norm_nonneg _)) nonneg)

/-- Comparison with a normalized large ball, uniform in δ once the
radius R is at least the radius of the positive inner ball aδ. -/
theorem compare (core : Core k a c) (hδ : 0 < δ) (size : a * δ ≤ R)
    (hu : Square u) (s : MeasurableSet S) (hs : Convex ℝ S)
    (finite : FiniteEnergy S u k δ) :
    scatter S u R ≤ (2 * R / a) ^ (finrank ℝ E + 2) / c * energy S u k δ := by
  let m := ⌈R / (a * δ)⌉₊
  have apos := core.radius
  have cpos := core.lower
  have hr := (mul_pos apos hδ).trans_le size
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have step : R ≤ (m : ℝ) * (a * δ) :=
    (div_le_iff₀ (mul_pos apos hδ)).mp (Nat.le_ceil _)
  have length : (m : ℝ) * δ ≤ 2 * R / a := by
    have lt : (m : ℝ) < R / (a * δ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h := (lt_div_iff₀ (mul_pos apos hδ)).mp
      (show (m : ℝ) - 1 < R / (a * δ) by linarith only [lt])
    rw [le_div_iff₀ apos]
    linarith only [h, size]
  let F (z : E) := if ‖z‖ ≤ R then shift S u z else 0
  let A := (m : ℝ) ^ 2 * δ ^ (finrank ℝ E + 2) / c
  have bound := short core hδ hu s hs hm step
  have right := Integrable.const_mul finite A
  have left : Integrable (fun z : E => F ((m : ℝ) • z)) := by
    have meas : Measurable F := Measurable.ite
      (measurableSet_le measurable_norm measurable_const) (hu.meas_shift s) measurable_const
    apply right.mono' ((meas.comp (measurable_const.smul measurable_id)).aestronglyMeasurable)
    filter_upwards with z
    have nonneg : 0 ≤ F ((m : ℝ) • z) := by
      unfold F
      split
      · exact shift_nonneg _ _ _
      · exact le_rfl
    change ‖F ((m : ℝ) • z)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg nonneg]
    exact bound z
  have estimate := integral_mono left right bound
  rw [Measure.integral_comp_smul_of_nonneg volume F _ (hR := pos.le), smul_eq_mul,
    integral_const_mul] at estimate
  change ((m : ℝ) ^ finrank ℝ E)⁻¹ * scatter S u R ≤ A * energy S u k δ at estimate
  rw [inv_mul_le_iff₀ (pow_pos pos _), ← mul_assoc] at estimate
  apply estimate.trans
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg core hδ _ _)
  unfold A
  rw [← mul_div_assoc, ← mul_assoc, ← pow_add, ← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg pos.le hδ.le) length _) cpos.le

end NonLocalLib.Kernel.BondScale
