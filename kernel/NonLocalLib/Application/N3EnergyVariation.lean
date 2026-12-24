module

public import NonLocalLib.Application.N3Mixed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Integrable interactions of a monotone function

Tao, Tian and Du (2017), pp. 289–290. For Lemma 3.7 we
will use the running supremum to the right. A bounded
nonincreasing function has integrable two-point differences
against any even kernel with finite first moment. The kernel
itself need not be integrable.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1


variable {a B : ℝ} {m : ℝ → ℝ} {k : ℝ → ℝ≥0}

structure Decreasing (m : ℝ → ℝ) (B : ℝ) : Prop where
  anti : Antitone m
  bound : ∀ x, |m x| ≤ B

def MomentOne (k : ℝ → ℝ≥0) : Prop :=
  Integrable (fun s : ℝ => (k |s| : ℝ) * |s|)

theorem Decreasing.boundary (h : Decreasing m B) (a s : ℝ) :
    |∫ x in a..a+s, m x| ≤ B * |s| := by
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a+s)
    (f := m) (C := B) (fun x _ => by rw [Real.norm_eq_abs]; exact h.bound x)
  simpa only [Real.norm_eq_abs, add_sub_cancel_left] using b

theorem Decreasing.shift (h : Decreasing m B) (ha : 0 ≤ a) (s : ℝ) :
    (∫ x in Ioc 0 a, |m x - m (x+s)|) ≤ 2 * B * |s| := by
  have i (b c : ℝ) : IntervalIntegrable m volume b c := h.anti.intervalIntegrable
  have j : Antitone (fun x => m (x+s)) := fun _ _ e => h.anti (add_le_add_left e _)
  have hg : (∫ x in Ioc 0 a, |m x - m (x+s)|) = |∫ x in Ioc 0 a, m x - m (x+s)| := by
    rcases le_total 0 s with hs | hs
    · have hv (x : ℝ) : 0 ≤ m x - m (x+s) :=
        sub_nonneg.mpr (h.anti (le_add_of_nonneg_right hs))
      have e : 0 ≤ ∫ x in Ioc 0 a, m x - m (x+s) :=
        integral_nonneg_of_ae (Eventually.of_forall hv)
      simp_rw [abs_of_nonneg (hv _), abs_of_nonneg e]
    · have hv (x : ℝ) : m x - m (x+s) ≤ 0 :=
        sub_nonpos.mpr (h.anti (add_le_of_nonpos_right hs))
      have e : (∫ x in Ioc 0 a, m x - m (x+s)) ≤ 0 :=
        integral_nonpos_of_ae (Eventually.of_forall hv)
      simp_rw [abs_of_nonpos (hv _), integral_neg, abs_of_nonpos e]
  have eq : (∫ x in Ioc 0 a, m x - m (x+s)) =
      (∫ x in (0:ℝ)..s, m x) - (∫ x in a..a+s, m x) := by
    rw [← intervalIntegral.integral_of_le ha,
      intervalIntegral.integral_sub (i _ _) j.intervalIntegrable,
      intervalIntegral.integral_comp_add_right m s, zero_add]
    linarith only [intervalIntegral.integral_add_adjacent_intervals (i 0 s) (i s (a+s)),
      intervalIntegral.integral_add_adjacent_intervals (i 0 a) (i a (a+s))]
  have e₁ := h.boundary 0 s
  rw [zero_add] at e₁
  rw [hg, eq]
  exact (abs_sub _ _).trans ((add_le_add e₁ (h.boundary a s)).trans_eq (by ring))

/-- The block of interactions with both endpoints in (0,a]. -/
def block (k : ℝ → ℝ≥0) (m : ℝ → ℝ) (a : ℝ) (p : ℝ × ℝ) :=
  if p.1 ∈ Ioc 0 a ∧ p.2 ∈ Ioc 0 a then
    2*(k |p.2-p.1| : ℝ) * (m p.1 - m p.2) else 0

theorem block_measurable (hk : Measurable k) (h : Decreasing m B) (a : ℝ) :
    Measurable (block k m a) := by
  have hm := h.anti.measurable
  exact Measurable.ite ((measurable_fst measurableSet_Ioc).inter
    (measurable_snd measurableSet_Ioc)) (by fun_prop) measurable_const

theorem block_rep (k : ℝ → ℝ≥0) (m : ℝ → ℝ) (a s x : ℝ) :
    ‖block k m a (x,x+s)‖ =
      2*(k |s| : ℝ) * ((Ioc 0 a ∩ {y : ℝ | y+s ∈ Ioc 0 a}).indicator
        (fun y => |m y - m (y+s)|) x) := by
  simp only [block, indicator, mem_inter_iff, mem_ofPred_eq, Real.norm_eq_abs, add_sub_cancel_left]
  split
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*(k |s| : ℝ))]
  · simp

theorem block_integrable (hk : Measurable k) (hi : MomentOne k) (h : Decreasing m B)
    (ha : 0 ≤ a) : Integrable (block k m a) ((volume : Measure ℝ).prod volume) := by
  let W := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let T (p : ℝ × ℝ) := (p.2,p.2+p.1)
  have ht : MeasurePreserving T W W := measurePreserving_prod_add_swap volume volume
  have hm := block_measurable hk h a
  rw [← ht.integrable_comp hm.aestronglyMeasurable,
    integrable_prod_iff (hm.comp ht.measurable).aestronglyMeasurable]
  have hg (s : ℝ) : IntegrableOn (fun x => |m x-m (x+s)|) (Ioc 0 a) := by
    have j : Antitone (fun x => m (x+s)) := fun _ _ e => h.anti (add_le_add_left e _)
    exact (h.anti.intervalIntegrable.1.sub j.intervalIntegrable.1).abs
  have sel (s : ℝ) : MeasurableSet (Ioc 0 a ∩ {y : ℝ | y+s ∈ Ioc 0 a}) :=
    measurableSet_Ioc.inter ((measurable_id.add_const s) measurableSet_Ioc)
  constructor
  · filter_upwards with s
    apply (integrable_norm_iff (hm.comp (show Measurable (fun x => (x,x+s)) by
      fun_prop)).aestronglyMeasurable).mp
    change Integrable (fun x : ℝ => ‖block k m a (x,x+s)‖) volume
    simp only [block_rep]
    exact (((hg s).mono_set inter_subset_left).integrable_indicator (sel s)).const_mul _
  · have h1 : Integrable (fun s : ℝ => (k |s| : ℝ) * |s|) := hi
    refine (h1.const_mul (4*B)).mono'
      (hm.comp ht.measurable).aestronglyMeasurable.norm.integral_prod_right' ?_
    filter_upwards with s
    change ‖∫ x : ℝ, ‖block k m a (x,x+s)‖‖ ≤ _
    rw [Real.norm_eq_abs]
    simp only [block_rep, integral_const_mul]
    rw [abs_of_nonneg]
    · rw [integral_indicator (sel s)]
      have le := setIntegral_mono_set (hg s) (Eventually.of_forall
        (fun x => abs_nonneg (m x - m (x+s))))
        (show Ioc 0 a ∩ {y : ℝ | y+s ∈ Ioc 0 a} ≤ᵐ[volume] Ioc 0 a from
          Eventually.of_forall (fun _ hx => hx.1))
      refine (mul_le_mul_of_nonneg_left (le.trans (h.shift ha s)) (by positivity :
        0 ≤ 2*(k |s| : ℝ))).trans_eq ?_
      ring
    · refine mul_nonneg (by positivity) (integral_nonneg ?_)
      intro y
      simp only [indicator]
      split <;> positivity

#print axioms block_integrable

end NonLocalLib.Application.N3.Mixed
