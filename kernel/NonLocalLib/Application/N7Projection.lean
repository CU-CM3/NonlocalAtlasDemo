module

public import NonLocalLib.Kernel.SupportedShift
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# N7 · The L² projection estimate from the actual jump form

Represent each ordered bond by its offset and starting point.
A real-valued field supported in [0,1] has diameter less than 2.
For a probability kernel on offsets of length at most 1 we derive
the coercivity constant directly from the second moment.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N7.Aligned
open NonLocalLib.Kernel.SupportedShift MeasureTheory Set Filter

abbrev Plane := ℝ × ℝ

structure ErrorField (e : ℝ → ℝ) : Prop where
  meas : Measurable e
  square : Integrable (fun x => e x ^ 2)
  zero : ∀ x ∉ Icc (0:ℝ) 1, e x = 0

def inc (e : ℝ → ℝ) (p : Plane) := e (p.2+p.1)-e p.2
def energy (μ : Measure ℝ) (e : ℝ → ℝ) := ∫ p, inc e p ^ 2 ∂μ.prod volume
def moment (μ : Measure ℝ) := ∫ z, z^2 ∂μ

/-- Testing the error e = u − u_h against I_h u − u_h = e − i. -/
def Orthogonal (μ : Measure ℝ) (e i : ℝ → ℝ) :=
  (∫ p, inc e p * (inc e p - inc i p) ∂μ.prod volume) = 0

variable {e i : ℝ → ℝ}

lemma ErrorField.narrow (a : ErrorField e) : Narrow e 2 := by
  intro x y hx hy
  have r : x ∈ Icc (0:ℝ) 1 := Classical.byContradiction fun h => hx (a.zero _ h)
  have s : y ∈ Icc (0:ℝ) 1 := Classical.byContradiction fun h => hy (a.zero _ h)
  rw [Real.norm_eq_abs]
  exact abs_lt.mpr ⟨by linarith [s.1,r.2],by linarith [r.1,s.2]⟩

lemma ErrorField.readable (a : ErrorField e) : Measurable (inc e) :=
  (a.meas.comp (measurable_snd.add measurable_fst)).sub (a.meas.comp measurable_snd)

lemma ErrorField.control (a : ErrorField e) (z : ℝ) :
    Integrable (edge e z) ∧ jumps volume e z ≤ 4*massSq volume e := by
  have j := a.square.comp_add_right z
  have m : Measurable (edge e z) :=
    ((a.meas.comp (measurable_id.add measurable_const)).sub a.meas).pow_const _
  have k (x : ℝ) : edge e z x ≤ 2*((e (x+z))^2 + (e x)^2) := by
    unfold edge
    linarith only [sq_nonneg (e (x+z)+e x)]
  have b := (j.add a.square).const_mul (2:ℝ)
  have I : Integrable (edge e z) := by
    refine b.mono' m.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ edge e z x from sq_nonneg _)]
    exact k x
  refine ⟨I,(integral_mono I b k).trans ?_⟩
  rw [integral_const_mul,integral_add' j a.square,integral_add_right_eq_self (f := fun x => e x ^ 2) z]
  unfold massSq
  exact le_of_eq (by ring)

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

lemma squares (a : ErrorField e) :
    Integrable (fun p => inc e p ^ 2) (μ.prod volume) := by
  have k := (a.readable.pow_const 2).aestronglyMeasurable (μ := μ.prod volume)
  refine (integrable_prod_iff k).mpr
    ⟨Eventually.of_forall fun z => (a.control z).1,?_⟩
  apply (integrable_const (4 * massSq volume e)).mono' k.norm.integral_prod_right'
  filter_upwards with z
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  have p : 0 ≤ jumps volume e z := integral_nonneg fun x => sq_nonneg _
  change ‖jumps volume e z‖ ≤ _
  rw [Real.norm_of_nonneg p]
  exact (a.control z).2

lemma as_rows (a : ErrorField e) :
    energy μ e = ∫ z, jumps volume e z ∂μ := integral_prod _ (squares μ a)

lemma upper (a : ErrorField e) : energy μ e ≤ 4 * massSq volume e := by
  rw [as_rows μ a]
  have h : Integrable (jumps volume e) μ := (squares μ a).integral_prod_left
  exact (integral_mono h (integrable_const _) (fun z => (a.control z).2)).trans_eq
    (integral_const _ |>.trans (by simp))

lemma lower (support : ∀ᵐ z ∂μ, |z| ≤ 1) (a : ErrorField e) :
    moment μ * massSq volume e ≤ 9 * energy μ e := by
  have k : Integrable (fun z => ‖z‖^2) μ := by
    refine (integrable_const (1:ℝ)).mono' (continuous_id.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [support] with z h
    rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (one_pow 2)
  have j : Integrable (jumps volume e) μ := (squares μ a).integral_prod_left
  have z := poincare volume (by norm_num : (0:ℝ) ≤ 2) a.narrow
    (show ∀ᵐ z ∂μ, ‖z‖ ≤ (1:ℝ) from support) k a.square
    (Eventually.of_forall fun z => (a.control z).1) j
  rw [as_rows μ a]
  simpa only [moment,Real.norm_eq_abs,sq_abs,show ((2:ℝ)+1)^2=9 by norm_num] using z

def defect (e i : ℝ → ℝ) :=
  ∫ p, inc e p * (inc e p - inc i p) ∂μ.prod volume

lemma with_defect (a : ErrorField e) (b : ErrorField i) :
    energy μ e ≤ energy μ i + 2 * defect μ e i := by
  let G := fun p => inc e p * (inc e p - inc i p)
  have E := squares μ a
  have I := squares μ b
  have gm : Measurable G := a.readable.mul (a.readable.sub b.readable)
  have gi : Integrable G (μ.prod volume) := by
    refine ((E.const_mul (2:ℝ)).add I).mono' gm.aestronglyMeasurable ?_
    filter_upwards with p
    change ‖inc e p * (inc e p - inc i p)‖ ≤ 2 * inc e p ^ 2 + inc i p ^ 2
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith only [sq_nonneg (inc e p - inc i p),
      sq_nonneg (inc e p + inc i p),sq_nonneg (inc i p),sq_nonneg (inc e p)]
  have pt (p) : inc e p ^ 2 ≤ inc i p ^ 2 + 2*G p := by
    unfold G
    linarith only [sq_nonneg (inc e p - inc i p)]
  have k := integral_mono E (I.add (gi.const_mul (2:ℝ))) pt
  rw [integral_add' I (gi.const_mul (2:ℝ)),integral_const_mul] at k
  exact k

theorem projection (a : ErrorField e) (b : ErrorField i) (h : Orthogonal μ e i) :
    energy μ e ≤ energy μ i := by
  have z := with_defect μ a b
  change defect μ e i = 0 at h
  rwa [h,mul_zero,add_zero] at z

theorem best (a : ErrorField e) (b : ErrorField i) (h : Orthogonal μ e i)
    (support : ∀ᵐ z ∂μ, |z| ≤ 1) (pos : 0 < moment μ) :
    massSq volume e ≤ (36 / moment μ) * massSq volume i := by
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ pos).mpr
  linarith only [lower μ support a,projection μ a b h,upper μ b]

end NonLocalLib.Application.N7.Aligned
