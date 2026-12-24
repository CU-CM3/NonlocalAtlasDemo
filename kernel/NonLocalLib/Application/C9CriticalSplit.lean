module

public import NonLocalLib.Application.C9CriticalWeight
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# C9 · Balancing the two Hölder factors by a logarithmic scale
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Critical
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

open NonLocalLib.Kernel.Translation Metric Real
open NonLocalLib.Application.C10.Inversion
variable {n : ℕ} {s p q : ℝ}
local notation "E" => Space n


def delay (h : ℝ) := 1 + Real.log (1+h)
def tau (h : ℝ) := (delay h)⁻¹

theorem delay_ge {h : ℝ} (hh : 0 ≤ h) : 1 ≤ delay h :=
  le_add_of_nonneg_right (Real.log_nonneg (by linarith))

theorem tau_range {h : ℝ} (hh : 0 ≤ h) : 0 < tau h ∧ tau h ≤ 1 := by
  have l := delay_ge hh
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le l),inv_le_one_of_one_le₀ l⟩

theorem control {h w : ℝ} (hh : 0 ≤ h) (hw : 0 ≤ w) :
    w ^ tau h ≤ Real.exp 1 * (1 + w/(1+h)) := by
  have e : (1+h) ^ tau h ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos (by positivity : 0 < 1+h),Real.exp_le_exp]
    have p : 0 < delay h := zero_lt_one.trans_le (delay_ge hh)
    rw [tau,← div_eq_mul_inv,div_le_one p]
    unfold delay
    linarith
  have f : 0 ≤ w/(1+h) := by positivity
  have z : (w/(1+h)) ^ tau h ≤ 1+w/(1+h) := by
    rcases le_total (w/(1+h)) 1 with a|a
    · exact (Real.rpow_le_one f a (tau_range hh).1.le).trans (le_add_of_nonneg_right f)
    refine le_trans (Real.rpow_le_rpow_of_exponent_le a (tau_range hh).2) ?_
    rw [Real.rpow_one]
    linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul e z (by positivity) (Real.exp_pos _).le)
  rw [← Real.mul_rpow (by positivity) f,mul_div_cancel₀ _ (by positivity : 1+h ≠ 0)]

theorem split_estimate {w g t : ℝ} (hw : 0 ≤ w) (hg : 0 ≤ g)
    (hp : 1 < p) (ht : t ∈ Ioc (0:ℝ) 1) :
    (g * w^(t/p)) * w^(1-t/p) = g*w ∧
    (g * w^(t/p)) ^ p = g^p * w^t := by
  have h : 0 < p := zero_lt_one.trans hp
  constructor
  · by_cases e : w=0
    · rw [e,Real.zero_rpow (by have := ht.1; positivity : t/p ≠ 0)]
      simp
    rw [mul_assoc,← Real.rpow_add (hw.lt_of_ne (Ne.symm e)),show t/p+(1-t/p)=1 by ring,Real.rpow_one]
  rw [Real.mul_rpow hg (by positivity),← Real.rpow_mul hw,div_mul_cancel₀ _ h.ne']

theorem K_power (hp : 1 < p) (hq : 0 < q) (hs : (s-n)*q = -(n:ℝ))
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (z : E) :
    (K s z ^ (1-t/p))^q = K (n*(t/p)) z := by
  have hp' : 0 < p := zero_lt_one.trans hp
  by_cases a : ‖z‖ ≤ 1
  · simp only [K,ite_eq_left a,← Real.rpow_mul (norm_nonneg _)]
    congr 1
    have e := congrArg (fun a => (1-t/p)*a) hs
    linarith only [e]
  have l : 0 < 1-t/p := sub_pos.mpr ((div_lt_one hp').mpr (ht.2.trans_lt hp))
  simp only [K,ite_eq_right a,Real.zero_rpow l.ne',Real.zero_rpow hq.ne']

theorem aux_mem {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f : Y → ℝ}
    (hp : 0 < p) (hf : Measurable f) (pos : ∀ x, 0 ≤ f x)
    (i : Integrable (fun y => f y ^ p) ν) : MemLp f (ENNReal.ofReal p) ν := by
  apply (integrable_norm_rpow_iff hf.aestronglyMeasurable
    (by simp [hp]) ENNReal.ofReal_ne_top).mp
  simp only [Real.norm_eq_abs,abs_of_nonneg (pos _),ENNReal.toReal_ofReal hp.le]
  exact i


variable [NeZero n] {f : Space n → ℝ}

def moment (s p : ℝ) (f : E → ℝ) (x : E) := ∫ y, f y ^ p * K s (x-y)

omit [NeZero n] in
theorem first_factor {x : E} (hp : 1 < p) (mf : Measurable f) (hf : ∀ y, 0 ≤ f y)
    (i : Integrable (fun y => f y^p)) (unit : (∫ y, f y^p) ≤ 1)
    (j : Integrable (fun y => f y^p * K s (x-y))) :
    let t := tau (moment s p f x)
    let F := fun y => f y * K s (x-y)^(t/p)
    MemLp F (ENNReal.ofReal p) volume ∧ (∫ y, (F y)^p) ≤ 2*Real.exp 1 := by
  let h := moment s p f x
  have hh : 0 ≤ h := integral_nonneg fun y => mul_nonneg
    (Real.rpow_nonneg (hf y) _) (K_pos _ _)
  have he : 0 < 1+h := by positivity
  let t := tau h
  let F := fun y => f y * K s (x-y)^(t/p)
  have mK : Measurable (fun y => K s (x-y)) := (K_meas n s).comp (measurable_const.sub measurable_id)
  have m : Measurable F := mf.mul (mK.pow_const _)
  have a (y : E) : 0 ≤ F y := mul_nonneg (hf _) (Real.rpow_nonneg (K_pos _ _) _)
  have b (y : E) : ‖(F y)^p‖ ≤ Real.exp 1 * (f y ^ p + (f y ^ p * K s (x-y)) / (1+h)) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (a _) _)]
    unfold F
    rw [(split_estimate (K_pos _ _) (hf _) hp (tau_range hh)).2]
    refine (mul_le_mul_of_nonneg_left (control hh (K_pos _ _))
      (Real.rpow_nonneg (hf y) p)).trans_eq ?_
    ring
  have hj := (i.add (j.div_const (1+h))).const_mul (Real.exp 1)
  have fi : Integrable (fun y => (F y)^p) :=
    hj.mono' (m.pow_const p).aestronglyMeasurable (ae_of_all _ b)
  refine ⟨aux_mem (zero_lt_one.trans hp) m a fi,?_⟩
  have z := integral_mono fi hj (fun y => (le_abs_self _).trans (b y))
  simp only [Pi.add_apply,integral_const_mul, integral_add i (j.div_const _),integral_div] at z
  refine z.trans ?_
  change Real.exp 1 * ((∫ y, f y^p) + h/(1+h)) ≤ _
  have c : h/(1+h) ≤ 1 := (div_le_one he).mpr (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add unit c) (Real.exp_pos 1).le]

theorem area_positive (n : ℕ) [NeZero n] : 0 < area n := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  exact mul_pos hn (NonLocalLib.Application.C10.Compact.omegaPos n)

def uniformK (n : ℕ) (p : ℝ) := area n * (p/n + 1)

theorem second_factor (hp : 1 < p) (hq : 0 < q) (hs : (s-n)*q = -(n:ℝ))
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (x : E) :
    let G := fun y => (K s (x-y))^(1-t/p)
    MemLp G (ENNReal.ofReal q) volume ∧ (∫ y, (G y)^q) ≤ uniformK n p / t := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hl := ht.1
  have hp' := zero_lt_one.trans hp
  have a : 0 < (n:ℝ)*(t/p) := by positivity
  have b : (n:ℝ)*(t/p) < n := mul_lt_of_lt_one_right hn
    ((div_lt_one hp').mpr (ht.2.trans_lt hp))
  have z := K_row a b x
  let G := fun y => (K s (x-y))^(1-t/p)
  have e : (fun y => (G y)^q) = fun y => K (n*(t/p)) (x-y) :=
    funext fun y => K_power hp hq hs ht _
  have mK : Measurable (fun y => K s (x-y)) := (K_meas n s).comp (measurable_const.sub measurable_id)
  constructor
  · exact aux_mem hq (mK.pow_const _) (fun _ => Real.rpow_nonneg (K_pos _ _) _)
      (e.symm ▸ z.1 : Integrable (fun y => (G y)^q))
  change (∫ y, (G y)^q) ≤ _
  rw [e]
  refine z.2.trans ?_
  unfold uniformK
  rw [div_eq_mul_inv (area n * _),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (area_positive n).le
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left ht.2 hn.le]

end NonLocalLib.Application.C9.Critical
