module

public import NonLocalLib.Application.C9CriticalPointwise
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# C9 · Control of the whole-space tail by source mass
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


variable {f u : Space n → ℝ} {Ω : Set (Space n)} {M B : ℝ}

theorem tail (hp : 1 < p) (hn : s < n) (mf : Measurable f) (hf : ∀ y, 0 ≤ f y)
    (l : Integrable f) (mass : (∫ y, f y) ≤ B) {x : E}
    (k : Integrable (fun y => K s (x-y)))
    (j : Integrable (fun y => f y^p * K s (x-y))) :
    Integrable (fun y => f y * ‖x-y‖ ^ (s - n)) ∧
      (∫ y, f y * ‖x-y‖ ^ (s - n)) ≤ B + ∫ y, f y * K s (x-y) := by
  have a (y : E) : ‖f y * K s (x-y)‖ ≤ K s (x-y) + f y^p*K s (x-y) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hf y) (K_pos _ _))]
    have h : f y ≤ 1 + f y^p := by
      rcases le_total (f y) 1 with e|e
      · exact e.trans (le_add_of_nonneg_right (Real.rpow_nonneg (hf y) _))
      have v := Real.rpow_le_rpow_of_exponent_le e hp.le
      rw [Real.rpow_one] at v
      linarith
    simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right h (K_pos s (x-y))
  have mk : Measurable (fun y => K s (x-y)) :=
    (K_meas n s).comp (measurable_const.sub measurable_id)
  have i : Integrable (fun y => f y * K s (x-y)) :=
    (k.add j).mono' (mf.mul mk).aestronglyMeasurable (ae_of_all _ a)
  have b (y : E) : ‖f y * ‖x-y‖ ^ (s-n)‖ ≤ f y + f y*K s (x-y) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hf y) (Real.rpow_nonneg (norm_nonneg _) _))]
    by_cases h : ‖x-y‖ ≤ 1
    · simp only [K,ite_eq_left h]
      exact le_add_of_nonneg_left (hf y)
    simp only [K,ite_eq_right h,mul_zero,add_zero]
    exact mul_le_of_le_one_right (hf y)
      (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge h) (sub_nonpos.mpr hn.le))
  have d : Integrable (fun y => f y * ‖x-y‖ ^ (s-n)) :=
    (l.add i).mono' (by fun_prop) (ae_of_all _ b)
  refine ⟨d,(integral_mono d (l.add i) (fun y => (le_abs_self _).trans (b y))).trans ?_⟩
  simp only [Pi.add_apply,integral_add l i]
  exact add_le_add_left mass _

variable [NeZero n] {g : Space n → ℝ} {C : ℝ}

theorem represented (hs : 0 < s) (hn : s < n) (hp : 1 < p)
    (mg : Measurable g) (l : Integrable (fun y => |g y|)) (mass : (∫ y, |g y|) ≤ B)
    (i : Integrable (fun y => |g y|^p)) (unit : (∫ y, |g y|^p) ≤ 1)
    (c : |C| ≤ M) (rep : u =ᵐ[volume.restrict Ω] scaledPotential s C g) :
    ∀ᵐ x ∂volume.restrict Ω, |u x| ≤ M * (B + ∫ y, |g y| * K s (x-y)) := by
  have m : Measurable (fun y => |g y|) := by simpa only [Real.norm_eq_abs] using mg.norm
  obtain ⟨ja,_,_⟩ := moment_bound hs hn m (fun y => abs_nonneg _) i unit
  filter_upwards [rep,ae_restrict_of_ae ja] with x hx j
  obtain ⟨_,b⟩ := tail hp hn m (fun y => abs_nonneg _) l mass (K_row hs hn x).1 j
  rw [hx,scaledPotential, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have e (y : E) : ‖C * ‖x-y‖^(s-n) * g y‖ = |C| * (|g y| * ‖x-y‖^(s-n)) := by
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    ring
  simp only [e,integral_const_mul]
  exact mul_le_mul c b (integral_nonneg fun y => mul_nonneg (abs_nonneg _)
    (Real.rpow_nonneg (norm_nonneg _) _)) ((abs_nonneg _).trans c)

end NonLocalLib.Application.C9.Critical
