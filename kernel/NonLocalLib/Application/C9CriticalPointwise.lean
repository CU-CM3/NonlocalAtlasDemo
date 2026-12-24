module

public import NonLocalLib.Application.C9CriticalSplit
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# C9 · Logarithmic control of the critical potential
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


variable [NeZero n] {f : Space n → ℝ}

def exponentialScale (n : ℕ) (p q : ℝ) :=
  (2*Real.exp 1)^(1/p) * uniformK n p ^ (1/q)

theorem scale_pos (hp : 1 < p) (n : ℕ) [NeZero n] (q : ℝ) :
    0 < exponentialScale n p q := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have a := area_positive n
  have b := zero_lt_one.trans hp
  unfold exponentialScale uniformK
  positivity

theorem pointwise {x : E} (hp : 1 < p) (hq : 0 < q) (conj : p.HolderConjugate q)
    (hs : (s-n)*q = -(n:ℝ)) (mf : Measurable f) (hf : ∀ y, 0 ≤ f y)
    (i : Integrable (fun y => f y^p)) (unit : (∫ y, f y^p) ≤ 1)
    (j : Integrable (fun y => f y^p * K s (x-y))) :
    (∫ y, f y * K s (x-y)) ≤ exponentialScale n p q * delay (moment s p f x) ^ (1/q) := by
  let h := moment s p f x
  have hh : 0 ≤ h := integral_nonneg fun y => mul_nonneg
    (Real.rpow_nonneg (hf y) _) (K_pos _ _)
  let t := tau h
  have ht : t ∈ Ioc (0:ℝ) 1 := tau_range hh
  let F := fun y => f y * K s (x-y)^(t/p)
  let G := fun y => K s (x-y)^(1-t/p)
  obtain ⟨a,b⟩ := first_factor hp mf hf i unit j
  obtain ⟨c,d⟩ := second_factor hp hq hs ht x
  have ef (y : E) : 0 ≤ F y := mul_nonneg (hf y) (Real.rpow_nonneg (K_pos _ _) _)
  have eg (y : E) : 0 ≤ G y := Real.rpow_nonneg (K_pos _ _) _
  have hp' := zero_lt_one.trans hp
  have z := integral_mul_le_Lp_mul_Lq_of_nonneg conj (ae_of_all _ ef) (ae_of_all _ eg) a c
  have m : (fun y => F y * G y) = (fun y => f y * K s (x-y)) :=
    funext fun y => (split_estimate (K_pos _ _) (hf _) hp ht).1
  rw [m] at z
  have bn : 0 ≤ ∫ y, F y ^ p := integral_nonneg (fun y => Real.rpow_nonneg (ef y) _)
  have dn : 0 ≤ ∫ y, G y ^ q := integral_nonneg (fun y => Real.rpow_nonneg (eg y) _)
  refine z.trans ((mul_le_mul (Real.rpow_le_rpow bn b (by positivity : 0 ≤ 1/p))
    (Real.rpow_le_rpow dn d (by positivity : 0 ≤ 1/q))
    (by positivity) (by positivity)).trans_eq ?_)
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hU : 0 ≤ uniformK n p := by
    have := area_positive n
    unfold uniformK
    positivity
  have hl := zero_lt_one.trans_le (delay_ge hh)
  simp only [exponentialScale,t,tau,h,div_inv_eq_mul,Real.mul_rpow hU hl.le,mul_assoc]


omit [NeZero n] in

theorem moment_nonneg (hf : ∀ y, 0 ≤ f y) (x : E) :
    0 ≤ moment s p f x := integral_nonneg fun y => mul_nonneg
      (Real.rpow_nonneg (hf y) _) (K_pos _ _)


theorem moment_bound (hs : 0 < s) (hn : s < n)
    (mf : Measurable f) (hf : ∀ y, 0 ≤ f y)
    (i : Integrable (fun y => f y^p)) (unit : (∫ y, f y^p) ≤ 1) :
    (∀ᵐ x : E, Integrable (fun y => f y^p * K s (x-y))) ∧
    Integrable (moment s p f) ∧ (∫ x, moment s p f x) ≤ area n * (1/s + 1) := by
  let J := fun (z : E × E) => f z.2^p * K s (z.1-z.2)
  have jm : Measurable J := ((mf.comp measurable_snd).pow_const p).mul
    ((K_meas n s).comp (measurable_fst.sub measurable_snd))
  have jp (x y : E) : 0 ≤ J (x,y) := mul_nonneg (Real.rpow_nonneg (hf y) _) (K_pos _ _)
  have row (y : E) : (fun x => J (x,y)) = fun x => f y^p * K s (y-x) := by
    funext x
    simp only [J]
    rw [← K_neg s (x-y),neg_sub]
  let b := ∫ z : E, K s z
  have eq (y : E) : (∫ x, J (x,y)) = f y^p*b := by
    rw [row,integral_const_mul,integral_sub_left_eq_self]
  have ji : Integrable J (volume.prod volume) := by
    refine (integrable_prod_iff' jm.aestronglyMeasurable).mpr ⟨ae_of_all _ ?_,?_⟩
    · intro y
      rw [row]
      exact (K_row hs hn y).1.const_mul _
    simp only [Real.norm_eq_abs, abs_of_nonneg (jp _ _), eq]
    exact i.mul_const b
  refine ⟨ji.prod_right_ae,ji.integral_prod_left,?_⟩
  have b0 : 0 ≤ b := integral_nonneg fun z => K_pos _ z
  have bu := (K_row hs hn (0:E)).2
  rw [integral_sub_left_eq_self] at bu
  change (∫ x : E, ∫ y : E, J (x,y)) ≤ _
  rw [integral_integral_swap (f:=fun x y => J (x,y)) ji]
  simp only [eq,integral_mul_const]
  exact (mul_le_of_le_one_left b0 unit).trans bu

end NonLocalLib.Application.C9.Critical
