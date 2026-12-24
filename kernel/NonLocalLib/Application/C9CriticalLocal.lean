module

public import NonLocalLib.Application.C9CriticalPointwise
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# C9 · Exponential integrability for a normalized local source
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


variable [NeZero n] {f u : Space n → ℝ} {Ω : Set (Space n)} {M : ℝ}

def allowance (n : ℕ) (s : ℝ) (Ω : Set (Space n)) :=
  Real.exp 1 * (volume.real Ω + area n * (1/s + 1))

-- claim: C9-t1-10@2
/-- Localized critical estimate. The reconstruction is a hypothesis on
the field and the source, not an exponential-integrability assumption.
The tail is bounded by the supplied constant B. -/
theorem localized {B : ℝ} (hb : 0 ≤ B) (hp : 1 < p) (hq : 0 < q) (conj : p.HolderConjugate q)
    (hs : 0 < s) (hn : s < n) (he : (s-n)*q = -(n:ℝ))
    (mf : Measurable f) (hf : ∀ y, 0 ≤ f y)
    (i : Integrable (fun y => f y^p)) (unit : (∫ y, f y^p) ≤ 1)
    (mu : Measurable u) (hM : 0 < M) (hΩ : volume Ω ≠ ⊤)
    (loc : ∀ᵐ x ∂volume.restrict Ω, |u x| ≤ M * (B + ∫ y, f y * K s (x-y))) :
    IntegrableOn (critical q (M * (B + exponentialScale n p q)) u) Ω ∧
    (∫ x in Ω, critical q (M * (B + exponentialScale n p q)) u x) ≤ allowance n s Ω := by
  let A := B + exponentialScale n p q
  have ha : 0 < A := add_pos_of_nonneg_of_pos hb (scale_pos hp n q)
  let g := critical q (M*A) u
  have mg : Measurable g := by
    unfold g critical
    simp only [← Real.norm_eq_abs]
    fun_prop
  obtain ⟨ja,mi,mb⟩ := moment_bound hs hn mf hf i unit
  let w := moment s p f
  have wp (x : E) : 0 ≤ w x := moment_nonneg hf x
  have mw : IntegrableOn w Ω := mi.integrableOn
  have one : IntegrableOn (fun _ : E => (1:ℝ)) Ω := integrableOn_const hΩ
  have major := (one.add mw).const_mul (Real.exp 1)
  have bound : ∀ᵐ x ∂volume.restrict Ω, ‖g x‖ ≤ Real.exp 1 * (1+w x) := by
    filter_upwards [loc,ae_restrict_of_ae ja] with x hx j
    have z := pointwise hp hq conj he mf hf i unit j
    have d : |u x|/(M*A) ≤ delay (w x) ^ (1/q) := by
      rw [div_le_iff₀ (by positivity),mul_comm _ (M*A),mul_assoc]
      refine hx.trans (mul_le_mul_of_nonneg_left ?_ hM.le)
      unfold A
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right hb (Real.one_le_rpow (delay_ge (wp x))
        (by positivity))) z
    have z' := Real.rpow_le_rpow (by positivity) d hq.le
    have hh := wp x
    have l := zero_lt_one.trans_le (delay_ge hh)
    rw [← Real.rpow_mul l.le,one_div, inv_mul_cancel₀ hq.ne',Real.rpow_one] at z'
    unfold g critical
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    refine (Real.exp_le_exp.mpr z').trans_eq ?_
    rw [delay,Real.exp_add,Real.exp_log (by positivity)]
  have ig : IntegrableOn g Ω := major.mono' mg.aestronglyMeasurable bound
  refine ⟨ig, (integral_mono_ae ig major (bound.mono fun x hx =>
    (le_abs_self _).trans hx)).trans ?_⟩
  simp only [Pi.add_apply,integral_const_mul,integral_add one mw,setIntegral_const,
    smul_eq_mul,mul_one,allowance]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    ((setIntegral_le_integral mi (ae_of_all _ wp)).trans mb) _) (Real.exp_pos 1).le

#print axioms localized

end NonLocalLib.Application.C9.Critical
