module

public import NonLocalLib.Application.N3EnergyShort
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Finite energy of the translated comparison tests

At short displacements the translated differences are
estimated by the original energy. At long displacements
the square-integrable test has uniformly bounded shifts,
absorbed using the finite second moment.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel
open Module

local notation "μ" => volume.restrict J
local notation "L" => Ico (0 : ℝ) 1

variable {x R h b s ε M B δ : ℝ} {k v η z : ℝ → ℝ}

theorem shift_short (a : Setup v x R ε B M) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hv : Square v) (hb : |b| ≤ R) (hh : |h| ≤ R) (hs : |s| ≤ R) :
    shift (body δ) (move b (probe v x ε B h)) s ≤
      3*(2*shift (body δ) v s + shift (body δ) (restrictBody δ (penalty x ε B)) s) := by
  let z := restrictBody δ (penalty x ε B)
  let H (y : ℝ) := increment (body δ) v s y ^ 2
  let D (y : ℝ) := increment (body δ) z s y ^ 2
  have i : Integrable H := hv.integrable (body_meas δ) s
  have j : Integrable D := (penalty_regular a.toWindow hd.2 ε B).square.integrable (body_meas δ) s
  have l : Integrable (fun y => H (y-b+h)) := (i.comp_add_right h).comp_sub_right b
  have m : Integrable (fun y => H (y-b+h)+H (y-b)) := l.add (i.comp_sub_right b)
  have I : Integrable (fun y => H (y-b+h)+H (y-b)+D (y-b)) := m.add (j.comp_sub_right b)
  apply (integral_mono ((a.square hv.measurable hb h).integrable (body_meas δ) s)
    (I.const_mul 3) (increment_penalty a.toWindow hd.1 (a.support h) hs hh b)).trans_eq
  rw [integral_const_mul,integral_add m (j.comp_sub_right b),integral_add l (i.comp_sub_right b),
    integral_sub_right_eq_self (fun y => H (y+h)),integral_add_right_eq_self,
    integral_sub_right_eq_self,integral_sub_right_eq_self,two_mul]
  rfl

theorem energy_control (p : Profile ℝ k) (hd : 0 < δ)
    (hv : EnergyField δ k v) (hz : EnergyField δ k z)
    (he : Square η) (hR : 0 < R)
    (le : ∀ s, |s| ≤ R → shift (body δ) η s ≤
      3*(2*shift (body δ) v s + shift (body δ) z s)) :
    FiniteEnergy (body δ) η k δ := by
  let C := 4*mass η/R^2
  have mc : 0 ≤ mass η := integral_nonneg (fun _ => sq_nonneg _)
  have hc : 0 ≤ C := by unfold C;positivity
  have a (s : ℝ) : shift (body δ) η s ≤
      3*(2*shift (body δ) v s + shift (body δ) z s) + C*s^2 := by
    rcases le_or_gt |s| R with h|h
    · exact (le _ h).trans (le_add_of_nonneg_right (by positivity))
    have e := pow_le_pow_left₀ hR.le h.le 2
    rw [sq_abs] at e
    have d := mul_le_mul_of_nonneg_left e hc
    rw [show C*R^2 = 4*mass η from div_mul_cancel₀ _ (sq_pos_of_pos hR).ne'] at d
    refine ((shift_bound he (body_meas δ) s).trans d).trans (le_add_of_nonneg_left ?_)
    have h₁ := shift_nonneg (body δ) v s
    have h₂ := shift_nonneg (body δ) z s
    positivity
  have i := hv.finite
  have j := hz.finite
  unfold FiniteEnergy at i j ⊢
  simp only [finrank_self,Real.norm_eq_abs] at i j ⊢
  have m := (Neumann.weight_meas p δ).mul (he.meas_shift (body_meas δ))
  apply ((((i.const_mul 2).add j).const_mul 3).add
    ((Neumann.finite_moment p hd).const_mul C)).mono' m.aestronglyMeasurable
  filter_upwards with s
  change ‖ReflectedLoad.weight k δ s * shift (body δ) η s‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (Neumann.weight_nonneg p hd s) (shift_nonneg _ _ _))]
  apply (mul_le_mul_of_nonneg_left (a s) (Neumann.weight_nonneg p hd s)).trans_eq
  simp only [Pi.add_apply,ReflectedLoad.moment,ReflectedLoad.weight]
  ring

theorem Setup.admissible (a : Setup v x R ε B M)
    (p : Profile ℝ k) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hv : EnergyField δ k v) (hb : |b| ≤ R) (hh : |h| ≤ R) :
    ZeroTest δ k (move b (probe v x ε B h)) := by
  have z := penalty_regular a.toWindow hd.2 ε B
  have he := a.square hv.square.measurable hb h
  have i := energy_control p hd.1 hv ⟨z.square,z.finite p hd.1⟩ he a.radius
    (fun _ hs => shift_short a hd hv.square hb hh hs)
  exact ⟨⟨he,i⟩,a.toWindow.outside ((a.support h).move hb)⟩

#print axioms Setup.admissible

end NonLocalLib.Application.N3.Mixed
