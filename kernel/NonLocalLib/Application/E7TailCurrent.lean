module

public import NonLocalLib.Application.E7TailTransfer
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · The time law for a smoothed density
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

def current (δ μ : ℝ) (u : E → ℝ) (G Z : E → E) :=
  mix δ μ G Z (carried u Z)

def rhythm (n : ℕ) (V : ℝ → E → E) (t : ℝ) := pulse n (V t)

omit [Nontrivial E] in
theorem current_two (hu : Raw L M u) (hg : MemLp G 2 volume) (hz : MemLp Z 2 volume)
    (δ μ : ℝ) : MemLp (current δ μ u G Z) 2 volume :=
  ((hg.const_smul δ).add (hu.carried_two hz)).add (hz.const_smul μ)

/-- Only the regularizations of the original pressure will be tested.
No pointwise kernel identity is required of the unaveraged solution. -/
def Smoothed (s c k : ℝ) (u : E → ℝ) (Z : E → E) :=
  ∀ n, Pressure s c k (wash n u) (wash n Z)

#print axioms current_two

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {T : ℝ} {f g : ℝ → ℝ}

theorem integrated_time (hT : 0 ≤ T) (hg : Integrable g (during T))
    (he : ∀ t ∈ Icc 0 T, f t - f 0 = ∫ x in Ioc (0:ℝ) t, g x) :
    AbsolutelyContinuousOnInterval f 0 T ∧
      ∀ᵐ t ∂during T, HasDerivAt f (g t) t := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (f:=g) hT).mpr hg
  have h₀ : (0:ℝ) ∈ uIcc 0 T := left_mem_uIcc
  let P := fun t => (∫ x in (0:ℝ)..t, g x) + f 0
  have hp : EqOn P f (Icc 0 T) := by
    intro t ht
    unfold P
    rw [intervalIntegral.integral_of_le ht.1,← he t ht,sub_add_cancel]
  have hc : AbsolutelyContinuousOnInterval (fun _ => f 0) 0 T :=
    ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const
  refine ⟨((hi.absolutelyContinuousOnInterval_intervalIntegral h₀).add hc).congr ?_,?_⟩
  · rw [uIcc_of_le hT]; exact hp
  have ha : ∀ᵐ t ∂during T, t ≠ T := ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [ha,ae_restrict_of_ae hi.ae_hasDerivAt_integral,
    ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht hd hs
  have h₁ := hs.1
  have h₂ := lt_of_le_of_ne hs.2 ht
  have hx := (hd (by rw [uIcc_of_le hT]; exact ⟨h₁.le,hs.2⟩) _ h₀).add_const (f 0)
  exact hx.congr_of_eventuallyEq
    (Eventually.mono (Icc_mem_nhds h₁ h₂) fun z hz => (hp hz).symm)

#print axioms integrated_time

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

def tipSize (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (n : ℕ) :=
  ∫ x : E, ‖tip n x‖^2

omit [Nontrivial E] in
theorem pulse_le (n : ℕ) (x : E) (hv : MemLp V 2 volume) :
    |pulse n V x| ≤ tipSize E n + ∫ z, ‖V z‖^2 := by
  have ht := tip_probe (E:=E) n
  have h₀ : Integrable (fun x : E => ‖tip n x‖^2) :=
    (ht.grad.norm.pow 2).integrable_of_hasCompactSupport
      (limited ht.localG (by intro x hx; simp [hx]))
  have hv' := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  unfold pulse
  apply abs_integral_le_integral_abs.trans
  apply le_trans (integral_mono (pulse_int n (hv.locallyIntegrable (by norm_num)) x).abs
    ((h₀.comp_sub_left x).add hv') ?_)
  · simp only [Pi.add_apply]
    rw [integral_add (h₀.comp_sub_left x) hv',
      integral_sub_left_eq_self (fun z : E => ‖tip n z‖^2) volume x,tipSize]
  intro z
  simp only [Pi.add_apply]
  apply (abs_real_inner_le_norm _ _).trans
  nlinarith only [sq_nonneg (‖tip n (x-z)‖-‖V z‖),
    mul_nonneg (norm_nonneg (tip n (x-z))) (norm_nonneg (V z))]

omit [Nontrivial E] in
theorem current_limit (hu : Raw L M u) (hg : MemLp G 2 volume)
    (hz : MemLp Z 2 volume) (hm : 0 ≤ μ) (δ : ℝ) :
    (∫ z, ‖current δ μ u G Z z‖^2) ≤
      2*δ^2 * (∫ z, ‖G z‖^2) + 2*(L+μ)^2 * (∫ z, ‖Z z‖^2) := by
  have hv := current_two hu hg hz δ μ
  have hi := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have h₁ := ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg).const_mul
    (2*δ^2)
  have h₂ := ((memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mp hz).const_mul
    (2*(L+μ)^2)
  rw [← integral_const_mul,← integral_const_mul,← integral_add h₁ h₂]
  apply integral_mono_ae hi (h₁.add h₂)
  filter_upwards [hu.bounds] with z h
  have hn := add_nonneg h.1 hm
  have hv' : current δ μ u G Z z = δ • G z + (u z + μ) • Z z := by
    simp [current,mix,carried,add_smul,add_assoc]
  simp only [Pi.add_apply,hv']
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hn,Real.norm_eq_abs]
  have hp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn
    (add_le_add_left h.2 μ) 2) (sq_nonneg ‖Z z‖)
  linarith only [hp,sq_nonneg (|δ| * ‖G z‖-(u z+μ)*‖Z z‖),
    congrArg (fun r => r * ‖G z‖^2) (sq_abs δ)]

#print axioms pulse_le
#print axioms current_limit

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

/-- Finiteness on the time strip is deliberately not uniform in δ or μ. -/
structure Squares (T : ℝ) (V : ℝ → E → E) : Prop where
  meas : Measurable (Function.uncurry V)
  square : ∀ᵐ t ∂during T, MemLp (V t) 2 volume
  int : Integrable (total V) (during T)

omit [Nontrivial E] in
theorem rhythm_meas (hz : Measurable (Function.uncurry Zw)) (n : ℕ) :
    Measurable (Function.uncurry (rhythm n Zw)) := by
  have ht := (tip_probe (E:=E) n).grad.measurable
  have hh : Measurable (fun p : (ℝ × E) × E => ⟪tip n (p.1.2-p.2),Zw p.1.1 p.2⟫) :=
    (continuous_fst.inner continuous_snd).measurable.comp
      ((ht.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)).prodMk
        (hz.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

#print axioms rhythm_meas

end NonLocalLib.Application.E7Fifth.Viscous
