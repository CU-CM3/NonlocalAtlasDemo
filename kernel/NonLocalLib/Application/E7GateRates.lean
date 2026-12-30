module

public import NonLocalLib.Application.E7FifthFrontCost
public import NonLocalLib.Application.E7GateTransfer
public import NonLocalLib.Application.E7TailSpatial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Long-range estimates and speeds in the two regimes
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

omit [Nontrivial E] in
theorem long_toll (hu : Slice L M u) (hL : 0 < L) (hη : 0 < η)
    (hc : 0 < c) (hk : 0 < k) (B : ℝ) (hρ : 0 < ρ) (he : ‖e‖ ≤ ρ)
    (hy : 1 ≤ ‖ρ • y‖) (α : ℝ) :
    toll α c k L η B e u y ≤
      ρ^α*(k+c)*‖ρ • y‖^(1-α) * massPair (amountAt L B η e u) u y := by
  have h' : 1 ≤ ρ*‖y‖ := by rwa [norm_smul_of_nonneg hρ.le] at hy
  have hf : ∀ x, 0 ≤ amountAt L B η e u x := fun x => (amount_mem hu hL hη.le B e x).1
  have hb := lift_int hu hf (amount_int hu hL hη B e) y
  have h : (∫ x, fluxPair c k L η B e u y x) ≤
      (k+c)*(ρ*‖y‖)*massPair (amountAt L B η e u) u y := by
    rw [massPair,← integral_const_mul]
    refine integral_mono (fluxPair_int hu hL hη B e c k y) (hb.const_mul _) ?_
    intro x
    dsimp only [fluxPair,liftPair,amountAt,billAt]
    rw [← mul_assoc ((k+c)*(ρ*‖y‖))]
    exact far_turn hc hk hL hη.le (hu.bounds x) rfl h' (plane_dir he y)
      (hu.bounds _).1 (hu.bounds _).1
  refine (mul_le_mul_of_nonneg_left h (rad_nn α y)).trans_eq ?_
  rw [radial_scale hρ,← norm_smul_of_nonneg hρ.le,sub_eq_add_neg (1:ℝ) α,
    Real.rpow_add (zero_lt_one.trans_le hy),Real.rpow_one]
  unfold radial
  ring

omit [Nontrivial E] in
theorem low_toll (hu : Slice L M u) (hL : 0 < L) (hη : 0 < η)
    (hc : 0 < c) (hk : 0 < k) (B : ℝ) (hρ : 0 < ρ) (he : ‖e‖ ≤ ρ)
    (α : ℝ) (y : E) :
    toll α c k L η B e u y ≤
      ρ^α*(∫ x, amountAt L B η e u x)*pairNumber c k*L*
        (gain 2 α (ρ • y) + gain 1 (α-1) (ρ • y)) := by
  have hf : ∀ x, 0 ≤ amountAt L B η e u x := fun x => (amount_mem hu hL hη.le B e x).1
  have hw : 0 ≤ ∫ x, amountAt L B η e u x := integral_nonneg hf
  have hp := pairNumber_pos hc hk
  rw [mul_add]
  rcases le_total ‖ρ • y‖ 1 with hy|hy
  · exact le_add_of_le_of_nonneg (short_toll hu hL hη hc hk B hρ he hy _)
      (mul_nonneg (by positivity) (gain_pos _ _ _))
  apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (gain_pos _ _ _))
  apply (long_toll hu hL hη hc hk B hρ he hy α).trans
  rw [gain,min_eq_right hy,Real.one_rpow,mul_one,radial,neg_sub]
  have ht := height_bound hu hf (amount_int hu hL hη B e) y
  linarith only [mul_le_mul_of_nonneg_left ht
      (show 0 ≤ ρ^α*(k+c)*‖ρ • y‖^(1-α) by positivity),
    mul_le_mul_of_nonneg_right (pairNumber_both hc hk).2
      (show 0 ≤ ρ^α*(∫ x, amountAt L B η e u x)*L*‖ρ • y‖^(1-α) by positivity)]

omit [Nontrivial E] in
theorem high_toll (hu : Slice L M u) (hL : 0 < L) (hη : 0 < η)
    (hc : 0 < c) (hk : 0 < k) (B : ℝ) (hρ : 0 < ρ) (he : ‖e‖ ≤ ρ)
    (hα : 1 ≤ α) (y : E) :
    toll α c k L η B e u y ≤
      ρ^α*(∫ x, amountAt L B η e u x)*pairNumber c k*L*gain 2 α (ρ • y) +
        ρ^α*(k+c)*massPair (amountAt L B η e u) u y := by
  have hf : ∀ x, 0 ≤ amountAt L B η e u x := fun x => (amount_mem hu hL hη.le B e x).1
  have hw : 0 ≤ ∫ x, amountAt L B η e u x := integral_nonneg hf
  have hp := pairNumber_pos hc hk
  have hm : 0 ≤ massPair (amountAt L B η e u) u y := integral_nonneg (lift_nonneg hu hf y)
  rcases le_total ‖ρ • y‖ 1 with hy|hy
  · exact le_add_of_le_of_nonneg (short_toll hu hL hη hc hk B hρ he hy _) (by positivity)
  apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (gain_pos _ _ _))
  apply (long_toll hu hL hη hc hk B hρ he hy α).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hy (sub_nonpos.mpr hα))) hm

#print axioms long_toll
#print axioms low_toll
#print axioms high_toll

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

structure Budget (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (s c k L M ρ C : ℝ) : Prop where
  pos : 0 < C
  pay : ∀ {u : E → ℝ} {e : E} {η B P : ℝ}, Slice L M u → 0 < η → ‖e‖ ≤ ρ →
    InLimit (toll (order E s) c k L η B e u) P →
    P ≤ C * ∫ x, amountAt L B η e u x

def lowConstant (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (s c k : ℝ) :=
  pairNumber c k * (∫ z : E, gain 2 (order E s) z + gain 1 (order E s-1) z)

def highConstant (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (s c k L M ρ : ℝ) :=
  ρ^(2-2*s)*pairNumber c k*L*(∫ z : E, gain 2 (order E s) z) +
    ρ^(order E s)*(k+c)*(2*M)

omit [Nontrivial E] in
theorem fee_compare {f g : E → ℝ} (hh : InLimit f P)
    (hg : Integrable g) (hn : ∀ x, 0 ≤ g x) (he : ∀ x, f x ≤ g x) :
    P ≤ ∫ x, g x := by
  apply le_of_tendsto' hh.2
  intro n
  exact (integral_mono (hh.1 n) hg.integrableOn he).trans
    (setIntegral_le_integral hg (Eventually.of_forall hn))

theorem low_rate (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hs : s ∈ Ioo (0:ℝ) (1/2)) (hc : 0 < c) (hk : 0 < k)
    (hL : 0 < L) (M : ℝ) (hρ : 0 < ρ) :
    Budget E s c k L M ρ (ρ^(2-2*s)*(|lowConstant E s c k|+1)*L) := by
  refine ⟨by positivity,?_⟩
  intro u e η B P hu hη he hp
  let α := order E s
  have hα : (finrank ℝ E:ℝ) < α-1 := by unfold α order; linarith [hs.2]
  have hα' : α < (finrank ℝ E:ℝ)+2 := by unfold α order; linarith [hs.1]
  have h₁ : Integrable (gain 2 α : E → ℝ) := gain_int volume (by linarith only [hα]) hα'
  have h₂ : Integrable (gain 1 (α-1) : E → ℝ) := gain_int volume hα (by linarith only [hα'])
  let F := fun z : E => gain 2 α z + gain 1 (α-1) z
  have hF : Integrable F := h₁.add h₂
  let W := ∫ x, amountAt L B η e u x
  have hw : 0 ≤ W := integral_nonneg (fun x => (amount_mem hu hL hη.le B e x).1)
  have ht := pairNumber_pos hc hk
  have hi := (hF.comp_smul hρ.ne').const_mul (ρ^α*W*pairNumber c k*L)
  have h := fee_compare hp hi (fun _ => mul_nonneg (by positivity)
    (add_nonneg (gain_pos _ _ _) (gain_pos _ _ _))) (low_toll hu hL hη hc hk B hρ he α)
  apply h.trans
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume F ρ (hR:=hρ.le),
    smul_eq_mul,← order_cancel E hρ s]
  have hl : lowConstant E s c k ≤ |lowConstant E s c k|+1 :=
    (le_abs_self _).trans (le_add_of_nonneg_right one_pos.le)
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ ρ^(order E s)*(ρ^finrank ℝ E)⁻¹)) hL.le) hw)
  unfold lowConstant F W α
  exact le_of_eq (by ring)

#print axioms fee_compare
#print axioms low_rate

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

theorem high_rate (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hs : s ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hk : 0 < k)
    (hL : 0 < L) (M : ℝ) (hρ : 0 < ρ) :
    Budget E s c k L M ρ (|highConstant E s c k L M ρ|+1) := by
  refine ⟨by positivity,?_⟩
  intro u e η B P hu hη he hp
  let α := order E s
  have hα : (finrank ℝ E:ℝ) < α := by unfold α order; linarith [hs.2]
  have hα' : α < (finrank ℝ E:ℝ)+2 := by unfold α order; linarith [hs.1]
  have hdim : 1 ≤ (finrank ℝ E:ℝ) := by exact_mod_cast finrank_pos (R:=ℝ) (M:=E)
  let f := amountAt L B η e u
  have hn : ∀ x, 0 ≤ f x := fun x => (amount_mem hu hL hη.le B e x).1
  have hf : Continuous f := (bill_cont hu.cont L B e).mul ((gap_cont hu.cont L B η e).pow 2)
  obtain ⟨hi,hv⟩ := total_mass hu hn hf (amount_int hu hL hη B e)
  let W := ∫ x, f x
  have hw : 0 ≤ W := integral_nonneg hn
  have h₁ := ((gain_int volume hα hα' : Integrable (gain 2 α : E → ℝ)).comp_smul
    hρ.ne').const_mul (ρ^α*W*pairNumber c k*L)
  have h₂ := hi.const_mul (ρ^α*(k+c))
  have ht := pairNumber_pos hc hk
  have hnn : ∀ y, 0 ≤ massPair f u y := fun y => integral_nonneg (lift_nonneg hu hn y)
  have h := fee_compare hp (h₁.add h₂) (fun y => add_nonneg
    (mul_nonneg (by positivity) (gain_pos _ _ _)) (mul_nonneg (by positivity) (hnn y)))
    (high_toll hu hL hη hc hk B hρ he (hdim.trans hα.le))
  apply h.trans
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (gain 2 α) ρ (hR:=hρ.le),smul_eq_mul]
  have hl : highConstant E s c k L M ρ ≤ |highConstant E s c k L M ρ|+1 :=
    (le_abs_self _).trans (le_add_of_nonneg_right one_pos.le)
  apply le_trans _ (mul_le_mul_of_nonneg_right hl hw)
  rw [highConstant,← order_cancel E hρ s]
  have hz := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ ρ^α*(k+c))
  unfold α W
  unfold α at hz
  linarith only [hz]

#print axioms high_rate

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
