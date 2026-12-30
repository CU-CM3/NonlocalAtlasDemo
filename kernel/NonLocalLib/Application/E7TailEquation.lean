module

public import NonLocalLib.Application.E7TailSlope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · The original equation with an exactly compensated gradient term

Use the energy and mass bounds of Theorem 4.1 with the weak form of
(3.1). The pressure uses the Riesz potential with fixed constant D.
Introducing opposite gradient terms leaves the total flux unchanged.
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

variable {φ ψ : E → E → ℝ}

variable {R l : ℝ} {S : Set E}

variable {ρ₀ : E → ℝ} {ρseq Useq : ℕ → E → ℝ} {Zseq : ℕ → E → E}

variable {Wseq : ℕ → ℝ → E → ℝ} {Vseq : ℕ → ℝ → E → E}
    {radii : ℕ → ℝ} {I : Set ℝ}

variable {h₀ : E} {j m₀ : ℕ}

/-- Subtract exactly the new gradient term, so the total flux remains
the smoothed product in the equation with zero viscosity. -/
def offset (δ : ℝ) (n : ℕ) (U : ℝ → E → ℝ) (Zw : ℝ → E → E) (t : ℝ) (x : E) :=
  blend n (flowFlux U Zw) t x - δ • gradientAt n U t x

def feeShift (δ : ℝ) (n : ℕ) (U : ℝ → E → ℝ) (Zw : ℝ → E → E) :=
  defect (blend n U) (blend n Zw) (offset δ n U Zw)

omit [Nontrivial E] in
theorem offset_mix (δ : ℝ) (n : ℕ) (U : ℝ → E → ℝ) (Zw : ℝ → E → E) (t : ℝ) :
    mix δ 0 (gradientAt n U t) (blend n Zw t) (offset δ n U Zw t) =
      wash n (carried (U t) (Zw t)) := by
  ext x
  simp only [mix,offset,zero_smul,add_zero,add_sub_cancel,blend,flowFlux]

omit [Nontrivial E] in
theorem shift_meas (hu : Measurable (Function.uncurry U))
    (hz : Measurable (Function.uncurry Zw)) (δ : ℝ) (n : ℕ) :
    Measurable (feeShift δ n U Zw) :=
  (((blend_meas (f₀:=flowFlux U Zw) (hu.smul hz) n).sub
    (measurable_const.smul (gradient_meas hu n))).sub
    ((blend_meas hu n).smul (blend_meas hz n))).norm.pow_const 2

omit [Nontrivial E] in
theorem shift_point (U : ℝ → E → ℝ) (Zw : ℝ → E → E) (δ : ℝ) (n : ℕ) (p : ℝ × E) :
    feeShift δ n U Zw p ≤ 2 * costError U Zw n p + (2*δ^2) * gradientBill n U p := by
  let a := error (wash n (U p.1)) (wash n (Zw p.1))
    (wash n (carried (U p.1) (Zw p.1))) p.2
  let b := δ • gradientAt n U p.1 p.2
  have he : feeShift δ n U Zw p = ‖a-b‖^2 := by
    unfold feeShift defect a b error offset blend flowFlux
    rw [sub_right_comm]
  have hb : ‖b‖^2 = δ^2 * gradientBill n U p := by
    simp only [b,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,gradientBill]
  rw [he]
  change ‖a-b‖^2 ≤ 2*‖a‖^2+_
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2).trans
  linarith only [hb,sq_nonneg (‖a‖-‖b‖)]

omit [Nontrivial E] in
theorem shift_integral (hu : Data L M T U Zw) (n : ℕ) (δ : ℝ)
    (hg : Integrable (gradientBill n U) (strip T E)) :
    Integrable (feeShift δ n U Zw) (strip T E) ∧
    (∫ p, feeShift δ n U Zw p ∂strip T E) ≤
      2 * (∫ p, costError U Zw n p ∂strip T E) + (2*δ^2)*(∫ p, gradientBill n U p ∂strip T E) := by
  have hf := (hu.finite n).const_mul 2
  have hh := hg.const_mul (2*δ^2)
  have hi : Integrable (feeShift δ n U Zw) (strip T E) := by
    apply (hf.add hh).mono' (shift_meas hu.meas hu.speed δ n).aestronglyMeasurable
    exact Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (show 0 ≤ feeShift δ n U Zw p from sq_nonneg _)]
      exact shift_point ..
  refine ⟨hi,(integral_mono hi (hf.add hh) (shift_point U Zw δ n)).trans_eq ?_⟩
  simp only [Pi.add_apply,integral_add hf hh,integral_const_mul]

#print axioms offset_mix
#print axioms shift_meas
#print axioms shift_point
#print axioms shift_integral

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

variable {φ ψ : E → E → ℝ}

variable {R l : ℝ} {S : Set E}

variable {ρ₀ : E → ℝ} {ρseq Useq : ℕ → E → ℝ} {Zseq : ℕ → E → E}

variable {Wseq : ℕ → ℝ → E → ℝ} {Vseq : ℕ → ℝ → E → E}
    {radii : ℕ → ℝ} {I : Set ℝ}

variable {h₀ : E} {j m₀ : ℕ}

open E6Continue.Spectral

/-- The equation on one interval with the regularity in Theorem 4.1.
No approximation scheme or decay at positive times is part of these data. -/
structure EnergyPath (s D L T : ℝ) (U : ℝ → E → ℝ) (Zw : ℝ → E → E) : Prop where
  meas : Measurable (Function.uncurry U)
  slices : ∀ t ∈ Icc 0 T, Raw L (∫ x, U 0 x) (U t)
  half : ∃ w : ℝ → Waves E, HalfStrip s T U w
  speed : Measurable (Function.uncurry Zw)
  localSpeed : ∀ᵐ t ∂during T, LocallyIntegrable (Zw t)
  force : ∀ᵐ t ∂during T, WeakGradient (potentialAt (Dissipation.order E s) D (U t)) (Zw t)
  law : DistributionLaw U (flowFlux U Zw) T

structure Motion (s D L M T : ℝ) (U : ℝ → E → ℝ) (Zw : ℝ → E → E) : Prop where
  data : Data L M T U Zw
  jumps : JumpStrip (order E s) T U
  force : ∀ᵐ t ∂during T, WeakGradient (potentialAt (Dissipation.order E s) D (U t)) (Zw t)
  smooth : ∀ᵐ t ∂during T, Smoothed s (transportFactor E s D) (divergenceFactor E s D) (U t) (Zw t)
  law : DistributionLaw U (flowFlux U Zw) T

theorem EnergyPath.motion (h : EnergyPath s D L T U Zw)
    (hs : subcritical E s) (hD : 0 < D) (hM : 0 ≤ M) (hmass : (∫ x, U 0 x) ≤ M) :
    Motion s D L M T U Zw := by
  have hu : ∀ t ∈ Icc 0 T, Raw L M (U t) := fun t ht =>
    { h.slices t ht with mass := (h.slices t ht).mass.trans hmass }
  have hp : ∀ᵐ t ∂during T, Smoothed s (transportFactor E s D) (divergenceFactor E s D)
      (U t) (Zw t) := by
    filter_upwards [h.force,h.localSpeed,ae_restrict_mem (μ:=volume) measurableSet_Ioc]
      with t hf hz ht
    have ht' := hu t (Ioc_subset_Icc_self ht)
    exact smoothed_pressure hs ht'.int ht'.meas hf hz
      (h.speed.comp (measurable_const.prodMk measurable_id))
  obtain ⟨w,hw⟩ := h.half
  have hj := hw.jumps hs h.meas
  have hZ := strip_speed hs (factors_positive hs hD).1 hM hu hp hj h.localSpeed h.speed
  exact ⟨⟨h.meas,h.speed,hu,hZ.square,hZ.int⟩,hj,h.force,hp,h.law⟩

omit [Nontrivial E] in
theorem Motion.envelope (h : Motion s D L M T U Zw) (n : ℕ) :
    ∃ d : ℝ → ℝ, Integrable d (during T) ∧ ∀ᵐ t ∂during T, ∀ x,
      |rhythm n (flowFlux U Zw) t x| ≤ d t := by
  refine ⟨fun t => tipSize E n + 2*L^2*total Zw t,
    (integrable_const _).add (h.data.budget.const_mul _),?_⟩
  filter_upwards [h.data.square,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t hz ht
  have hu := h.data.raw _ (Ioc_subset_Icc_self ht)
  have hzero : MemLp (0 : E → E) 2 volume := MemLp.zero
  have he : (∫ z, ‖carried (U t) (Zw t) z‖^2) ≤ 2*L^2*(∫ z, ‖Zw t z‖^2) := by
    simpa [current,mix] using current_limit hu hzero hz le_rfl (0:ℝ)
  exact fun x => (pulse_le n x (hu.carried_two hz)).trans (add_le_add_right he _)

omit [Nontrivial E] in
theorem Motion.path (h : Motion s D L M T U Zw) (n : ℕ) :
    WeakPath L M T (blend n U) (rhythm n (flowFlux U Zw)) :=
  ⟨fun t hx => (h.data.raw t hx).average n,blend_meas h.data.meas n,
    rhythm_meas (h.data.meas.smul h.data.speed) n,h.envelope n,h.law.probe n⟩

theorem Motion.average (h : Motion s D L M T U Zw) (hs : subcritical E s) (n : ℕ) (δ : ℝ) :
    WeakFlow s (transportFactor E s D) (divergenceFactor E s D) L M δ 0 T (blend n U)
      (rhythm n (flowFlux U Zw)) (gradientAt n U) (blend n Zw) (offset δ n U Zw) := by
  refine ⟨h.path n,?_,?_⟩
  · filter_upwards [h.data.square,h.smooth,
      ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t hz hf ht
    have hu := h.data.raw t (Ioc_subset_Icc_self ht)
    have hj := (hu.carried_two hz).locallyIntegrable (by norm_num)
    have hc : Continuous (offset δ n U Zw t) :=
      (wash_cont n hj).sub (continuous_const.smul (washed_field hu.int n).grad)
    refine ⟨hu.average n,washed_field hu.int n,pulse_cont n hj,
      wash_cont n (hz.locallyIntegrable (by norm_num)),hc,?_,hf n⟩
    intro f G hg
    have hm : Measurable (carried (U t) (Zw t)) :=
      hu.meas.smul (h.data.speed.comp (measurable_const.prodMk measurable_id))
    simp_rw [offset_mix]
    exact pulse_pair hg hj hm n
  · obtain ⟨B,hB⟩ := (tip_probe (E:=E) 0).localG.exists_bound_of_continuous
      (tip_probe 0).grad
    have ha : 0 < order E s := by unfold order; linarith only [hs.2]
    exact (shift_integral h.data n δ (gradient_cost hB h.data ha h.jumps n).1).1

#print axioms EnergyPath.motion
#print axioms Motion.envelope
#print axioms Motion.path
#print axioms Motion.average

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ : ℝ}

def balanceWeight (a b : ℝ) := a / √(a+b)

theorem balance_pos (ha : a ∈ Ioc (0:ℝ) 1) (hb : 0 ≤ b) :
    balanceWeight a b ∈ Ioc (0:ℝ) 1 := by
  have h := ha.1
  refine ⟨by unfold balanceWeight; positivity,?_⟩
  apply (div_le_one (by positivity : 0 < √(a+b))).mpr
  exact (Real.le_sqrt h.le (by positivity)).mpr (by nlinarith only [h,ha.2,hb])

theorem balance_pay (ha : 0 < a) (hb : 0 ≤ b) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hf : w ≤ 2*q + 2*(balanceWeight a b)^2 * v)
    (hq : q ≤ C * a) (hv : v ≤ B/a*b) :
    3*(L / balanceWeight a b)*w ≤ (6*L*(C+B))*√(a+b) := by
  let g := √(a+b)
  have hg : 0 < g := by unfold g; positivity
  have hg' : g^2 = a+b := Real.sq_sqrt (by positivity)
  have hr : 0 < balanceWeight a b := div_pos ha hg
  have he := hf.trans (add_le_add (mul_le_mul_of_nonneg_left hq (by norm_num))
    (mul_le_mul_of_nonneg_left hv (by positivity)))
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 3*(L/balanceWeight a b))).trans
  calc
    _ = 6*L*C*g + 6*L*B*(b/g) := by
      unfold balanceWeight g
      field_simp
      ring
    _ ≤ 6*L*C*g + 6*L*B*g := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (div_le_iff₀ hg).mpr
      linarith only [hg',ha]
    _ = _ := by unfold g; ring

#print axioms balance_pos
#print axioms balance_pay

end NonLocalLib.Application.E7Fifth.Viscous
