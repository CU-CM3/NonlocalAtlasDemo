module

public import NonLocalLib.Application.E6DecayEndpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Continuity of the Fourier normalizing factor and signed pressures

The order is allowed to move in the entire open interval (0, 2).
A converging sequence belongs to a common compact subinterval.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Spectral
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r : ℝ} {φ ψ : E → ℝ} {ξ z : E}

variable [Nontrivial E]

open E6TimePairing
variable {hσ : σ ∈ Ioo (0:ℝ) 2} {m a b : ℝ} {W : Sobolev E hσ}
    {P Q : Energy (bond E σ)} {w : E → ℝ}
    {f : Lp ℝ 1 (volume : Measure E)} {U : ℝ≥0 → Lp ℝ 1 (volume : Measure E)}

variable {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}
    {g : State E} {V : ℝ≥0 → State E}

open E6Dissipation E6Coercivity E6EulerSpatial
variable {h p q K B : ℝ}

namespace Variation
open Metric
variable {s d r₀ : ℝ} {S M H : ℕ → ℝ} {v : ℕ → E → ℝ}

theorem lower_bound (hp : ∀ n, 0 < S n) (hs : 0 < s) (ht : Tendsto S atTop (𝓝 s)) :
    ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ S n := by
  obtain ⟨L,hL⟩ := (ht.inv₀ hs.ne').bddAbove_range
  have h : ∀ n, (S n)⁻¹ ≤ L := fun n => hL ⟨n,rfl⟩
  have hl : 0 < L := lt_of_lt_of_le (inv_pos.mpr (hp 0)) (h 0)
  exact ⟨L⁻¹,inv_pos.mpr hl,fun n => (inv_le_comm₀ hl (hp n)).mpr (h n)⟩

theorem interval (hp : ∀ n, S n ∈ Ioo (0:ℝ) 2) (hs : s ∈ Ioo (0:ℝ) 2)
    (ht : Tendsto S atTop (𝓝 s)) :
    ∃ a b : ℝ, a ∈ Ioo (0:ℝ) 2 ∧ b ∈ Ioo (0:ℝ) 2 ∧ ∀ n, S n ∈ Icc a b := by
  obtain ⟨a,ha,ha'⟩ := lower_bound (fun n => (hp n).1) hs.1 ht
  obtain ⟨c,hc,hc'⟩ := lower_bound (fun n => sub_pos.mpr (hp n).2)
    (sub_pos.mpr hs.2) (tendsto_const_nhds.sub ht)
  have hb : ∀ n, S n ≤ 2-c := fun n => by linarith only [hc' n]
  exact ⟨a,2-c,⟨ha,lt_of_le_of_lt (ha' 0) (hp 0).2⟩,
    ⟨lt_of_lt_of_le (hp 0).1 (hb 0),by linarith only [hc]⟩,fun n => ⟨ha' n,hb n⟩⟩

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] in
theorem radial_limit (hs : 0 < s) (hp : ∀ n, 0 < S n) (ht : Tendsto S atTop (𝓝 s))
    (z : E) : Tendsto (fun n => radial (exponent E (S n)) z) atTop
      (𝓝 (radial (exponent E s) z)) := by
  by_cases hz : z = 0
  · subst z
    have h : ∀ t : ℝ, 0 < t → radial (exponent E t) (0:E) = 0 := by
      intro t hp
      simp only [radial,norm_zero,exponent]
      exact Real.zero_rpow (neg_ne_zero.mpr (by positivity))
    simp only [h _ hs,h _ (hp _)]
    exact tendsto_const_nhds
  · exact tendsto_const_nhds.rpow (tendsto_const_nhds.add ht).neg
      (Or.inl (norm_ne_zero_iff.mpr hz))

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] in
theorem radial_le (ha : 0 < a) (hs : s ∈ Icc a b) (z : E) :
    radial (exponent E s) z ≤ radial (exponent E a) z + radial (exponent E b) z := by
  rcases (norm_nonneg z).eq_or_lt with h|h
  · have hp : 0 < s := ha.trans_le hs.1
    have h0 : radial (exponent E s) z = 0 := by
      rw [radial,← h]
      exact Real.zero_rpow (neg_ne_zero.mpr (by unfold exponent; positivity))
    rw [h0]
    exact add_nonneg (rad_nn _ _) (rad_nn _ _)
  rcases le_total ‖z‖ 1 with hl|hl
  · exact le_add_of_nonneg_of_le (rad_nn _ _)
      (Real.rpow_le_rpow_of_exponent_ge h hl (neg_le_neg (add_le_add_right hs.2 _)))
  · exact le_add_of_le_of_nonneg
      (Real.rpow_le_rpow_of_exponent_le hl (neg_le_neg (add_le_add_right hs.1 _))) (rad_nn _ _)

theorem coefficient_limit (hp : ∀ n, S n ∈ Ioo (0:ℝ) 2) (hs : s ∈ Ioo (0:ℝ) 2)
    (ht : Tendsto S atTop (𝓝 s)) :
    Tendsto (fun n => coefficient E (S n)) atTop (𝓝 (coefficient E s)) := by
  let e := unitVector E
  obtain ⟨a,b,ha,hb,hi⟩ := interval hp hs ht
  apply Tendsto.div (tendsto_const_nhds.rpow ht (Or.inl (by positivity : 2*π ≠ 0))) _
      (symbol_pos hs (unit_norm E)).ne'
  apply tendsto_integral_of_dominated_convergence
    (fun z => radial (exponent E a) z * phase z e + radial (exponent E b) z * phase z e)
    (fun n => (symbol_int (hp n) (unit_norm E)).aestronglyMeasurable)
    ((symbol_int ha (unit_norm E)).add (symbol_int hb (unit_norm E))) _
  · exact Eventually.of_forall fun z =>
      (radial_limit hs.1 (fun n => (hp n).1) ht z).mul tendsto_const_nhds
  · refine fun n => Eventually.of_forall fun z => ?_
    have h : 0 ≤ phase z e := sq_nonneg _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (rad_nn _ _) h),← add_mul]
    exact mul_le_mul_of_nonneg_right (radial_le ha.1 (hi n) z) h

theorem pressure_limit {x : ℕ → ℝ} {y : ℝ} (hm : 0 < m) (ht : Tendsto M atTop (𝓝 m))
    (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => pressure (M n) (x n)) atTop (𝓝 (pressure m y)) :=
  ((hx.max tendsto_const_nhds).rpow ht (Or.inr hm)).sub
    ((hx.neg.max tendsto_const_nhds).rpow ht (Or.inr hm))

theorem inverse_pressure (hm : 0 < m) (x : ℝ) : pressure m⁻¹ (pressure m x) = x := by
  have hi := inv_pos.mpr hm
  rcases le_total 0 x with h|h
  · have hp := Real.rpow_nonneg h m
    simp only [pressure,max_eq_left h,max_eq_right (neg_nonpos.mpr h),
      Real.zero_rpow hm.ne',sub_zero,max_eq_left hp,max_eq_right (neg_nonpos.mpr hp),
      Real.zero_rpow hi.ne',← Real.rpow_mul h,mul_inv_cancel₀ hm.ne',Real.rpow_one]
  · have hp := Real.rpow_nonneg (neg_nonneg.mpr h) m
    simp only [pressure,max_eq_right h,max_eq_left (neg_nonneg.mpr h),
      Real.zero_rpow hm.ne',zero_sub,max_eq_right (neg_nonpos.mpr hp),neg_neg,max_eq_left hp,
      Real.zero_rpow hi.ne',← Real.rpow_mul (neg_nonneg.mpr h),mul_inv_cancel₀ hm.ne',
      Real.rpow_one]

end Variation

end Spectral

end NonLocalLib.Application.E6Continue
