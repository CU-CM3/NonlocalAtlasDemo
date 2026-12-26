module

public import NonLocalLib.Application.E6VariationCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Uniform estimates for the resolvents

The energy bound follows by testing the elliptic equation with the
solution pressure. The L¹ and L∞ estimates come from order contraction.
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

variable {R : ℕ → Resolver (volume : Measure E)} {u y : bounded (volume : Measure E)}

structure System (m σ h : ℝ) (J : Resolver (volume : Measure E)) : Prop where
  power : 0 < m
  order : σ ∈ Ioo (0:ℝ) 2
  lower : max ((finrank ℝ E : ℝ)-σ) 0 / (finrank ℝ E : ℝ) ≤ m
  length : 0 < h
  stationary : Stationary volume (bond E σ) m J

structure Sequence (m σ h : ℝ) (J : Resolver (volume : Measure E))
    (M S H : ℕ → ℝ) (R : ℕ → Resolver (volume : Measure E)) : Prop where
  limit : System m σ h J
  term : ∀ n, System (M n) (S n) (H n) (R n)
  exponents : Tendsto M atTop (𝓝 m)
  orders : Tendsto S atTop (𝓝 σ)
  lengths : Tendsto H atTop (𝓝 h)

theorem Sequence.subseq (t : Sequence m σ h J M S H R) {j : ℕ → ℕ} (hj : StrictMono j) :
    Sequence m σ h J (M ∘ j) (S ∘ j) (H ∘ j) (R ∘ j) :=
  ⟨t.limit,fun n => t.term (j n),t.exponents.comp hj.tendsto_atTop,
    t.orders.comp hj.tendsto_atTop,t.lengths.comp hj.tendsto_atTop⟩

theorem System.cap (t : System m σ h J) (hB : 0 ≤ B) (hb : ∀ᵐ x, |u.val x| ≤ B) :
    ∀ᵐ x, |(J h u).val x| ≤ B :=
  E5TraceResolvent.cap t.power t.length t.stationary _ hB hb

theorem System.pressure_cap (t : System m σ h J) (hB : 0 ≤ B) (hb : ∀ᵐ x, |u.val x| ≤ B) :
    ∀ᵐ x, |pressure m ((J h u).val x)| ≤ B^m := by
  filter_upwards [t.cap hB hb] with x hx
  rw [magnitude t.power]
  exact Real.rpow_le_rpow (abs_nonneg _) hx t.power.le

theorem System.size (t : System m σ h J) (u : bounded (volume : Measure E)) :
    ∫ x, |(J h u).val x| ≤ ∫ x, |u.val x| := by
  obtain ⟨P,hP⟩ := t.stationary h t.length u
  simpa only [E6StepMoment.mass,rpow_one] using
    step_one hP (L1.integrable_coeFn u.val) t.power t.length

theorem System.energy (t : System m σ h J) (hB : 0 < B) (hb : ∀ᵐ x, |u.val x| ≤ B) :
    let w := pressure m ∘ ((J h u).val : E → ℝ)
    Integrable (form σ w w) (volume.prod volume) ∧
    E6Coercivity.cost (form σ w w) volume ≤
      ((∫ x, |u.val x|) * B^m) / (h * coefficient E σ) := by
  obtain ⟨P,hP⟩ := t.stationary h t.length u
  obtain ⟨hi,he⟩ := finite_form t.order hP.power hP.power
  refine ⟨hi,?_⟩
  have hκ : bond E σ ≪ volume.prod volume := withDensity_absolutelyContinuous _ _
  obtain ⟨hz,hz'⟩ := step_increment hκ t.power hP hP.power
  have hp := t.pressure_cap hB.le hb
  have hh : 0 < h * coefficient E σ := mul_pos t.length (coefficient_pos t.order)
  rw [le_div_iff₀ hh,mul_comm _ (h * coefficient E σ),mul_assoc,← he]
  rw [neg_mul] at hz'
  rw [neg_eq_iff_eq_neg.mp hz'.symm,← integral_neg,← integral_mul_const]
  have hf := L1.integrable_coeFn u.val
  apply integral_mono_ae hz.neg (hf.abs.mul_const _)
  filter_upwards [hp] with x hx
  have h₁ := mul_le_mul_of_nonneg_left hx (abs_nonneg (u.val x))
  rw [← abs_mul] at h₁
  have h₂ : 0 ≤ (J h u).val x * pressure m ((J h u).val x) := by
    have hp := (pressure_strict t.power).monotone
    rcases le_total 0 ((J h u).val x) with h₀|h₀
    · exact mul_nonneg h₀ (by simpa only [pressure_zero] using hp h₀)
    · exact mul_nonneg_of_nonpos_of_nonpos h₀ (by simpa only [pressure_zero] using hp h₀)
  dsimp only [Pi.neg_apply]
  linarith only [(le_abs_self _).trans h₁,h₂]

end Variation

end Spectral

end NonLocalLib.Application.E6Continue
