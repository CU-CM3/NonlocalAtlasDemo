module

public import NonLocalLib.Application.E6LocalOrderLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameter sequences reaching order two, including vanishing time steps
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue.Spectral.LocalOrder
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff RealInnerProductSpace
open E6TimePairing E6Dissipation E6Coercivity E6EulerSpatial
open Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v g f : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable [Nontrivial E] {P Q : Energy (bond E σ)}
    {J : Resolver (volume : Measure E)} {R : ℕ → Resolver (volume : Measure E)}
    {x y : bounded (volume : Measure E)}

variable {u : bounded (volume : Measure E)}

structure Approach (m h : ℝ) (M S H : ℕ → ℝ)
    (R : ℕ → Resolver (volume : Measure E)) : Prop where
  power : 0 < m
  term : ∀ n, System (M n) (S n) (H n) (R n)
  exponents : Tendsto M atTop (𝓝 m)
  orders : Tendsto S atTop (𝓝 2)
  lengths : Tendsto H atTop (𝓝 h)

theorem Approach.subseq (t : Approach m h M S H R) {j : ℕ → ℕ} (hj : StrictMono j) :
    Approach m h (M ∘ j) (S ∘ j) (H ∘ j) (R ∘ j) :=
  ⟨t.power,fun n => t.term (j n),t.exponents.comp hj.tendsto_atTop,
    t.orders.comp hj.tendsto_atTop,t.lengths.comp hj.tendsto_atTop⟩

theorem Approach.pressure_meas (t : Approach m h M S H R)
    (u : bounded (volume : Measure E)) (n : ℕ) :
    Measurable (powers M (states R H u) n) :=
  (pcontinuous (t.term n).power).measurable.comp (state_meas R H u n)

theorem Approach.pressure_bound (t : Approach m h M S H R)
    (u : bounded (volume : Measure E)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ᵐ x, |powers M (states R H u) n x| ≤ B := by
  obtain ⟨A,hA,ha⟩ := E6StepMoment.bound u
  obtain ⟨B,hb⟩ := (tendsto_const_nhds.rpow t.exponents (Or.inl hA.ne')).bddAbove_range
  have h₁ (n : ℕ) : A^(M n) ≤ B := hb ⟨n,rfl⟩
  exact ⟨B,(Real.rpow_nonneg hA.le _).trans (h₁ 0),fun n =>
    ((t.term n).pressure_cap hA.le ha).mono fun _ hx => hx.trans (h₁ n)⟩

theorem Approach.limit_pressure (t : Approach m h M S H R)
    (hc : ∀ᵐ x, Tendsto (fun n => states R H u n x) atTop (𝓝 (w x))) :
    ∀ᵐ x, Tendsto (fun n => powers M (states R H u) n x) atTop
      (𝓝 ((pressure m ∘ w) x)) :=
  hc.mono fun _ hx => pressure_limit t.power t.exponents hx

theorem Approach.limit_state (t : Approach m h M S H R)
    (hw : Measurable w) (hc : ∀ᵐ x, Tendsto (fun n => states R H u n x) atTop (𝓝 (w x))) :
    Integrable w := by
  have hf (n : ℕ) : Integrable (states R H u n) := L1.integrable_coeFn _
  have hc' := hc.mono fun _ hx => hx.abs
  have hi := (bounded_ae (fun n => (hf n).abs) (fun _ _ => abs_nonneg _)
    (fun n => (t.term n).size u) tendsto_const_nhds hw.norm hc').1
  exact hi.mono' hw.aestronglyMeasurable (Eventually.of_forall fun x => le_rfl)

theorem Approach.extract (t : Approach m h M S H R) (u : bounded (volume : Measure E)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ w : E → ℝ, Measurable w ∧
      ∀ᵐ x, Tendsto (fun n => states R H u (j n) x) atTop (𝓝 (w x)) := by
  obtain ⟨A,hA,ha⟩ := E6StepMoment.bound u
  exact LocalOrder.extract (state_meas R H u) (fun _ => L1.integrable_coeFn _)
    (fun n => (t.term n).cap hA.le ha) (from_data u t.term)

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
