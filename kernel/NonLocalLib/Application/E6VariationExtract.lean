module

public import NonLocalLib.Application.E6VariationBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Almost everywhere subsequential limits for the elliptic steps

Apply compactness to the pressures. Their signed inverse powers also
converge, since the limiting exponent stays strictly positive.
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

def states (R : ℕ → Resolver (volume : Measure E)) (H : ℕ → ℝ)
    (u : bounded (volume : Measure E)) (n : ℕ) := ((R n (H n) u).val : E → ℝ)

def powers (M : ℕ → ℝ) (v : ℕ → E → ℝ) (n : ℕ) := pressure (M n) ∘ v n

omit [Nontrivial E] in
theorem state_meas (R : ℕ → Resolver (volume : Measure E)) (H : ℕ → ℝ)
    (u : bounded (volume : Measure E)) (n : ℕ) : Measurable (states R H u n) :=
  (Lp.stronglyMeasurable _).measurable

theorem Sequence.pressure_meas (t : Sequence m σ h J M S H R)
    (u : bounded (volume : Measure E)) (n : ℕ) :
    Measurable (powers M (states R H u) n) :=
  (pcontinuous (t.term n).power).measurable.comp (state_meas R H u n)

theorem Sequence.pressure_bound (t : Sequence m σ h J M S H R)
    (u : bounded (volume : Measure E)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ᵐ x, |powers M (states R H u) n x| ≤ B := by
  obtain ⟨A,hA,ha⟩ := E6StepMoment.bound u
  obtain ⟨B,hb⟩ := (tendsto_const_nhds.rpow t.exponents (Or.inl hA.ne')).bddAbove_range
  have h₁ (n : ℕ) : A^(M n) ≤ B := hb ⟨n,rfl⟩
  exact ⟨B,(Real.rpow_nonneg hA.le _).trans (h₁ 0),fun n =>
    ((t.term n).pressure_cap hA.le ha).mono fun _ hx => hx.trans (h₁ n)⟩

theorem Sequence.pressure_energy (t : Sequence m σ h J M S H R)
    (u : bounded (volume : Measure E)) :
    let w := powers M (states R H u)
    ∃ K, (∀ n, Integrable (form (S n) (w n) (w n)) (volume.prod volume)) ∧
      ∀ n, E6Coercivity.cost (form (S n) (w n) (w n)) volume ≤ K := by
  obtain ⟨B,hB,hb⟩ := E6StepMoment.bound u
  have ht := coefficient_limit (E := E) (fun n => (t.term n).order) t.limit.order t.orders
  have hp : 0 < h * coefficient E σ := mul_pos t.limit.length (coefficient_pos t.limit.order)
  have hl := ((tendsto_const_nhds.rpow t.exponents (Or.inl hB.ne')).const_mul
    (∫ x, |u.val x|)).div (t.lengths.mul ht) hp.ne'
  obtain ⟨K,hK⟩ := hl.bddAbove_range
  exact ⟨K,fun n => ((t.term n).energy hB hb).1,
    fun n => ((t.term n).energy hB hb).2.trans (hK ⟨n,rfl⟩)⟩

theorem Sequence.extract (t : Sequence m σ h J M S H R)
    (u : bounded (volume : Measure E)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ w : E → ℝ, Measurable w ∧
      ∀ᵐ x, Tendsto (fun n => states R H u (j n) x) atTop (𝓝 (w x)) := by
  obtain ⟨s,hs,hs'⟩ := lower_bound (fun n => (t.term n).order.1) t.limit.order.1 t.orders
  obtain ⟨B,_,hb⟩ := t.pressure_bound u
  obtain ⟨K,hi,hk⟩ := t.pressure_energy u
  obtain ⟨j,hj,w,hw,hc⟩ := compact hs hs' (t.pressure_meas u) hb hi hk
  have hm := t.limit.power
  refine ⟨j,hj,pressure m⁻¹ ∘ w,(pcontinuous (inv_pos.mpr hm)).measurable.comp hw,?_⟩
  filter_upwards [hc] with x hx
  apply (pressure_limit (inv_pos.mpr hm)
    ((t.exponents.comp hj.tendsto_atTop).inv₀ hm.ne') hx).congr'
  exact Eventually.of_forall fun n =>
    inverse_pressure (t.term (j n)).power (states R H u (j n) x)

end Variation

end Spectral

end NonLocalLib.Application.E6Continue
