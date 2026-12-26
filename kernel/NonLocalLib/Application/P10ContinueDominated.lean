module

public import NonLocalLib.Application.P10ContinueFibre
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dominated limits of kernels against a fixed microstructure
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic
open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [m.IsAddHaarMeasure]
    {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {ε : ℕ → ℝ}
variable {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} {k : S → S → ℝ}

theorem dominated {U : ℕ → Lp ℝ p μ} {b : S → ℝ} (hp : p ≠ ∞)
    (hb : MemLp b p μ) (h : ∀ n, ∀ᵐ x ∂μ, ‖U n x‖ ≤ b x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => U n x) atTop (𝓝 0)) :
    Tendsto U atTop (𝓝 0) := by
  have hr := ENNReal.toReal_pos (index_pos p).ne' hp
  have hlim : Tendsto (fun n => ‖U n‖ ^ p.toReal) atTop (𝓝 0) := by
    have hi := hb.integrable_norm_rpow (index_pos p).ne' hp
    simp_rw [norm_power hp]
    have h0 : (0:ℝ) = ∫ _ : S, (0:ℝ) ∂μ := by simp
    rw [h0]
    apply tendsto_integral_of_dominated_convergence _ (fun n =>
      ((Lp.memLp (U n)).integrable_norm_rpow (index_pos p).ne' hp).aestronglyMeasurable) hi
    · intro n
      filter_upwards [h n] with x hx
      rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hx.trans (le_abs_self _)) hr.le
    · filter_upwards [ht] with x hx
      simpa only [norm_zero,Real.zero_rpow hr.ne'] using
        hx.norm.rpow_const (p := p.toReal) (Or.inr hr.le)
  have hroot := hlim.rpow_const (p := p.toReal⁻¹) (Or.inr (by positivity))
  rw [Real.zero_rpow (inv_pos.mpr hr).ne'] at hroot
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [←Real.rpow_mul (norm_nonneg _),mul_inv_cancel₀ hr.ne',Real.rpow_one] using hroot

variable {Ω : Set X} {P : Cell X Y} {u : X → C(Y,ℝ)}

theorem average_on (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    (hΩ : MeasurableSet Ω) (P : Cell X Y) (hi : IntegrableOn u Ω m)
    (he : ∀ n, ε n ≠ 0) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in Ω, u x (P.phase (ε n) x) ∂m) atTop
      (𝓝 (∫ x in Ω, ∫ y, u x y ∂ν ∂m)) := by
  have h := P.average ν ((integrable_indicator_iff hΩ).mpr hi) he hε
  have hv (y : X → Y) (x : X) :
      Ω.indicator u x (y x) = Ω.indicator (fun z => u z (y z)) x := by
    by_cases hx : x ∈ Ω
    · simp only [indicator_of_mem hx]
    simp [indicator_of_notMem hx]
  have hw (x : X) :
      (∫ y, Ω.indicator u x y ∂ν) = Ω.indicator (fun z => ∫ y, u z y ∂ν) x := by
    by_cases hx : x ∈ Ω
    · simp only [indicator_of_mem hx]
    simp [indicator_of_notMem hx]
  simp_rw [hw,hv (P.phase _),integral_indicator hΩ] at h
  exact h

theorem integrate_row (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    (hΩ : MeasurableSet Ω) (P : Cell X Y)
    {k : X → ℝ} (hk : Measurable k)
    (hm : StronglyMeasurable u)
    (hi : IntegrableOn (fun x => |k x| * ‖u x‖) Ω m)
    (he : ∀ n, ε n ≠ 0) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in Ω, k x * u x (P.phase (ε n) x) ∂m) atTop
      (𝓝 (∫ x in Ω, k x * (∫ y, u x y ∂ν) ∂m)) := by
  have h : IntegrableOn (fun x => k x • u x) Ω m := by
    apply hi.mono' (hk.stronglyMeasurable.smul hm).aestronglyMeasurable
    exact Eventually.of_forall fun x => (norm_smul (k x) (u x)).le
  have hj := average_on ν hΩ P h he hε
  simp only [smul_apply,smul_eq_mul,integral_const_mul] at hj
  exact hj

end NonLocalLib.Application.P10.Periodic
