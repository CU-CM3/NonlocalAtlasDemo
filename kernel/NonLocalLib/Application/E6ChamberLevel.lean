module

public import NonLocalLib.Application.E6ChamberFlow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Using the sign approximation at any nonnegative pressure level
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E5Harmonic E6Continue E6Continue.Spectral E5Physical Module
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {u v : Space E → ℝ} {f g w : E → ℝ}
    {P Q : Bulk (volume : Measure E)} {A D : Layer.Dir E hσ}
    {W : Sobolev E hσ} {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω


local notation "everywhere" => (univ : Set E)
variable {b : ℝ} {a : tests Ω}
local notation "𝕌" => (volume : Measure E)
open SignTest

variable {U : chamber (volume : Measure E) Ω hσ}

open E6Mild E6MildTests E5Tests OrderGap
open E6Continue.Clock (mu mu_pos)
variable {X Y : Lp ℝ 1 (volume : Measure E)} {G : Energy (bond E σ)}

open E6StepIteration E6StepRows E6EulerGrid E6EulerContinuity
variable {J : Resolver (volume.restrict Ω)} {K : Resolver (volume : Measure E)}
  {Z : ℝ → bounded (volume.restrict Ω) → chamber volume Ω hσ}
  {T : ℝ≥0 → bounded (volume.restrict Ω) → bounded (volume.restrict Ω)}
  {p : ℝ} {t s : ℝ≥0}

variable {R : Flow (bounded (volume.restrict Ω))} {x y : Lp ℝ 1 (volume.restrict Ω)}

theorem scalar_level (t x d : ℝ) :
    Tendsto (fun n => d * SignTest.smooth n (x-t)) atTop (𝓝 (if t < x then d else 0)) := by
  apply tendsto_const_nhds.congr'
  by_cases h : t < x
  · have ht := sub_pos.mpr h
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (1/(x-t)))] with n hn
    rw [ite_eq_left h,smooth,smoothTransition.one_of_one_le ((div_le_iff₀ ht).mp hn),mul_one]
  filter_upwards with n
  rw [ite_eq_right h,smooth,smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr (not_lt.mp h))),mul_zero]

theorem threshold {q t : ℝ} (hm : 0 < m) (hq : 0 < q) (ht : 0 < t) (x : ℝ) :
    pressure m (t ^ q⁻¹) < pressure m x ↔ t < (max x 0)^q := by
  have h := Real.rpow_pos_of_pos ht q⁻¹
  rw [(pressure_strict hm).lt_iff_lt]
  calc
    _ ↔ t ^ q⁻¹ < max x 0 := by rw [lt_max_iff,or_iff_left h.not_gt]
    _ ↔ _ := by
      rw [← Real.rpow_lt_rpow_iff h.le (le_max_right _ _) hq,← Real.rpow_mul ht.le,
        inv_mul_cancel₀ hq.ne',Real.rpow_one]

theorem at_level (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hm : 0 < m)
    (hh : 0 < h) (hu : Balance h U g)
    (he : ∀ᵐ x ∂ν₀, tr volume hb hσ U x = pressure m (f x))
    {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    (∫ x, if t < (max (f x) 0)^q then g x else 0 ∂ν₀) ≤ 0 := by
  let c := pressure m (t ^ q⁻¹)
  have hc : 0 ≤ c := by
    rw [← pressure_zero m]
    exact (pressure_strict hm).monotone (rpow_pos_of_pos ht _).le
  have ht' : Tendsto (fun n => ∫ x, g x * cutoff c n (tr volume hb hσ U x) ∂ν₀) atTop
      (𝓝 (∫ x, if t < (max (f x) 0)^q then g x else 0 ∂ν₀)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
      (fun n => hu.finite.aestronglyMeasurable.mul
        ((cutoff_smooth c n).continuous.comp_aestronglyMeasurable
          (Lp.stronglyMeasurable _).aestronglyMeasurable))
      hu.finite.norm (fun n => Eventually.of_forall fun x => ?_) ?_
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (SignTest.unit n _)
    filter_upwards [he] with x hx
    simpa only [hx,c,cutoff,threshold hm hq ht] using
      scalar_level (pressure m (t ^ q⁻¹)) (pressure m (f x)) (g x)
  exact le_of_tendsto ht' (Eventually.of_forall fun n => hu.sign hh ho hb hc n)

end NonLocalLib.Application.E6Cylinder.Trajectories
