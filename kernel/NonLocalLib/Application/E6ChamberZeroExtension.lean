module

public import NonLocalLib.Application.E6ChamberSigned
public import NonLocalLib.Application.E6ContinueSmooth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero extension preserves every finite moment of the initial magnitude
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

omit [Nontrivial E] in
theorem zero_extend (ho : IsOpen Ω) (f : bounded (volume.restrict Ω)) :
    ∃ y : bounded (volume : Measure E), (∀ᵐ x, 0 ≤ y.val x) ∧
      (∀ᵐ x ∂ν₀, |f.val x| ≤ y.val x) ∧
      ∀ p ≥ (1:ℝ), mass volume p y.val = mass ν₀ p f.val := by
  let g := Ω.indicator fun x => |f.val x|
  have hi : Integrable g volume :=
    (integrable_indicator_iff ho.measurableSet).mpr (L1.integrable_coeFn f.val).abs
  let u := hi.toL1 g
  have he : ⇑u =ᵐ[volume] g := hi.coeFn_toL1
  have hb : u ∈ bounded (volume : Measure E) := by
    obtain ⟨M,hM,h⟩ := E6StepMoment.bound f
    apply memLp_top_of_bound (Lp.stronglyMeasurable _).aestronglyMeasurable M
    have hx := (ae_restrict_iff' ho.measurableSet).mp h
    filter_upwards [he,hx] with x h₁ h₂
    rw [h₁,Real.norm_eq_abs]
    by_cases hy : x ∈ Ω
    · rw [show g x = |f.val x| from Set.indicator_of_mem hy _,abs_abs]
      exact h₂ hy
    rw [show g x = 0 from Set.indicator_of_notMem hy _,abs_zero]
    exact hM.le
  refine ⟨⟨u,hb⟩,?_,?_,?_⟩
  · filter_upwards [he] with x hx
    rw [hx]
    exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  · filter_upwards [he.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem ho.measurableSet] with x hx hy
    exact le_of_eq (hx.trans (Set.indicator_of_mem hy _)).symm
  intro p hp
  have hh : (fun x => |u x| ^ p) =ᵐ[volume] Ω.indicator (fun x => |f.val x| ^ p) := by
    filter_upwards [he] with x hx
    rw [hx]
    unfold g
    by_cases hy : x ∈ Ω
    · rw [Set.indicator_of_mem hy,Set.indicator_of_mem hy,abs_abs]
    rw [Set.indicator_of_notMem hy,Set.indicator_of_notMem hy,abs_zero,
      Real.zero_rpow (zero_lt_one.trans_le hp).ne']
  exact (integral_congr_ae hh).trans (integral_indicator ho.measurableSet)

end NonLocalLib.Application.E6Cylinder.Trajectories
