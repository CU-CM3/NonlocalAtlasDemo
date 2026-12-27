module

public import NonLocalLib.Application.E6ChamberFlow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The zero solution and the L¹ endpoint of moment contraction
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

omit [Nontrivial E] in
theorem stationary_zero (hb : Bornology.IsBounded Ω) (hσ : σ ∈ Ioo (0:ℝ) 2)
    (m : ℝ) : response (tr volume hb hσ) m 0 =ᵐ[ν₀] 0 := by
  unfold response
  rw [map_zero]
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
  rw [hx,Pi.zero_apply,pressure_zero]

theorem at_one (ho : IsOpen Ω) (hu : Weak hb m h g U)
    (hm : 0 < m) (hh : 0 < h) :
    mass ν₀ 1 (response (tr volume hb hσ) m U) ≤ mass ν₀ 1 g := by
  have hz := stationary_zero hb hσ m
  have h₀ : Integrable (0 : E → ℝ) (volume.restrict Ω) := integrable_zero _ _ _
  have hi := h₀.congr hz.symm
  have ht : Weak hb m h 0 (0 : chamber volume Ω hσ) := by
    refine ⟨h₀,hi,hi.sub h₀,fun a => ?_⟩
    rw [smul_zero,inner_zero_left,neg_zero]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [hz] with x hx
    simp only [Pi.sub_apply,hx,sub_self,zero_mul]
  have h := add_le_add (hu.contract ht ho hm hh) (ht.contract hu ho hm hh)
  rw [gap_congr (Filter.EventuallyEq.rfl) hz,gap_congr hz (Filter.EventuallyEq.rfl),
    ← OrderGap.sum hu.finite h₀,← OrderGap.sum hu.data h₀] at h
  simpa only [E6StepMoment.mass,rpow_one,OrderGap.distance,Pi.zero_apply,sub_zero] using h

end NonLocalLib.Application.E6Cylinder.Trajectories
