module

public import NonLocalLib.Application.E6ChamberEquation
public import NonLocalLib.Application.E6ChamberFluxLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The upper comparison with a nonnegative full-space step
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
variable {b : ℝ} {a : tests Ω} {p : tests (univ : Set E)}
local notation "𝕌" => (volume : Measure E)
open SignTest

variable {U : chamber (volume : Measure E) Ω hσ}

open E6Mild E6MildTests E5Tests OrderGap
open E6Continue.Clock (mu mu_pos)
variable {X Y : Lp ℝ 1 (volume : Measure E)} {G : Energy (bond E σ)}

theorem half_order (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hm : 0 < m) (hh : 0 < h)
    (hu : Balance (h * mu σ) U (f-g)) (hf : Integrable f ν₀) (hg : Integrable g ν₀)
    (he : ∀ᵐ x ∂ν₀, tr volume hb hσ U x = pressure m (f x))
    (hs : E6Jump.Step volume (bond E σ) m (h * Clock.scale hσ) X Y G)
    (hp : ∀ᵐ x, 0 ≤ X x) (hy : g ≤ᵐ[ν₀] ⇑Y) : f ≤ᵐ[ν₀] ⇑X := by
  have hr := direct_representative hσ (pressure_mem hσ hm hs.power) hs.power
  have hw : ∀ᵐ x, 0 ≤ (pressure m ∘ ⇑X) x := by
    filter_upwards [hp] with x hx
    simpa only [pressure_zero,Function.comp_apply] using (pressure_strict hm).monotone hx
  have hi : Integrable (⇑X) ν₀ := hs.finite.restrict
  have hj : Integrable (⇑Y) ν₀ := (L1.integrable_coeFn _).restrict
  apply (OrderGap.ordered hf hi).mp
  apply le_antisymm _ (OrderGap.nonnegative _ _ _)
  have hle : gap ν₀ f X ≤ gap ν₀ g Y := by
    refine compare_flux (U := U) (mul_pos hh (mu_pos hσ)) ho hb hr hw
      (hf.sub hi) (hg.sub hj) (fun Q hQ => ?_) ?_
    · rw [sub_sub_sub_comm]
      exact diff_flux hu (whole_flux hb hm hs hQ)
    filter_upwards [he] with x hx
    rw [hx,Function.comp_apply,Pi.sub_apply,sub_pos,sub_pos,(pressure_strict hm).lt_iff_lt]
  exact hle.trans_eq ((OrderGap.ordered hg hj).mpr hy)

theorem nonneg_step (hm : 0 < m) (hh : 0 < h) (hy : ∀ᵐ x, 0 ≤ Y x)
    (hs : E6Jump.Step volume (bond E σ) m h X Y G) : ∀ᵐ x, 0 ≤ X x := by
  have h0 : Integrable (0 : E → ℝ) volume := integrable_zero _ _ _
  have hc := (zero_step volume (bond E σ) m h hm).gap hs hm hh h0 (L1.integrable_coeFn Y)
  exact (OrderGap.ordered h0 hs.finite).mp (le_antisymm
    (hc.trans_eq ((OrderGap.ordered h0 (L1.integrable_coeFn Y)).mpr hy))
    (OrderGap.nonnegative _ _ _))

end NonLocalLib.Application.E6Cylinder.Trajectories
