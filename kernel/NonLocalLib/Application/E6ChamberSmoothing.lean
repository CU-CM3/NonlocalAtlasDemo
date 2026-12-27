module

public import NonLocalLib.Application.E6ChamberGridCap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A bounded-domain smoothing estimate independent of the initial supremum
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

theorem bounded_smoothing (ho : IsOpen Ω) (hm : 0 < m)
    (hJ : Resolves volume hb hσ m J Z) (hT : Limit J T)
    (hp : 1 ≤ p) (hβ : 0 < decay E m p σ)
    (f : bounded (volume.restrict Ω)) (ht : 0 < t) :
    Cap ν₀ (T t f).val (regularity E m p hσ * (t:ℝ)^(-(decay E m p σ)⁻¹) *
      normP ν₀ p f.val ^ (p * ratio E σ * (decay E m p σ)⁻¹)) := by
  obtain ⟨y,hy,hf,he⟩ := zero_extend ho f
  obtain ⟨K,hK⟩ := E5TraceResolvent.jump_solver (volume : Measure E) σ (coefficient E σ) hm
  let s : ℝ≥0 := ⟨(t:ℝ) * Clock.scale hσ,
    mul_nonneg t.coe_nonneg (Clock.scale_pos hσ).le⟩
  have hs : 0 < s := NNReal.coe_pos.mp (mul_pos (NNReal.coe_pos.mpr ht) (Clock.scale_pos hσ))
  have he' (n) : width s n = width t n * Clock.scale hσ := by
    change (t:ℝ) * Clock.scale hσ / _ = (t:ℝ) / _ * Clock.scale hσ
    ring
  apply E6StepIteration.closed (hT.endpt t ht f)
  filter_upwards [fine_grids (f := y) hm hp hσ.1 (coefficient_pos hσ) hβ hK hs] with n hn
  have hn' := hn.filter_mono (ae_mono (Measure.restrict_le_self (s := Ω)))
  rw [he' n] at hn'
  have h := (signed_grid ho hm (width_pos ht n) hJ hK f y hy hf (n+1)).2
  filter_upwards [h,hn'] with x hx hz
  refine hx.trans ((le_abs_self _).trans (hz.trans_eq ?_))
  rw [normP,normP,he p hp,show (s:ℝ) = (t:ℝ)*Clock.scale hσ from rfl,
    Real.mul_rpow t.coe_nonneg (Clock.scale_pos hσ).le,regularity]
  ring

end NonLocalLib.Application.E6Cylinder.Trajectories
