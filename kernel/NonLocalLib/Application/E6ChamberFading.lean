module

public import NonLocalLib.Application.E6ChamberStepper
public import NonLocalLib.Application.E6ChamberTimeAxis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decay of the absolute L¹ norm with signed data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {e : HilbertBasis ℕ ℝ H} {a b : ℕ → ℝ} {x y u v : H}

open E6Continue
open E6Continue.Clock (mu mu_pos)
open E6Mild (Resolver width)
open NonLocalLib.Kernel ContractiveExtension E6StepMoment
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω

variable {D : Modes (Base (volume.restrict Ω))}
  {J : Resolver (volume.restrict Ω)}
  {Z : ℝ → bounded (volume.restrict Ω) → chamber volume Ω hσ}

open E6EulerContinuity E6EulerConvergence E6EulerGrid
local notation "Run₀" => Flow (bounded (volume.restrict Ω))
local notation "State₀" => Lp ℝ 1 (volume.restrict Ω)
variable {R : Flow (bounded (volume.restrict Ω))}
    {M S : ℕ → ℝ} {K : ℕ → Resolver (volume.restrict Ω)}
    {A : ℕ → Flow (bounded (volume.restrict Ω))}
    {r p : ℝ} {τ t : ℝ≥0} {τs : ℕ → ℝ≥0}

open E6StepRows E6StepIteration Module
variable {w : Lp ℝ 1 (volume.restrict Ω)} {g : ℕ → Lp ℝ 1 (volume.restrict Ω)}

theorem Dynamics.antitone (hr : Dynamics hb hσ m R) (ho : IsOpen Ω) (hm : 0 < m)
    (w : State₀) : Antitone (fun t => ‖R.evolve t w‖) := by
  intro s t h
  have hI : Integrable (fun y => |R.evolve s w y|^(1:ℝ)) ν₀ := by
    simpa only [rpow_one] using (L1.integrable_coeFn (R.evolve s w)).abs
  have hl := (hr.later ho hm h le_rfl hI).2
  simpa only [normP,mass,inv_one,rpow_one,L1.norm_eq_integral_norm,Real.norm_eq_abs] using hl

theorem Dynamics.fading (hr : Dynamics hb hσ m R) (ho : IsOpen Ω) (hm : 0 < m)
    (hw : Admissible (volume.restrict Ω) m σ w) :
    Tendsto (fun t => ‖R.evolve t w‖) atTop (𝓝 0) := by
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨p,hp,hβ,hi⟩ := choose_p hσ.1 hm hw
  have hcoe : Tendsto (fun t : ℝ≥0 => (t:ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hx := (((tendsto_rpow_neg_atTop (inv_pos.mpr hβ)).comp hcoe).const_mul
    (amplitude hσ m p w)).const_mul ((volume.restrict Ω).real univ)
  rw [mul_zero,mul_zero] at hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ≥0)] with s hs
  let B := amplitude hσ m p w * (s:ℝ)^(-(decay E m p σ)⁻¹)
  have hc : Cap ν₀ (R.evolve s w) B := (hr.mass_control ho hm hp hβ hi hs).1 s le_rfl
  have h := integral_mono_ae (L1.integrable_coeFn (R.evolve s w)).abs (integrable_const B) hc
  rw [integral_const,smul_eq_mul] at h
  simpa only [B,Function.comp_apply,L1.norm_eq_integral_norm,Real.norm_eq_abs] using h

end NonLocalLib.Application.E6Cylinder.Trajectories
