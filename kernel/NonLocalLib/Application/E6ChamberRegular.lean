module

public import NonLocalLib.Application.E6ChamberFlow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp smoothing exponents for the cylinder evolution from Lᵖ data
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

theorem Dynamics.regularize (hV : Dynamics hb hσ m R) (ho : IsOpen Ω) (hm : 0 < m)
    {f : Lp ℝ 1 (volume.restrict Ω)} (hp : 1 ≤ p) (hβ : 0 < decay E m p σ)
    (hf : Integrable (fun x => |f x|^p) ν₀)
    {s : ℝ≥0} (hs : 0 < s) :
    Cap ν₀ (R.evolve s f) (regularity E m p hσ * (s:ℝ)^(-(decay E m p σ)⁻¹) *
      normP ν₀ p f ^ (p * ratio E σ * (decay E m p σ)⁻¹)) := by
  obtain ⟨g,hg,hg'⟩ := truncate f
  have he : Tendsto (fun n => (R.run s (g n)).val) atTop (𝓝 (R.evolve s f)) :=
    (R.uniform hg).tendsto_at s
  apply closed he
  refine Eventually.of_forall fun n => ?_
  obtain ⟨J,Z,hJ,hR⟩ := hV.resolvents
  have h := bounded_smoothing ho hm hJ hR hp hβ (g n) hs
  have hp' := zero_lt_one.trans_le hp
  have hm' : mass ν₀ p (g n).val ≤ mass ν₀ p f := by
    apply integral_mono_ae (initial_finite hp (g n)) hf
    filter_upwards [hg' n] with x hx
    exact rpow_le_rpow (abs_nonneg _) hx hp'.le
  have hn : 0 ≤ mass ν₀ p (g n).val := integral_nonneg (fun _ => by positivity)
  have hr : 0 ≤ ratio E σ := div_nonneg hσ.1.le (by positivity)
  have hh := regularity_pos (hσ := hσ) hm hβ
  filter_upwards [h] with x hx
  apply hx.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact rpow_le_rpow (rpow_nonneg hn _) (rpow_le_rpow hn hm' (inv_nonneg.mpr hp'.le))
    (by positivity)

theorem Dynamics.cap (hr : Dynamics hb hσ m R) (ho : IsOpen Ω) (hm : 0 < m)
    (hB : 0 ≤ B) (hx : Cap ν₀ x B) (t : ℝ≥0) : Cap ν₀ (R.evolve t x) B := by
  have hb' : x ∈ bounded ν₀ := by
    apply memLp_top_of_bound (Lp.stronglyMeasurable x).aestronglyMeasurable B
    simpa only [Real.norm_eq_abs,Cap] using hx
  let v : bounded ν₀ := ⟨x,hb'⟩
  obtain ⟨J,Z,hJ,hR⟩ := hr.resolvents
  rw [← show v.val = x from rfl,R.agree]
  exact (hJ.compare ho hm).bound_time hR hB hx t

theorem Dynamics.cap_later (hr : Dynamics hb hσ m R) (ho : IsOpen Ω) (hm : 0 < m)
    (hst : s ≤ t) (hB : 0 ≤ B) (hx : Cap ν₀ (R.evolve s x) B) :
    Cap ν₀ (R.evolve t x) B := by
  obtain ⟨d,rfl⟩ := exists_add_of_le hst
  rw [add_comm,R.add]
  exact hr.cap ho hm hB hx d

end NonLocalLib.Application.E6Cylinder.Trajectories
