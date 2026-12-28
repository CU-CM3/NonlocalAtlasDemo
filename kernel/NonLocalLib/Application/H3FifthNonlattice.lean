module

public import NonLocalLib.Application.H3FifthNoDecay
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Strict modulus of the transform of an absolutely continuous law
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Real
namespace Kinetic
variable {g : ℝ → ℝ} {κ a y : ℝ} {z : ℂ}

open scoped Pointwise
open Function
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : E →+ ℝ}

theorem wave_rigid (hk : Continuous k) (hw : ∀ᶠ y in 𝓝 (0:E), wave k y = 1) : k = 0 := by
  ext x
  have hc : Tendsto (fun r : ℝ => r • x) (𝓝 0) (𝓝 (0:E)) := by
    have hv : Continuous (fun r : ℝ => r • x) := by fun_prop
    simpa using hv.tendsto 0
  let z := Complex.I * (k x:ℂ)
  have he : (fun r : ℝ => Complex.exp (-z*r)*1) =ᶠ[𝓝 (0:ℝ)] (fun _ => (1:ℂ)) := by
    filter_upwards [hc.eventually hw] with r hr
    refine Eq.trans ?_ hr
    rw [wave,map_real_smul k hk,smul_eq_mul,Complex.ofReal_mul,mul_one]
    dsimp [z]
    congr 1
    ring
  have h₁ := (exp_factor_derivative z 1).unique
    ((hasDerivAt_const (0:ℝ) (1:ℂ)).congr_of_eventuallyEq he)
  simp only [mul_one,neg_eq_zero,z,mul_eq_zero,Complex.I_ne_zero,false_or,
    Complex.ofReal_eq_zero] at h₁
  exact h₁

variable [MeasurableSpace E] [BorelSpace E] [LocallyCompactSpace E]
    {μ ν : Measure E} [μ.IsAddHaarMeasure] [μ.InnerRegular]

theorem wave_not_constant (hk : Continuous k) (hn : k ≠ 0)
    {B : Set E} (hb : MeasurableSet B) (hp : 0 < μ B) (h : ∀ x ∈ B, wave k x = z) :
    False := by
  have hs := Measure.sub_mem_nhds_zero_of_addHaar_pos μ B hb hp
  apply hn
  apply wave_rigid hk
  filter_upwards [hs] with v hv
  obtain ⟨x,hx,y,hy,rfl⟩ := hv
  have he : wave k (x-y) * wave k y = 1 * wave k y := by
    rw [← wave_add,sub_add_cancel,h x hx,h y hy,one_mul]
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) he

theorem strict_wave [IsProbabilityMeasure ν] (hk : Continuous k) (hn : k ≠ 0)
    (ha : ν ≪ μ) : ‖∫ x, wave k x ∂ν‖ < 1 := by
  have hb : ∀ᵐ x ∂ν, ‖wave k x‖ ≤ 1 := Eventually.of_forall fun x => (wave_norm _ x).le
  rcases ae_eq_const_or_norm_integral_lt_of_norm_le_const hb with he|hl
  · let c := ⨍ x, wave k x ∂ν
    let B := {x | wave k x = c}
    have hw : Continuous (wave k) := by unfold wave; fun_prop
    have hm : MeasurableSet B := measurableSet_eq_fun hw.measurable measurable_const
    have hp : 0 < μ B := by
      by_contra! hμ
      have hzero := ha (nonpos_iff_eq_zero.mp hμ)
      have hν : ∀ᵐ x ∂ν, x ∈ B := he
      obtain ⟨x,hx,hx'⟩ := (hν.and (measure_eq_zero_iff_ae_notMem.mp hzero)).exists
      exact hx' hx
    exact (wave_not_constant hk hn hm hp (fun x hx => (show wave k x = c from hx))).elim
  simpa using hl

#print axioms strict_wave

end Kinetic

end NonLocalLib.Application.H3Fifth
