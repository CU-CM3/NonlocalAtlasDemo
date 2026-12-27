module

public import NonLocalLib.Application.I3MomentKelvin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniqueness of a signed density from its oscillatory integrals after a measurable bijection
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I3.Moment
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace FourierTransform
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t : ℝ} {k : ℕ}
local notation "X" => Space n

variable {u g : Space n → ℝ} {w f : Space n → ℂ}
variable {x y v c : Space n} {Ω : Set (Space n)}

def oscillation (v y : X) := Complex.exp (↑⟪y,v⟫ * Complex.I)

def phaseTest (e : X ≃ᵐ X) (v : X) (u : X → ℝ) (y : X) :=
  (u y : ℂ) * oscillation v (e y)

theorem phase_int (e : X ≃ᵐ X) (v : X) (hu : Integrable u) :
    Integrable (phaseTest e v u) := by
  apply hu.norm.mono'
  · exact (hu.ofReal (𝕜:=ℂ)).1.mul (show Measurable (fun y => oscillation v (e y)) by
      have := e.measurable;unfold oscillation;fun_prop).aestronglyMeasurable
  filter_upwards with y
  simp [phaseTest,oscillation]

def shifted (e : X ≃ᵐ X) (u : X → ℝ) :=
  (volume.withDensity fun y => ENNReal.ofReal (u y)).map e

theorem shifted_finite (e : X ≃ᵐ X) (hu : Integrable u) :
    IsFiniteMeasure (shifted e u) := by
  have := isFiniteMeasure_withDensity_ofReal hu.2
  unfold shifted
  infer_instance

theorem shifted_cf (e : X ≃ᵐ X) (hu : Integrable u) (hp : ∀ y, 0 ≤ u y) (v : X) :
    charFun (shifted e u) v = ∫ y, phaseTest e v u y := by
  rw [charFun_apply,shifted,integral_map_equiv,integral_withDensity_eq_integral_toReal_smul₀
    hu.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _),Complex.real_smul,phaseTest,oscillation]

theorem signed_unique (e : X ≃ᵐ X) (hu : Integrable u)
    (h : ∀ v, (∫ y, phaseTest e v u y) = 0) : u =ᵐ[volume] 0 := by
  let U := fun y => |u y|
  let V := fun y => u y + |u y|
  have hu' : Integrable U := hu.abs
  have hv' : Integrable V := hu.add hu.abs
  have hp (y) : 0 ≤ V y := by unfold V;linarith [neg_le_abs (u y)]
  have hq (y) : 0 ≤ U y := abs_nonneg _
  have := shifted_finite e hu'
  have := shifted_finite e hv'
  have he : shifted e V = shifted e U := by
    apply Measure.ext_of_charFun
    funext v
    rw [shifted_cf e hv' hp,shifted_cf e hu' hq]
    have hs : phaseTest e v V = phaseTest e v u + phaseTest e v U := by
      funext y
      simp [phaseTest,V,U,add_mul]
    rw [hs,integral_add' (phase_int e v hu) (phase_int e v hu'),h,zero_add]
  have hr := e.map_measurableEquiv_injective he
  have ha := (withDensity_eq_iff_of_sigmaFinite hv'.aemeasurable.ennreal_ofReal
    hu'.aemeasurable.ennreal_ofReal).mp hr
  filter_upwards [ha] with y hy
  have hh := congrArg ENNReal.toReal hy
  rw [ENNReal.toReal_ofReal (hp y),ENNReal.toReal_ofReal (hq y)] at hh
  exact add_right_cancel (hh.trans (zero_add _).symm)

end NonLocalLib.Application.I3.Moment
