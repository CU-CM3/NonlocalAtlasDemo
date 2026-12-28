module

public import NonLocalLib.Application.P18SectionsCrack
public import NonLocalLib.Application.P18SectionsBulk
public import NonLocalLib.Application.P18SectionsMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The actual Griffith energy on a limit trajectory of Theorem 3.1
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.Sections
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
variable {D : Set Plane} {T t r : ℝ} {x : Plane}

variable {u : ℝ → State} {f : State} {d v z w : Plane} {a b : ℝ}

variable {V : ℝ → Plane → Plane} {S : ℝ → Set Plane} {M : ℝ}

/-- Relevant material data of (1.2), (2.8) and (2.23). The last
condition is the normalized whole-neighborhood weight on p. 30. -/
structure Material where
  J : ℝ → ℝ
  F : ℝ → ℝ
  L : ℝ
  slope : ℝ
  sign : ∀ r ∈ Icc 0 1, 0 ≤ J r
  positive : ∀ r > 0, 0 < F r
  concave : ConcaveOn ℝ (Ici 0) F
  saturated : Tendsto F atTop (𝓝 L)
  initial : Tendsto (fun r => F r / r) (𝓝[>] 0) (𝓝 slope)
  nonflat : 0 < slope
  normalized : fraction J (ball (0:Plane) 1) = 1

def shear (P : Material) := π * P.slope * weight P.J

def release (P : Material) := 2 * π * P.L * weight P.J

theorem release_pos (P : Material) : 0 < release P :=
  mul_pos (mul_pos (mul_pos (by norm_num) pi_pos)
    (saturation_pos P.positive P.concave P.saturated)) (weight_pos P.sign P.normalized)

theorem shear_pos (P : Material) : 0 < shear P :=
  mul_pos (mul_pos pi_pos P.nonflat) (weight_pos P.sign P.normalized)

def griffith (P : Material) (D : Set Plane) (V : Plane → Plane) (S : Set Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (shear P) * gradientEnergy D V +
    ENNReal.ofReal (release P) * μH[1] S

/-- Theorem 3.1 supplies the continuous limit, the spatial SBV
properties (2.2)–(2.4), and the bound (3.2). No measurability of the
moving jump set or the energy as a function of time is imposed. -/
structure LimitMotion (P : Material) (D : Set Plane) (T M : ℝ) (u : ℝ → State)
    (V : ℝ → Plane → Plane) (S : ℝ → Set Plane) : Prop where
  time : ContinuousOn u (Icc 0 T)
  traces : ∀ t ∈ Icc 0 T, Crack D (u t) (S t)
  gradient : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume.restrict D, firstOrder (u t) x (V t x)
  bound : ∀ t ∈ Icc 0 T, griffith P D (V t) (S t) ≤ ENNReal.ofReal M

theorem meas_on {F : ℝ → ℝ≥0∞} (hm : Measurable ((Icc 0 T).indicator F))
    (ht : t ≤ T) : AEMeasurable F (volume.restrict (Icc 0 t)) := by
  apply hm.aemeasurable.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact indicator_of_mem (Icc_subset_Icc_right ht hs) _

theorem finite_time {F : ℝ → ℝ≥0∞} {C : ℝ≥0∞} (hc : C < ⊤)
    (hm : AEMeasurable F (volume.restrict (Icc 0 t)))
    (hb : ∀ s ∈ Icc 0 t, F s ≤ C) :
    (∫⁻ s in Icc 0 t, F s) ≤ C * ENNReal.ofReal t ∧
    (∫⁻ s in Icc 0 t, F s) < ⊤ ∧ IntegrableOn (fun s => (F s).toReal) (Icc 0 t) volume := by
  have h : (∫⁻ s in Icc 0 t, F s) ≤ ∫⁻ _s in Icc 0 t, C :=
    setLIntegral_mono' measurableSet_Icc hb
  rw [setLIntegral_const,volume_Icc,sub_zero] at h
  have hf := h.trans_lt (ENNReal.mul_lt_top hc ENNReal.ofReal_lt_top)
  exact ⟨h,hf,integrable_toReal_of_lintegral_ne_top hm hf.ne⟩

end NonLocalLib.Application.P18.Sections
