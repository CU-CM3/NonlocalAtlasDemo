module

public import NonLocalLib.Application.H3FifthGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dispersion of bounded random variables

The variance identity and its zero case use only the square integral.
All estimates below apply to bounded transforms, without moment hypotheses
on the clock or its inverse.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Dependence
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open NonLocalLib.Kernel InverseClock

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def spread (P : Measure Ω) (X : Ω → ℝ) :=
  (∫ ω, X ω ^ 2 ∂P) - (∫ ω, X ω ∂P)^2

structure UnitVal (X : Ω → ℝ) : Prop where
  meas : Measurable X
  bound : ∀ ω, X ω ∈ Icc (0:ℝ) 1

variable {X Y : Ω → ℝ}

theorem UnitVal.int (h : UnitVal X) (P : Measure Ω) [IsProbabilityMeasure P] :
    Integrable X P :=
  Integrable.of_bound h.meas.aestronglyMeasurable 1 (Eventually.of_forall fun ω =>
    by rw [Real.norm_eq_abs, abs_of_nonneg (h.bound ω).1]; exact (h.bound ω).2)

theorem UnitVal.power (h : UnitVal X) : UnitVal (fun ω => X ω ^ 2) where
  meas := h.meas.pow_const _
  bound ω := ⟨sq_nonneg _, by
    rw [sq]
    exact (mul_le_of_le_one_right (h.bound ω).1 (h.bound ω).2).trans (h.bound ω).2⟩

theorem UnitVal.mul (h : UnitVal X) (g : UnitVal Y) :
    UnitVal (fun ω => X ω * Y ω) where
  meas := h.meas.mul g.meas
  bound ω := ⟨mul_nonneg (h.bound ω).1 (g.bound ω).1,
    (mul_le_of_le_one_right (h.bound ω).1 (g.bound ω).2).trans (h.bound ω).2⟩

theorem UnitVal.dec (h : UnitVal X) (g : UnitVal Y) (hle : ∀ ω, Y ω ≤ X ω) :
    UnitVal (fun ω => X ω - Y ω) where
  meas := h.meas.sub g.meas
  bound ω := ⟨sub_nonneg.mpr (hle ω), (sub_le_self _ (g.bound ω).1).trans (h.bound ω).2⟩

theorem UnitVal.center (h : UnitVal X) (P : Measure Ω) [IsProbabilityMeasure P] :
    let m := ∫ ω, X ω ∂P
    Integrable (fun ω => (X ω - m)^2) P ∧
      (∫ ω, (X ω - m)^2 ∂P) = spread P X := by
  intro m
  have he : (fun ω => (X ω - m)^2) = (fun ω => X ω ^ 2 - (2*m) * X ω + m^2) :=
    funext fun ω => by ring
  rw [he]
  have h₁ := h.power.int P
  have h₂ := (h.int P).const_mul (2*m)
  refine ⟨(h₁.sub h₂).add (integrable_const _), ?_⟩
  have h₃ : Integrable (fun ω => X ω ^ 2 - (2*m) * X ω) P := h₁.sub h₂
  rw [integral_add h₃ (integrable_const (m^2)), integral_sub h₁ h₂,
    integral_const_mul, integral_const, probReal_univ, one_smul]
  unfold spread
  dsimp only [m]
  ring

theorem UnitVal.nonneg (h : UnitVal X) (P : Measure Ω) [IsProbabilityMeasure P] :
    0 ≤ spread P X := by
  rw [← (h.center P).2]
  exact integral_nonneg fun ω => sq_nonneg _

theorem UnitVal.rigid (h : UnitVal X) (hz : spread P X ≤ 0) :
    ∀ᵐ ω ∂P, X ω = ∫ v, X v ∂P := by
  have h₀ := (h.center P).2.trans (hz.antisymm (h.nonneg P))
  have he := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) (h.center P).1).mp h₀
  filter_upwards [he] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

#print axioms UnitVal.rigid

end NonLocalLib.Application.H3.Dependence
