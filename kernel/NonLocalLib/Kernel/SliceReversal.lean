module

public import NonLocalLib.Kernel.SliceRecovery
public import NonLocalLib.Kernel.SliceReadings
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Bond reversal for both displacement readings -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric

open scoped ENNReal RealInnerProductSpace

variable {f : ℝ → ℝ} {a b h x A B : ℝ} {D : Set ℝ} {u : ℝ → ℝ}
variable {R : Derivative D u}

variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
variable {d : ℕ} {e : ι → Body d} {r : ι → ℝ}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
variable {K C : ℝ}

variable {U O : Set (Body d)} {J : ℝ → ℝ} {ε M : ℝ} {q : Body d} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)

def Projection.reversible := ∀ (ξ : Body d) (x y : V),
  (P.read (-ξ,y)-P.read (-ξ,x))^2 = (P.read (ξ,x)-P.read (ξ,y))^2

theorem transverse_even (d : ℕ) : (transverse d).reversible := by
  intro ξ x y
  rw [transverse_increment,transverse_increment]
  ring

theorem longitudinal_even (hq : ‖q‖ = 1) : (longitudinal hq).reversible := by
  intro ξ x y
  rw [longitudinal_increment,longitudinal_increment]
  by_cases h : ξ = 0
  · rw [h,neg_zero,← neg_sub x y,inner_neg_left,neg_sq]
  have he : direction q (-ξ) = -direction q ξ := by simp [direction,h]
  rw [he,← neg_sub x y,inner_neg_left,inner_neg_right,neg_neg]

def Projection.density (C : ℝ) (J f : ℝ → ℝ) (ε : ℝ) (w : Body d → V)
    (p : Body d × Body d) :=
  ENNReal.ofReal (C * J ‖p.1‖ / ε *
    f ((P.read (p.1,w (p.2+ε • p.1))-P.read (p.1,w p.2))^2 / (ε*‖p.1‖)))

theorem Projection.meas_density (hj : Measurable J) (hf : Measurable f)
    (hw : Measurable w) (C ε : ℝ) : Measurable (P.density C J f ε w) := by
  have h₁ : Measurable (fun p : Body d × Body d => P.read (p.1,w (p.2+ε • p.1))) :=
    P.meas.comp (measurable_fst.prodMk (hw.comp (measurable_snd.add
      ((measurable_const (a := ε)).smul measurable_fst))))
  have h₂ := P.meas.comp ((measurable_fst (α := Body d)).prodMk (hw.comp measurable_snd))
  exact (((measurable_const.mul (hj.comp measurable_fst.norm)).div_const ε).mul
    (hf.comp (((h₁.sub h₂).pow_const 2).div (measurable_const.mul measurable_fst.norm)))).ennreal_ofReal

theorem Projection.reverse_density (hs : P.reversible)
    (C : ℝ) (J f : ℝ → ℝ) (ε : ℝ) (w : Body d → V) (ξ x : Body d) :
    P.density C J f ε w (-ξ,x+ε • ξ) = P.density C J f ε w (ξ,x) := by
  simp only [density,norm_neg,smul_neg,add_neg_cancel_right,hs ξ (w (x+ε • ξ)) (w x)]

theorem Projection.position_first (hj : Measurable J) (hf : Measurable f)
    (hw : Measurable w) (C ε : ℝ) (U : Set (Body d)) :
    P.potential U C J f ε w =
      ∫⁻ ξ in ball (0:Body d) 1, ∫⁻ x in U, P.density C J f ε w (ξ,x) := by
  symm
  apply lintegral_lintegral_swap
  exact (P.meas_density hj hf hw C ε).aemeasurable

#print axioms transverse_even
#print axioms longitudinal_even
#print axioms Projection.meas_density
#print axioms Projection.reverse_density
#print axioms Projection.position_first
end NonLocalLib.Kernel.SliceLimit
