module

public import NonLocalLib.Application.I3MomentExterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Apply the exterior uniqueness result to the real and imaginary parts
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

structure Silent (w : X → ℂ) (Ω : Set X) : Prop where
  cont : Continuous w
  bound : ∃ B : ℝ, ∀ y, ‖w y‖ ≤ B
  op : IsOpen Ω
  zero : ∀ x ∈ Ω, w x = 0

theorem Silent.norm (hw : Silent w Ω) : Gap (fun x => ‖w x‖) Ω where
  cont := hw.cont.norm
  bound := by simpa using hw.bound
  op := hw.op
  zero := fun x hx => by simp [hw.zero x hx]

def far (w : X → ℂ) (d : ℝ) (x y : X) := (‖y-x‖^(-d):ℝ) • w y

theorem far_int (hw : Silent w Ω) (hx : x ∈ Ω) (hd : (n:ℝ) < d) :
    Integrable (far w d x) := by
  apply (density_int hw.norm hx hd).mono'
  · have := hw.cont
    unfold far
    apply Measurable.aestronglyMeasurable
    fun_prop
  filter_upwards with y
  rw [far,norm_smul,Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _),density,mul_comm]

theorem real_projection (hw : Silent w Ω) (hd : (n:ℝ) < d)
    (h : ∀ x ∈ Ω, (∫ y, far w d x y) = 0) (hne : Ω.Nonempty) (L : ℂ →L[ℝ] ℝ) :
    (fun y => L (w y)) = 0 := by
  obtain ⟨B,hB⟩ := hw.bound
  have hu : Gap (fun y => L (w y)) Ω := by
    refine ⟨L.continuous.comp hw.cont,⟨‖L‖*B,?_⟩,hw.op,fun x hx => by simp [hw.zero x hx]⟩
    intro y
    exact (L.le_opNorm (w y)).trans (mul_le_mul_of_nonneg_left (hB y) (norm_nonneg _))
  refine exterior hu hne hd ?_
  intro x hx
  have ht := L.integral_comp_comm (far_int hw hx hd)
  rw [h x hx,map_zero] at ht
  simpa only [moment,term,far,pow_zero,one_mul,map_smul,smul_eq_mul,mul_comm] using ht

theorem far_unique (hw : Silent w Ω) (hd : (n:ℝ) < d)
    (h : ∀ x ∈ Ω, (∫ y, far w d x y) = 0) (hne : Ω.Nonempty) : w = 0 := by
  funext x
  exact Complex.ext (congrFun (real_projection hw hd h hne Complex.reCLM) x)
    (congrFun (real_projection hw hd h hne Complex.imCLM) x)

end NonLocalLib.Application.I3.Moment
