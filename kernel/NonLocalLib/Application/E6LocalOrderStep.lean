module

public import NonLocalLib.Application.E6LocalOrderShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The same translation controls every resolvent
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue.Spectral.LocalOrder
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff RealInnerProductSpace
open E6TimePairing E6Dissipation E6Coercivity E6EulerSpatial
open Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v u g f : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable [Nontrivial E] {P Q : Energy (bond E σ)}
    {J : Resolver (volume : Measure E)} {R : ℕ → Resolver (volume : Measure E)}
    {x y : bounded (volume : Measure E)}

omit [Nontrivial E] in
theorem move_int (hu : Integrable u) (z : E) : Integrable (move z u) :=
  (measurePreserving_sub_right volume z).integrable_comp_of_integrable hu

omit [Nontrivial E] in
theorem dual_move (z : E) (u v : E → ℝ) :
    dual volume (move z u) v = dual volume u (move (-z) v) := by
  unfold E5Tests.dual move
  rw [← integral_sub_right_eq_self (μ:=volume) (fun x => u x * v (x- -z)) z]
  simp only [sub_neg_eq_add,sub_add_cancel]

theorem translate_step (hu : E6Jump.Step volume (bond E σ) m h u f P) (z : E) :
    ∃ G, E6Jump.Step volume (bond E σ) m h (move z u) (move z f) G := by
  obtain ⟨G,hg⟩ := lift_move hu.power z
  refine ⟨G,move_int hu.finite _,hg,move_int (u:=fun x => |pressure m (u x)|^(E6Jump.q m))
    hu.trace z,?_⟩
  intro w W hw ht
  obtain ⟨Q,hq⟩ := lift_move hw.toLift (-z)
  obtain ⟨B,hB⟩ := hw.bound
  have he := hu.equation _ Q ⟨hq,B,fun a => hB (a- -z)⟩
    (move_int (u:=fun x => |w x|^(E6Jump.q m)) ht _)
  rw [dual_move,dual_move,real_inner_smul_left,pair_move hu.power hg hw.toLift hq]
  rwa [real_inner_smul_left] at he

theorem translation_bound (t : System m σ h J) (x : bounded (volume : Measure E)) (z : E) :
    OrderGap.distance volume (move z (J h x).val) (J h x).val ≤
      OrderGap.distance volume (move z x.val) x.val := by
  obtain ⟨P,hp⟩ := t.stationary _ t.length x
  obtain ⟨G,hg⟩ := translate_step hp z
  have hf := L1.integrable_coeFn x.val
  have hm := move_int hf z
  exact E6EulerComparison.distance t.power t.length hg hp hm hf

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
