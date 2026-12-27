module

public import NonLocalLib.Application.E6LocalOrderSign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orders approaching two on the mollified pressure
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

variable {η : E → ℝ} {β : ContDiffBump (0:E)}

variable [Nontrivial E]

theorem op_meas (σ : ℝ) (hm : Measurable u) : Measurable (op σ u) := by
  have hf : Measurable (probe σ u) := by unfold probe second radial; fun_prop
  exact measurable_const.mul hf.stronglyMeasurable.integral_prod_left'.measurable

theorem smooth_uniform (hd : ContDiff ℝ ∞ η) (hk : HasCompactSupport η)
    (hm : Measurable u) (hB : 0 ≤ B) (hb : ∀ᵐ y, |u y| ≤ B) :
    ∃ K, ∀ n x, |op (orders n) (blend η u) x| ≤ K := by
  obtain ⟨g,hi,hg⟩ := op_dom hd hk
  refine ⟨(∫ y, g y) * B, fun n x => ?_⟩
  have hs := orders_in n
  rw [← response_blend hs hd hk hm hb,test_eq hs (reflectTest_smooth hd x)
    (reflectTest_compact hk x) hm hb]
  simp only [reflect_op]
  apply (blend_bound (op_int hs hd hk) hb x).trans
  exact mul_le_mul_of_nonneg_right
    (integral_mono_ae (op_int hs hd hk).abs hi (hg _ (orders_co n))) hB

theorem smooth_limit (hd : ContDiff ℝ ∞ η) (hk : HasCompactSupport η)
    (hm : Measurable u) (hb : ∀ᵐ y, |u y| ≤ B) (x : E) :
    Tendsto (fun n => op (orders n) (blend η u) x) atTop (𝓝 (localTest u (reflectTest η x))) := by
  have he := order_limit (V:=fun _ => u) orders_in orders_two (reflectTest_smooth hd x)
    (reflectTest_compact hk x) (fun _ => hm) (fun _ => hb)
    (w := u) (Eventually.of_forall fun _ => tendsto_const_nhds)
  exact he.congr' (Eventually.of_forall fun n => response_blend (orders_in n) hd hk hm hb x)

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
