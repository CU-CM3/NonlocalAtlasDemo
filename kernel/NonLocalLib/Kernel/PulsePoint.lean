module
public import NonLocalLib.Kernel.ScreenBump
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common exceptional set for all initial radii of the dyadic regularizations
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {s t K M : ℝ} {f g : E → ℝ} {y z : E}

def screenPoint (f : E → ℝ) (x : E) : Prop :=
  Tendsto (fun t : Ioi (0:ℝ) => smoothScreen f t.property x)
    (comap Subtype.val (𝓝 (0:ℝ))) (𝓝 (f x))

theorem screenPoint.ae (hi : Integrable f volume) : ∀ᵐ x ∂volume, screenPoint f x := by
  let p := fun t : Ioi (0:ℝ) => bubble E (show 0 < t.val from t.property)
  let l := comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 (0:ℝ))
  have h : Tendsto (fun i => (p i).rOut) l (𝓝 0) := tendsto_comap
  have hp : ∀ᶠ i in l, (p i).rOut ≤ 2 * (p i).rIn :=
    Eventually.of_forall fun t => show t.val ≤ 2 * (t.val/2) by linarith
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    h hp hi.locallyIntegrable] with x hx
  apply Tendsto.congr' _ hx
  filter_upwards with t
  rw [convolution_eq_swap,screen_value]
  exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)

theorem screenPoint.limit (h : screenPoint f x) (hr : 0 < r) :
    Tendsto (fun n : ℕ => smoothScreen f (show 0 < r*(1/2:ℝ)^n by positivity) x)
      atTop (𝓝 (f x)) := by
  let v := fun n : ℕ => (⟨r*(1/2:ℝ)^n,by exact show 0 < r*(1/2:ℝ)^n by positivity⟩ :
    Ioi (0:ℝ))
  have hv : Tendsto v atTop (comap Subtype.val (𝓝 (0:ℝ))) := by
    rw [tendsto_comap_iff]
    change Tendsto (fun n : ℕ => r*(1/2:ℝ)^n) atTop (𝓝 (0:ℝ))
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1:ℝ)/2 < 1 by norm_num)).const_mul r
  unfold screenPoint at h
  have ht := h.comp hv
  exact ht

#print axioms screenPoint.ae
#print axioms screenPoint.limit

end NonLocalLib.Kernel.Slicing
