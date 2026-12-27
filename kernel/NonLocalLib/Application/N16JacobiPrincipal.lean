module

public import NonLocalLib.Application.N16JacobiDirections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Principal value for each power of the ball profile
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel Module

variable {s t a b c d w p q r R δ ε : ℝ} {i j k m n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {x y z u v : E}

local notation "S" => sphere (0 : E) 1
local notation "σ" => Measure.toSphere (volume : Measure E)
variable {f g : E → ℝ} {h : E}

omit [Nontrivial E] in
theorem angular_limit (hs : 0 < s) (hl : s < 1) (ht : 0 < t) (x : E) (j : ℕ) :
    Tendsto (fun ε => ∫ ω : S, directional s (s+j) t ε x ω ∂σ)
      (𝓝[>] 0) (𝓝 (∫ ω : S, linePoly s j t ⟪x,ω.val⟫ ∂σ)) := by
  have hp : 0 < s+(j:ℝ) := by positivity
  obtain ⟨F,hF⟩ := dominates_internal hs hl hp ht t (norm_nonneg x)
  apply tendsto_integral_filter_of_dominated_convergence (F:=fun ε => directional s (s+j) t ε x)
    (fun _ => ∫ r in Ioi 0, F r) _ _ (integrable_const _)
  · filter_upwards with ω
    rw [← chord_formula hs hl ht]
    exact uncut (both_int hs hl hp ht _)
  · filter_upwards [self_mem_nhdsWithin] with ε he
    exact (directional_cont hp hF he).aestronglyMeasurable
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact ae_of_all _ (directional_bound hF he)

theorem pv_power (hs : 0 < s) (hl : s < 1) (hx : ‖x‖ < 1) (j : ℕ) :
    Tendsto (integralCut s (weight (s+j)) x)
      (𝓝[>] 0) (𝓝 ((∫ ω : S, linePoly s j (1-‖x‖^2) ⟪x,ω.val⟫ ∂σ)/2)) := by
  have ht : 0 < 1 - ‖x‖^2 := by nlinarith [norm_nonneg x]
  apply ((angular_limit hs hl ht x j).div_const 2).congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact (div_eq_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
    ((polar hs (show 0 < s+(j:ℝ) by positivity) x he).symm.trans (mul_comm _ _))

def averaged (n : ℕ) (s : ℝ) (j : ℕ) (t z : ℝ) :=
  ∑ i ∈ Finset.range (j+1), scale s j i * initial s i * ratio n i * z^i * t^(j-i)

theorem average_eq (s t : ℝ) (j : ℕ) (x : E) :
    (∫ ω : S, linePoly s j t ⟪x,ω.val⟫ ∂σ) =
      (σ).real univ * averaged (finrank ℝ E) s j t (‖x‖^2) := by
  unfold linePoly averaged lineTerm
  rw [integral_finsetSum _ (by intros;apply sphere_int;fun_prop),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_mul_const,integral_const_mul]
  have h := sphere_moment x i
  unfold moment at h
  rw [h]
  ring

#print axioms pv_power

end NonLocalLib.Application.N16.Jacobi
