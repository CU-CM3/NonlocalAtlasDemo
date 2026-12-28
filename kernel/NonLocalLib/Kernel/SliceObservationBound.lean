module

public import NonLocalLib.Kernel.SliceExterior
public import NonLocalLib.Kernel.SliceObservation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # An energy lower bound that also sees boundary jumps of the zero extension -/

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

variable [BorelSpace V] [SecondCountableTopology V] {z : ℕ → Body d → V}

/-- Apply the interior lower estimate in any larger bounded open set.
Only the energy with first endpoints in the original body is charged
on the right. In particular, the observation window may contain the
boundary. The factor two is an upper bound on double counting. -/
theorem Projection.observed (hs : P.reversible) (hq : ‖q‖ = 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hO : IsOpen O) (hb : Bornology.IsBounded O)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hw : Measurable w) (hz : ∀ n, Measurable (z n))
    (hw₀ : ∀ x ∉ U, w x = 0) (hz₀ : ∀ n, ∀ x ∉ U, z n x = 0)
    (hu : MemLp w 2 (volume.restrict U))
    (hv : Tendsto (fun n => eLpNorm (z n - w) 2 (volume.restrict U)) atTop (𝓝 0))
    (hM : 0 ≤ M) (hzM : ∀ n, ∀ᵐ x ∂volume.restrict U, ‖z n x‖ ≤ M) :
    P.insideCost (bondMeasure d C J) (direction q) O a b w ≤
      2 * liminf (fun n => P.potential U C J f (δ n) (z n)) atTop := by
  have hm : MemLp w 2 (volume.restrict O) :=
    (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr
      ((zero_norm_le hU.measurableSet hw₀ O).trans_lt hu.eLpNorm_lt_top)
  have h := P.physical_lower hq hC hK hj hJ hc hf ha hr ht hO hb hd hdl hw hz hm
    (zero_limit_on hU.measurableSet hw₀ hz₀ hv O) hM
    (fun n => zero_bound hU.measurableSet (hz₀ n) hM (hzM n) O)
  refine h.trans (twice_lower ?_)
  intro n
  have H := extended hc hf ha hr ht
  have hh := P.doubled hs hj H.measurable H.origin (hz n) hU.measurableSet (hz₀ n) O (δ n) C
  rwa [P.potential_extend (hd n),P.potential_extend (hd n)] at hh

#print axioms Projection.observed
end NonLocalLib.Kernel.SliceLimit
