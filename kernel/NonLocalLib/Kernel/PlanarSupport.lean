module
public import NonLocalLib.Kernel.PlanarInterfaces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supporting pieces lie on the frontier
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing.Faces
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} {K : Set E}
variable {ι : Type*}
variable [MeasurableSpace E] (P : Faces K ι)

theorem boundary (i : ι) : P.piece i ⊆ frontier K := by
  intro x hx
  refine ⟨subset_closure (P.member i hx),fun hi => ?_⟩
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  have hm : x - (r/2) • P.n i ∈ ball x r := by
    rw [mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
      P.unit,Real.norm_eq_abs,abs_of_pos (half_pos hr),mul_one]
    exact half_lt_self hr
  have h := P.side i _ (hb hm)
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,P.plane i _ hx,P.unit] at h
  linarith

variable [FiniteDimensional ℝ E] [BorelSpace E]

theorem finite (hk : IsCompact K) (i : ι) :
    area (P.n i) (P.level i) (P.piece i) < ⊤ :=
  (measure_mono (P.member i)).trans_lt (compact_area _ _ hk)

theorem on_piece (hk : IsCompact K) (i : ι) {f : E → ℝ} (hf : Continuous f) :
    IntegrableOn f (P.piece i) (area (P.n i) (P.level i)) := by
  let μ := area (P.n i) (P.level i)
  have hμ : IsFiniteMeasure (μ.restrict (P.piece i)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]; exact P.finite hk i⟩
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
  apply (integrable_const (μ:=μ.restrict (P.piece i)) C).mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=μ) (P.meas i)] with x hx
  exact hC x (P.member i hx)

#print axioms boundary
#print axioms finite
#print axioms on_piece

end NonLocalLib.Kernel.Slicing.Faces
