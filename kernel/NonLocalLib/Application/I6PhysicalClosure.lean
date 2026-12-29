module
public import NonLocalLib.Application.I6PhysicalGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · pass from finite sums to the completed cylinder
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Cylinder
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Base H F} {s Y h K L γ R : ℝ} {M : ℕ}

variable {t r : ℝ}

variable [CompleteSpace H] {z w : Space F H Y}

theorem closed_graph (B : Base H F) (S : Scale s Y) :
    IsClosed (graph B S : Set (Space F H Y)) := by
  apply isClosed_of_closure_subset
  intro z hz
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hz
  obtain ⟨n,hn,ha⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hc : ∀ᵐ y ∂measure Y, ∀ j, B.inc (slice s (u (n j)) y) = path (u (n j)) s y :=
    ae_all_iff.mpr (fun j => hu (n j))
  change Compatible B s z
  filter_upwards [ha,hc,ae_restrict_mem measurableSet_Ioc] with y hy he hi
  apply ext_inner_left ℝ
  intro x
  have hh : Continuous (fun p : Pair F H => ⟪x,B.inc (reciprocal s y • p.fst)⟫) :=
    continuous_const.inner (B.inc.continuous.comp
      (continuous_const.smul (WithLp.continuous_fst 2 F H)))
  have hl : Tendsto (fun j => ⟪x,B.inc (slice s (u (n j)) y)⟫) atTop
      (𝓝 ⟪x,B.inc (slice s z y)⟫) := (hh.tendsto _).comp hy
  have hq := Ioc_subset_Icc_self hi
  rw [path_test S z hq]
  simp_rw [he,path_test S _ hq] at hl
  exact tendsto_nhds_unique hl (tendsto_const_nhds.inner (ht.comp hn.tendsto_atTop))

theorem energy_compatible (B : Base H F) (S : Scale s Y) (hz : z ∈ energy B S) :
    Compatible B s z := by
  have hl : Submodule.span ℝ (generators B S) ≤ graph B S := by
    rw [Submodule.span_le]
    rintro _ ⟨r,hr,i,rfl⟩
    exact compatible_atom B S (B.mode i) hr
  exact closure_minimal (show (Submodule.span ℝ (generators B S) : Set (Space F H Y)) ⊆
    graph B S from hl) (closed_graph B S) hz

#print axioms closed_graph
#print axioms energy_compatible

end NonLocalLib.Application.I6.Graded.Cylinder
