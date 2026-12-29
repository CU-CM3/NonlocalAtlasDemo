module
public import NonLocalLib.Kernel.CellBox
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform box constraints for graph-bounded families
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Optimality
open scoped RealInnerProductSpace

open MeasureTheory Filter Set Topology Metric
variable {X V : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (G : V →L[ℝ] Lp ℝ 2 μ)

def boundedOutputs (G : V →L[ℝ] Lp ℝ 2 μ) : Prop :=
  ∀ x, ∃ r : ℝ, ∀ᵐ t ∂μ, |G x t| ≤ r

theorem interior_box (hg : boundedOutputs G) :
    ∃ (n : ℕ) (x : V) (r : ℝ), 0 < r ∧ ∀ z, ‖z‖ < r →
      G (x+z) ∈ box μ (-(n:ℝ)) n := by
  let K (n : ℕ) := G ⁻¹' (box μ (-(n:ℝ)) n)
  have hc (n : ℕ) : IsClosed (K n) := (box_closed μ _ _).preimage G.continuous
  have hu : ⋃ n, K n = univ := by
    rw [eq_univ_iff_forall]
    intro x
    obtain ⟨r,hx⟩ := hg x
    obtain ⟨n,hn⟩ := exists_nat_ge r
    refine mem_iUnion.mpr ⟨n,?_⟩
    change ∀ᵐ t ∂μ, G x t ∈ Icc (-(n:ℝ)) n
    exact hx.mono (fun _ ht => abs_le.mp (ht.trans hn))
  obtain ⟨n,x,hx⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨n,x,r,hr,fun z hz => hh ?_⟩
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
  exact hz

/-- Each output may have its own essential bound. A single symmetric
box suffices on the image of any bounded set of input data. -/
theorem uniform_box (hg : boundedOutputs G) {R : ℝ} (hr : 0 ≤ R) :
    ∃ A > (0:ℝ), ∀ z, ‖z‖ ≤ R → G z ∈ box μ (-A) A := by
  obtain ⟨n,x,r,hp,hx⟩ := interior_box G hg
  let c := r/(R+1)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨(2*n+1)/c,by positivity,fun z hz => ?_⟩
  have ht : ‖c • z‖ < r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    have he : c * (R+1) = r := div_mul_cancel₀ _ (by positivity)
    exact (mul_lt_mul_of_pos_left (by linarith : ‖z‖ < R+1) hc).trans_eq he
  have a := hx (c • z) ht
  have b := hx 0 (by rwa [norm_zero])
  rw [add_zero] at b
  rw [map_add,map_smul] at a
  change ∀ᵐ t ∂μ, (G x + c • G z) t ∈ Icc (-(n:ℝ)) n at a
  change ∀ᵐ t ∂μ, G x t ∈ Icc (-(n:ℝ)) n at b
  change ∀ᵐ t ∂μ, G z t ∈ Icc _ _
  filter_upwards [a,b,Lp.coeFn_add (G x) (c • G z),Lp.coeFn_smul c (G z)] with t ha hb he hf
  rw [he,Pi.add_apply,hf,Pi.smul_apply,smul_eq_mul] at ha
  rw [mem_Icc,← neg_div,div_le_iff₀ hc,le_div_iff₀ hc]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

#print axioms interior_box
#print axioms uniform_box

end NonLocalLib.Kernel.Optimality
