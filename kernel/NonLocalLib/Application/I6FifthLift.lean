module

public import NonLocalLib.Application.I6FifthSurface
public import NonLocalLib.Application.I6FifthMollify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The C¹ value, gradient and surface restriction in the same H¹ space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {τ : Measure (Plane d)} {L δ : ℝ}

theorem l2_uniform {X Z : Type*} [MeasurableSpace X] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] {ν : Measure X} [IsFiniteMeasure ν]
    {z : ℕ → Lp Z 2 ν} {w : Lp Z 2 ν} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (he : ∀ n, ∀ᵐ x ∂ν, dist (z n x) (w x) ≤ r n) :
    Tendsto z atTop (𝓝 w) := by
  have h (n : ℕ) : ‖z n - w‖ ≤ Real.sqrt (ν.real univ * (r n)^2) := by
    let p := z n - w
    have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable p)).mp (Lp.memLp p)
    apply Real.le_sqrt_of_sq_le
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
    apply (integral_mono_ae hi (integrable_const ((r n)^2)) ?_).trans_eq
    · rw [integral_const,smul_eq_mul]
    filter_upwards [he n,Lp.coeFn_sub (z n) w] with x hx hs
    change ‖(z n - w) x‖^2 ≤ _
    rw [hs,Pi.sub_apply,← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg hx 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) h ?_
  simpa using ((hr.pow 2).const_mul (ν.real univ)).sqrt

variable [IsFiniteMeasure τ]
namespace Strips
variable (S : Strips T τ L)

theorem lift_first (f : First d) :
    ∃ v : HOne T, values T v = readField T f.cont ∧ gradients T v = readField T f.cgrad ∧
      S.trace v = S.read f.cont := by
  let δ (n : ℕ) := (1/2:ℝ)^n
  have hd : Tendsto δ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  choose g hg using fun n => smooth_field T f (show 0 < δ n by unfold δ; positivity)
  have hi : ∀ᵐ x ∂baseVol T, x ∈ body T := ae_restrict_mem (compact_body T).measurableSet
  have hv : Tendsto (fun n => readField T (g n).cont) atTop (𝓝 (readField T f.cont)) := by
    apply l2_uniform hd
    intro n
    filter_upwards [hi,read_ae T (g n).cont,read_ae T f.cont] with x hx hn hf
    rw [hn,hf]
    exact (hg n x hx).1
  have hh : Tendsto (fun n => readField T (g n).cgrad) atTop (𝓝 (readField T f.cgrad)) := by
    apply l2_uniform hd
    intro n
    filter_upwards [hi,read_ae T (g n).cgrad,read_ae T f.cgrad] with x hx hn hf
    rw [hn,hf]
    exact (hg n x hx).2
  have hs : Tendsto (fun n => S.read (g n).cont) atTop (𝓝 (S.read f.cont)) := by
    apply l2_uniform hd
    intro n
    filter_upwards [S.inside,S.read_eq (g n).cont,S.read_eq f.cont] with x hx hn hf
    rw [hn,hf]
    exact (hg n x hx).1
  let z : Ambient T := WithLp.toLp 2 (readField T f.cont,readField T f.cgrad)
  have hz : Tendsto (fun n => vector T (g n)) atTop (𝓝 z) :=
    (WithLp.prod_continuous_toLp 2 _ _).continuousAt.tendsto.comp (hv.prodMk_nhds hh)
  let w : HOne T := ⟨z,mem_closure_of_tendsto hz
    (Eventually.of_forall fun n => ⟨g n,rfl⟩)⟩
  have ht : Tendsto (fun n => joined T (g n)) atTop (𝓝 w) := by
    rw [tendsto_subtype_rng]
    exact hz
  refine ⟨w,rfl,rfl,tendsto_nhds_unique ?_ hs⟩
  simp_rw [← S.trace_smooth]
  exact S.trace.continuous.continuousAt.tendsto.comp ht

#print axioms lift_first

end Strips

end NonLocalLib.Application.I6.Graded.Fifth
