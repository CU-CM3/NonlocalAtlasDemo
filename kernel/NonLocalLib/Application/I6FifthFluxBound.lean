module

public import NonLocalLib.Application.I6FifthLipTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The L² residual bound for Lipschitz scalar diffusion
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
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
namespace Form.Gap
variable {D : Form T B A} (G : Gap D)

theorem represent (z : Lp (Plane d) 2 (baseVol T)) :
    ∃ g : Lp (Plane d) 2 (baseVol T), ∀ w, pairing G.c z w = ⟪g,w⟫ := by
  have hi : MemLp (fun x => G.c x • z x) 2 (baseVol T) := by
    apply (Lp.memLp z).of_le_mul (c := G.θ)
      (G.lip.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable z))
    filter_upwards [G.cap] with x hx
    change ‖G.c x • z x‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  refine ⟨hi.toLp _,fun w => ?_⟩
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hi.coeFn_toLp] with x hx
  rw [hx,real_inner_smul_left]

variable {v : F} {g : Lp ℝ 2 (baseVol T)}

theorem all_tests (hf : D.poisson g v) (w : F) :
    |pairing G.c (D.grad v) (D.grad w)| ≤
      (G.θ*‖g‖ + G.k*‖D.grad v‖)*‖B.inc w‖ := by
  obtain ⟨p,hp⟩ := G.represent (D.grad v)
  rw [hp]
  let r := G.θ*‖g‖ + G.k*‖D.grad v‖
  have hz : D.pair w ∈ zeroSpace T := by rw [← D.domain]; exact ⟨w,rfl⟩
  have hs : IsClosed {z : PairSpace T | |⟪p,z.2⟫| ≤ r * ‖z.1‖} :=
    isClosed_le (continuous_const.inner continuous_snd).abs (continuous_const.mul continuous_fst.norm)
  refine closure_minimal ?_ hs hz
  rintro _ ⟨f,hf',rfl⟩
  rw [mem_ofPred_eq,← hp]
  exact G.test hf f hf'

theorem gap_bound (ha : 1 ≤ A) {x : Lp ℝ 2 (baseVol T)} {m : ℝ}
    (hx : D.poisson (x-m • B.inc v) v) (w : F) :
    |A * ⟪x-m • B.inc v,B.inc w⟫ - ⟪v,w⟫| ≤
      (G.θ*‖x-m • B.inc v‖ + G.k*‖D.grad v‖ + A*‖B.inc v‖) * ‖B.inc w‖ := by
  rw [hx w,G.compare,add_mul]
  exact (abs_sub _ _).trans (add_le_add (G.all_tests hx w)
    ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (potential D v ha) (norm_nonneg _))))

#print axioms gap_bound

end Form.Gap

end NonLocalLib.Application.I6.Graded.Fifth
