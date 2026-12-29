module
public import NonLocalLib.Application.P19TrueSlices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Half-ball means at points of local constancy
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
variable {k : ℕ} {D B J : Set E} {b : E → E}

variable {u : E → E} {x n c p : E}

omit [FiniteDimensional ℝ E] in
theorem half_borel (x n : E) (r : ℝ) : MeasurableSet (half x n r) :=
  measurableSet_ball.inter (isOpen_lt continuous_const
    (show Continuous (fun y => ⟪n,y-x⟫) by fun_prop)).measurableSet

theorem reflect_half (x n : E) (r : ℝ) :
    volume.real (half x (-n) r) = volume.real (half x n r) := by
  have hm : MeasurePreserving (fun y => (x+x) + -y) volume volume :=
    (measurePreserving_add_left volume (x+x)).comp (volume.measurePreserving_neg)
  have h : (fun y => (x+x) + -y) ⁻¹' half x n r = half x (-n) r := by
    ext y
    simp only [mem_preimage,half,mem_inter_iff,mem_ball,dist_eq_norm,mem_ofPred_eq,
      show x+x + -y - x = -(y-x) by abel,norm_neg,inner_neg_right,inner_neg_left]
  rw [← hm.measureReal_preimage (half_borel x n r).nullMeasurableSet,h]

theorem half_volume (x : E) (hn : ‖n‖ = 1) (r : ℝ) :
    volume.real (half x n r) = volume.real (ball x r) / 2 := by
  have ha : ∀ᵐ y : E ∂volume, ⟪n,y-x⟫ ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not,inner_sub_right,sub_eq_zero] using null_level hn ⟪n,x⟫
  have hu : half x n r ∪ half x (-n) r =ᵐ[volume] ball x r := by
    filter_upwards [ha] with y hy
    exact ⟨fun h => h.elim And.left And.left,fun h => by
      rcases lt_or_gt_of_ne hy with hl|hl
      · exact Or.inr ⟨h,by rw [mem_ofPred_eq,inner_neg_left]; exact neg_pos.mpr hl⟩
      exact Or.inl ⟨h,hl⟩⟩
  have hd : Disjoint (half x n r) (half x (-n) r) := by
    refine disjoint_left.mpr fun y hy hz => ?_
    have hh : 0 < ⟪-n,y-x⟫ := hz.2
    rw [inner_neg_left] at hh
    exact (show 0 < ⟪n,y-x⟫ from hy.2).not_ge (le_of_lt (neg_pos.mp hh))
  have ht (w : E) : volume (half x w r) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hh := measureReal_union hd (half_borel x (-n) r) (ht n) (ht (-n))
  rw [measureReal_congr hu,reflect_half] at hh
  linarith

theorem trace_local (hn : ‖n‖ = 1) (hc : ∀ᶠ y in 𝓝 x, u y = c) (hp : traceAt u x n p) :
    c = p := by
  obtain ⟨δ,hd,hs⟩ := Metric.mem_nhds_iff.mp hc
  have hh : Tendsto (fun r => (∫ y in half x n r, ‖u y - p‖) / volume.real (ball x r))
      (𝓝[>] (0:ℝ)) (𝓝 (‖c-p‖/2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)] with r hr hr'
    have hpos : 0 < volume.real (ball x r) :=
      ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne
    have hm : EqOn (fun y => ‖u y - p‖) (fun _ => ‖c-p‖) (half x n r) :=
      fun y hy => by dsimp only; rw [show u y = c from hs (ball_subset_ball (le_of_lt hr') hy.1)]
    rw [setIntegral_congr_fun (half_borel x n r) hm,setIntegral_const,smul_eq_mul,
      half_volume x hn]
    field_simp
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [tendsto_nhds_unique hh hp]))

#print axioms half_borel
#print axioms reflect_half
#print axioms half_volume
#print axioms trace_local

end NonLocalLib.Application.P19.IntegralGeometry
