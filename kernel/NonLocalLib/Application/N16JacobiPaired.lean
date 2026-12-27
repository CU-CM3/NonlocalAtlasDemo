module

public import NonLocalLib.Application.N16JacobiDomination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute convergence after pairing the opposite rays
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel

variable {s t a b c d w p q x y z r R δ ε : ℝ} {i j k m n : ℕ}
variable {A B M C H L : ℝ} {F D : ℝ → ℝ}
variable {U V D₀ ρ : ℝ}

def total (s p t b : ℝ) := ∫ r in Ioi 0, both s p t b r

theorem dominates_internal (hs : 0 < s) (hl : s < 1) (hp : 0 < p)
    (ha : 0 < a) (d : ℝ) (hB : 0 ≤ B) : ∃ F, Dominates s p a d B F := by
  obtain ⟨C,L,hc⟩ := control_positive hs hl p (d+1) (half_pos ha)
  exact dominating hc hs hl hp (δ:=min (a/2) 1) (by linarith [min_le_left (a/2) 1])
    (by linarith [min_le_right (a/2) 1]) (lt_min (half_pos ha) one_pos) (min_le_right _ _) hB

theorem dominates_high (hs : 0 < s) (hl : s < 1) (a d : ℝ) (hB : 0 ≤ B) (j : ℕ) :
    ∃ F, Dominates s (s+(j:ℝ)+1) a d B F := by
  obtain ⟨C,L,hc⟩ := control_high hs hl (a-1) (d+1) j
  exact dominating hc hs hl (by positivity) (δ:=1) (by linarith) (by linarith) one_pos le_rfl hB

theorem both_int (hs : 0 < s) (hl : s < 1) (hp : 0 < p) (ht : 0 < t) (b : ℝ) :
    IntegrableOn (both s p t b) (Ioi 0) := by
  obtain ⟨F,hF⟩ := dominates_internal hs hl hp ht t (abs_nonneg b)
  exact hF.int hp ⟨le_rfl,le_rfl⟩ le_rfl

theorem uncut (hi : IntegrableOn F (Ioi 0)) :
    Tendsto (fun ε => ∫ r in Ioi ε, F r) (𝓝[>] 0) (𝓝 (∫ r in Ioi 0, F r)) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioi 0))
    (l:=𝓝[>] (0:ℝ)) (F:=fun ε => (Ioi ε).indicator F) (f:=F) (fun r => ‖F r‖)
    (Eventually.of_forall fun _ => hi.1.indicator measurableSet_Ioi)
    (Eventually.of_forall fun _ => ae_of_all _ fun r => norm_indicator_le_norm_self _ _)
    hi.norm (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      apply tendsto_const_nhds.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (mem_Ioi.mp hr))] with ε he
      exact (indicator_of_mem he F).symm)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  rw [setIntegral_indicator measurableSet_Ioi,Ioi_inter_Ioi,max_eq_right (mem_Ioi.mp he).le]

theorem total_zero (hs : 0 < s) (hl : s < 1) (ht : 0 < t) (b : ℝ) :
    total s s t b = beta s (1-s) := by
  apply tendsto_nhds_unique (uncut (both_int hs hl hs ht b))
  apply (degree_zero_chord hs hl ht b).congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact (integral_add (ray_int hs hs t b he) (ray_int hs hs t (-b) he)).symm

end NonLocalLib.Application.N16.Jacobi
