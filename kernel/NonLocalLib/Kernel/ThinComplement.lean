module
public import NonLocalLib.Kernel.BoxComplement
public import NonLocalLib.Kernel.ColumnComplement
public import NonLocalLib.Kernel.TraceThin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transverse density transfers uniform one-sided information to a half-ball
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

variable {L K σ δ η ε t s u : ℝ} {P : Set E} {z y : Screen e}

theorem thin_complement (he : ‖e‖ = 1) (hσ : σ = 1 ∨ σ = -1)
    (ha : 0 < σ * ⟪n,e⟫) (hL : 0 < L) (hd : 0 < δ) (hp : MeasurableSet P)
    (hg : graphControl J e L) (hx : point e z t ∈ J)
    (hf : flatAt J (point e z t) n) (hh : fullBase (footprint J P e σ δ) z) :
    thinCap Pᶜ (point e z t) n := by
  intro c hc
  have hv := unit_ball_positive (Screen e)
  obtain ⟨η,hη,hη'⟩ := exists_between (lt_min zero_lt_one
    (show 0 < c / (4 * volume.real (ball (0:Screen e) 1)) by positivity))
  obtain ⟨hl,hη''⟩ := lt_min_iff.mp hη'
  obtain ⟨ρ,hρ,hb⟩ := hf (η * (σ*⟪n,e⟫) / L) (by positivity)
  filter_upwards [self_mem_nhdsWithin,hh η hη,nhdsWithin_le_nhds
    (gt_mem_nhds (div_pos hρ hL)),nhdsWithin_le_nhds
    (gt_mem_nhds (div_pos hd (by positivity : 0 < 1+L)))] with r hr hbase hr1 hr2
  have hr' : 0 < r := hr
  have h1 : L*r < ρ := by rw [mul_comm]; exact (lt_div_iff₀ hL).mp hr1
  have h2 : (1+L)*r < δ := by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp hr2
  refine (box_estimate he hη hl hr' hbase ((measurable_cap _ _ _).inter hp.compl)
    (inter_subset_left.trans (inter_subset_left.trans (ball_screenBox he z t r)))
    (column_complement he hσ ha hL hη hr' h2 hg hx ?_)).trans_lt ?_
  · intro v hv' hv''
    refine (hb _ hv' (hv''.trans_lt h1)).trans ?_
    refine (mul_le_mul_of_nonneg_left hv'' (by positivity : 0 ≤ η*(σ*⟪n,e⟫)/L)).trans_eq ?_
    field_simp
  · exact mul_lt_mul_of_pos_right (by linarith [(lt_div_iff₀ (by positivity)).mp hη''])
      (pow_pos hr' _)

#print axioms thin_complement

end NonLocalLib.Kernel.Slicing
