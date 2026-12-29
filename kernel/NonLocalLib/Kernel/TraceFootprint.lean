module
public import NonLocalLib.Kernel.TraceColumn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive base density of one-sided intervals forces positive ambient half-ball content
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
variable {L K σ δ : ℝ} {P : Set E}

/-- Bases of sections having a one-sided interval in P, modulo
one-dimensional null sets, starting at a point of J. -/
def footprint (J P : Set E) (e : E) (σ δ : ℝ) :=
  {z : Screen e | ∃ t, point e z t ∈ J ∧ ∀ᵐ s : ℝ ∂volume,
    0 < σ*(s-t) → σ*(s-t) < δ → point e z s ∈ P}

theorem cap_lower (he : ‖e‖ = 1) (hn : ‖n‖ = 1)
    (hg : graphControl J e L) (hL : 0 < L)
    (hσ : σ = 1 ∨ σ = -1) (ht : 0 < σ * ⟪n,e⟫)
    (hk : 0 < K) (hl : L < K * (σ * ⟪n,e⟫))
    {z : Screen e} {t : ℝ} (hx : point e z t ∈ J)
    (hr : 0 < r) (hd : (K+1)*r < δ) :
    ENNReal.ofReal r * volume (footprint J P e σ δ ∩ closedBall z r) ≤
      volume (capRegion (point e z t) n ((L+K+1)*r) ∩ P) := by
  apply column_lower he
  rintro y ⟨⟨u,hu,hp⟩,hy⟩
  have hh := (hg z y t u hx hu).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) hL.le)
  rw [← strip_size (K:=K) u hσ]
  apply measure_mono_ae
  filter_upwards [hp] with s hs hv
  have hm := cap_segment he hn hr hσ ht hk hl hh hv.1 hv.2
  have hx' : point e y u + (s-u) • e = point e y s := by
    rw [point,point,add_assoc,← add_smul,add_sub_cancel]
  rw [hx'] at hm
  exact ⟨hm,hs ((mul_pos hk hr).trans hv.1) (hv.2.trans hd)⟩

theorem cap_density_lower (he : ‖e‖ = 1) (hn : ‖n‖ = 1)
    (hg : graphControl J e L) (hL : 0 < L)
    (hσ : σ = 1 ∨ σ = -1) (ht : 0 < σ * ⟪n,e⟫)
    (hk : 0 < K) (hl : L < K * (σ * ⟪n,e⟫))
    {z : Screen e} {t : ℝ} (hx : point e z t ∈ J)
    (hd : 0 < δ) (hh : denseBase (footprint J P e σ δ) z) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), r ^ finrank ℝ E *
        (volume.real (ball (0 : Screen e) 1)/2) ≤
      volume.real (capRegion (point e z t) n ((L+K+1)*r) ∩ P) := by
  have ht' : Tendsto (fun r => (K+1)*r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=K+1)).mul
      (show Tendsto (fun r => r) (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin,ht'.eventually (gt_mem_nhds hd),hh]
    with r hr hh' hv
  have hp : 0 < r := hr
  have hu := cap_lower (P:=P) he hn hg hL hσ ht hk hl hx hp hh'
  have ha := ENNReal.toReal_mono (ne_of_lt
    ((measure_mono (inter_subset_left.trans (show capRegion _ _ _ ⊆ ball _ _
      from inter_subset_left))).trans_lt measure_ball_lt_top)) hu
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.le] at ha
  refine le_trans ?_ ha
  rw [← dim_screen he,pow_add,pow_one]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hv hp.le)

#print axioms cap_lower
#print axioms cap_density_lower

end NonLocalLib.Kernel.Slicing
