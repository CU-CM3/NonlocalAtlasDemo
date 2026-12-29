module
public import NonLocalLib.Kernel.TraceFootprint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A set filling a one-sided interval cannot be thin on the corresponding side of a Lipschitz graph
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

def thinCap (P : Set E) (x n : E) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ r in 𝓝[>] (0:ℝ),
    volume.real (capRegion x n r ∩ P) < c * r ^ finrank ℝ E

theorem not_thin (he : ‖e‖ = 1) (hn : ‖n‖ = 1)
    (hg : graphControl J e L) (hL : 0 < L)
    (hσ : σ = 1 ∨ σ = -1) (ht : 0 < σ * ⟪n,e⟫)
    {z : Screen e} {t : ℝ} (hx : point e z t ∈ J)
    (hd : 0 < δ) (hh : denseBase (footprint J P e σ δ) z) :
    ¬ thinCap P (point e z t) n := by
  intro hp
  let K := L/(σ * ⟪n,e⟫) + 1
  have hk : 0 < K := add_pos (div_pos hL ht) zero_lt_one
  have hl : L < K * (σ * ⟪n,e⟫) := (div_lt_iff₀ ht).mp (lt_add_one _)
  let R := L+K+1
  have hr : 0 < R := by unfold R; positivity
  let c := volume.real (ball (0 : Screen e) 1)/2
  have hc : 0 < c := half_pos (unit_ball_positive (Screen e))
  have hs : Tendsto (fun r => R*r) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_inf.mpr ⟨?_,tendsto_principal.mpr ?_⟩
    · simpa using (tendsto_const_nhds (x:=R)).mul
        (show Tendsto (fun r => r) (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with r hr'
    exact mul_pos hr hr'
  obtain ⟨r,hu,hv⟩ := ((cap_density_lower he hn hg hL hσ ht hk hl hx hd hh).and
    (hs.eventually (hp _ (div_pos hc (pow_pos hr (finrank ℝ E)))))).exists
  have hq := lt_of_le_of_lt hu hv
  change r ^ finrank ℝ E * c < c / R ^ finrank ℝ E * (R*r) ^ finrank ℝ E at hq
  rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hr.ne'),mul_comm] at hq
  exact lt_irrefl _ hq

theorem nonthin_almost (he : ‖e‖ = 1) (hg : graphControl J e L) (hL : 0 < L)
    (hσ : σ = 1 ∨ σ = -1) (P : Set E) :
    ∀ᵐ z : Screen e ∂volume, ∀ t : ℝ, point e z t ∈ J →
      ∀ n : E, ‖n‖ = 1 → 0 < σ * ⟪n,e⟫ →
      (∃ δ : ℝ, 0 < δ ∧ ∀ᵐ s : ℝ ∂volume, 0 < σ*(s-t) → σ*(s-t) < δ → point e z s ∈ P) →
      ¬ thinCap P (point e z t) n := by
  filter_upwards [ae_all_iff.mpr fun q : ℚ => almost_dense (footprint J P e σ q)]
    with z hz t hx n hn ht hp
  obtain ⟨δ,hd,hd'⟩ := hp
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hd
  apply not_thin he hn hg hL hσ ht hx hq (hz q ?_)
  exact ⟨t,hx,hd'.mono fun _ hh h₁ h₂ => hh h₁ (h₂.trans hq')⟩

#print axioms not_thin
#print axioms nonthin_almost

end NonLocalLib.Kernel.Slicing
