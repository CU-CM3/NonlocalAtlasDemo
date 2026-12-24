module

public import NonLocalLib.Application.N2WeakJet
public import NonLocalLib.Application.C10Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology Module Metric
open scoped RealInnerProductSpace ContDiff NNReal Classical

namespace NonLocalLib.Application.N2
open Isotropic BondScale SourceForm

open NonLocalLib.Application.C10.Average
open NonLocalLib.Application.C10 (Space)
variable {n : ℕ}
local notation "R" => Space n
local notation "Y" => Lp ℝ 2 (volume : Measure (Space n))

variable {Ω K : Set (Space n)} {u : Space n → ℝ}
    {d : Fin (finrank ℝ (Space n)) → Space n → ℝ}

def regularize (u : R → ℝ) (j : ℕ) := mean (movePoint n) (law n j) u

theorem regularize_square (h : Square u) (j : ℕ) : Square (regularize u j) := by
  have hloc := h.memLp.locallyIntegrable (by norm_num)
  have m := (smooth hloc j).continuous.measurable
  exact ⟨m, (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mp
    (meanMemLp (movePoint n) (law n j) (by norm_num) (by norm_num) h.memLp)⟩

theorem regularize_limit (h : Square u) :
    Tendsto (fun j => (regularize_square h j).asLp) atTop (𝓝 h.asLp) :=
  (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun j => (regularize_square h j).memLp) _
    h.memLp).mpr (lpConverges (movePoint n) (by norm_num) (by norm_num) h.memLp)

/-- Test the distributional identity with the reflected bump. -/
theorem WeakJet.regularize_partial (h : WeakJet u d) (j : ℕ)
    (i : Fin (finrank ℝ R)) :
    partialD (regularize u j) i = regularize (d i) j := by
  let ρ := (bump n j).normed volume
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have c : HasCompactSupport ρ := (bump n j).hasCompactSupport_normed
  have m : ContDiff ℝ ∞ ρ := (bump n j).contDiff_normed
  have l := h.state.memLp.locallyIntegrable (by norm_num)
  funext x
  have diff := c.hasFDerivAt_convolution_left L (m.of_le (by simp)) l x
  have ex := (c.fderiv ℝ).convolutionExists_left (L.precompL R)
    (m.continuous_fderiv (by simp)) l x
  have hi := convolutionExistsAt_iff_integrable_swap.mp ex
  have reflect : ContDiff ℝ ∞ (fun t => ρ (x-t)) := m.comp (contDiff_const.sub contDiff_id)
  have c' : HasCompactSupport (fun t => ρ (x-t)) := c.comp_homeomorph (Homeomorph.subLeft x)
  have eq (t : R) : partialD (fun y => ρ (x-y)) i t = -(fderiv ℝ ρ (x-t) (axis i)) := by
    have dt : HasFDerivAt (fun y => x-y) (-(ContinuousLinearMap.id ℝ R)) t :=
      (hasFDerivAt_id t).const_sub x
    have e := (m.differentiable (by simp) (x-t)).hasFDerivAt.comp t dt
    change fderiv ℝ (ρ ∘ (fun y => x-y)) t (axis i) = _
    rw [e.fderiv]
    simp
  have ibp := h.parts i _ reflect c'
  simp_rw [eq, mul_neg] at ibp
  rw [integral_neg, neg_neg] at ibp
  unfold partialD regularize
  rw [meanEq, meanEq, diff.fderiv, convolution_eq_swap, ContinuousLinearMap.integral_apply hi,
    convolution_eq_swap]
  have eq' (t : R) :
      ((L.precompL R) (fderiv ℝ ρ (x-t)) (u t)) (axis i) =
        u t * (fderiv ℝ ρ (x-t)) (axis i) := by
    rw [ContinuousLinearMap.precompL_apply, mul_comm]; rfl
  have rhs (t : R) : L (ρ (x-t)) (d i t) = d i t * ρ (x-t) := by rw [mul_comm]; rfl
  exact (integral_congr_ae (Eventually.of_forall eq')).trans
    (ibp.symm.trans (integral_congr_ae (Eventually.of_forall rhs)).symm)

theorem eventually_interior (o : IsOpen Ω) (c : IsCompact K) (s : K ⊆ Ω)
    (h : Square u) (supp : Function.support u ⊆ K) :
    ∀ᶠ j in atTop, Interior Ω (regularize u j) := by
  obtain ⟨ε, hε, sub⟩ := c.exists_thickening_subset_open o s
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with j hj
  let r : ℝ≥0 := ⟨radius j, by unfold radius; positivity⟩
  have support : tsupport (regularize u j) ⊆ cthickening (r:ℝ) K := by
    apply closure_minimal _ isClosed_cthickening
    intro x hx
    by_contra hn
    apply hx
    apply integral_eq_zero_of_ae
    filter_upwards [inRadius n j] with z hz
    change u (x - z) = 0
    by_contra ne
    apply hn
    apply thickening_subset_cthickening
    exact mem_thickening_iff.mpr ⟨x-z, supp ne, by
      rw [dist_eq_norm, sub_sub_cancel]
      exact (dist_zero_right z).symm.trans_lt (mem_ball.mp hz)⟩
  exact ⟨smooth (h.memLp.locallyIntegrable (by norm_num)) j,
    c.cthickening.of_isClosed_subset (isClosed_tsupport _) support,
    support.trans ((cthickening_subset_thickening (δ₁ := r) hj K).trans sub)⟩

theorem WeakJet.interior_mem (o : IsOpen Ω) (c : IsCompact K) (s : K ⊆ Ω)
    (h : WeakJet u d) (supp : Function.support u ⊆ K) :
    h.pair ∈ dirichlet Ω := by
  let v : ℕ → Jet R := fun j =>
    ((regularize_square h.state j).asLp, fun i => (regularize_square (h.deriv i) j).asLp)
  have lim : Tendsto v atTop (𝓝 h.pair) := (regularize_limit h.state).prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => regularize_limit (h.deriv i))
  apply isClosed_closure.mem_of_tendsto lim
  filter_upwards [eventually_interior o c s h.state supp] with j hj
  have eq : v j = jet hj := by
    apply Prod.ext
    · rfl
    · funext i
      apply Lp.ext
      refine (regularize_square (h.deriv i) j).coe_asLp.trans (EventuallyEq.trans ?_
        (partialD_interior hj i).square.coe_asLp.symm)
      rw [h.regularize_partial]
  rw [eq]
  exact jet_mem hj

/-- If a compact support can be shifted into Ω by arbitrarily small
translations, translate first and then apply the interior result. -/
theorem WeakJet.inward_mem (o : IsOpen Ω) (c : IsCompact K)
    (a : R) (inward : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ K, x + t • a ∈ Ω)
    (h : WeakJet u d) (supp : Function.support u ⊆ K) :
    h.pair ∈ dirichlet Ω := by
  have l : Tendsto (fun t : ℝ => t • a) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t • a) := continuous_id.smul continuous_const
    simpa using (hc.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  apply isClosed_closure.mem_of_tendsto (h.translate_limit.comp l)
  filter_upwards [inward] with t ht
  have ck := c.image (continuous_id.add (continuous_const (y := t • a)))
  apply WeakJet.interior_mem o ck (image_subset_iff.mpr ht) (h.translateBy (t • a))
  intro x hx
  exact ⟨x - t • a, supp (show u (x-t • a) ≠ 0 from hx), sub_add_cancel x _⟩

#print axioms WeakJet.inward_mem

end NonLocalLib.Application.N2
