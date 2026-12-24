module
public import NonLocalLib.Application.P7Energy
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology NonLocalLib.Kernel.Softening NonLocalLib.Kernel.BondHistory
open scoped RealInnerProductSpace NNReal
namespace NonLocalLib.Application.P7.Account

/-!
# P7 · Work along a single bond

We differentiate the primitive of the printed scalar law, including
at collapse. The damage factor is only differentiated almost everywhere.
In particular no differentiability of the running maximum is assumed.
-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s t T : ℝ} {K : ℝ≥0} (q : Thresholds)

def primitive (x : ℝ) := ∫ r in (0:ℝ)..x, q.force r

theorem forceContinuous : Continuous q.force := by
  have h : LipschitzWith ⟨q.slope,q.slope_pos.le⟩ q.force := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq] using! q.force_change x y
  exact h.continuous

theorem dp (x : ℝ) : HasDerivAt (primitive q) (q.force x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((forceContinuous q).intervalIntegrable _ _)
    ((forceContinuous q).stronglyMeasurableAtFilter _ _)
    (forceContinuous q).continuousAt

theorem flat {x : ℝ} (hx : x ≤ q.a) : primitive q x = primitive q q.a := by
  have i := intervalIntegral.integral_add_adjacent_intervals
    ((forceContinuous q).intervalIntegrable 0 x (μ := volume))
    ((forceContinuous q).intervalIntegrable x q.a)
  rw [intervalIntegral.integral_of_le hx] at i
  have e : ∫ r in Ioc x q.a, q.force r = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact q.force_below hr.2
  rw [e,add_zero] at i
  exact i

theorem radialDerivative {z : ℝ → E} {v : E} {r : ℝ}
    (dz : HasDerivAt z v r) :
    HasDerivAt (fun t => primitive q (stretch (z t))) ⟪radial q (z r),v⟫ r := by
  by_cases e : z r = 0
  · have h : stretch (z r) < q.a := by simpa [stretch,e] using q.floor
    have c : ContinuousAt (fun t => stretch (z t)) r :=
      dz.continuousAt.norm.sub continuousAt_const
    have s : radial q (z r) = 0 := by simp [radial,q.force_below h.le]
    rw [s,inner_zero_left]
    apply (hasDerivAt_const r (primitive q q.a)).congr_of_eventuallyEq
    filter_upwards [c.eventually (gt_mem_nhds h)] with t ht
    exact flat q ht.le
  have n := norm_ne_zero_iff.mpr e
  have h := dz.norm_sq.sqrt (pow_ne_zero 2 n)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  have d : HasDerivAt (fun t => stretch (z t)) (2 * ⟪z r,v⟫ / (2*‖z r‖)) r :=
    h.sub_const 1
  rw [show ⟪radial q (z r),v⟫ = q.force (stretch (z r)) *
      (2 * ⟪z r,v⟫ / (2*‖z r‖)) by
    simp only [radial,axis,real_inner_smul_left]
    field_simp]
  exact (dp q (stretch (z r))).comp r d

private theorem peak_control {f : ℝ → ℝ} (cf : Continuous f)
    (h : LipschitzOnWith K f (Icc 0 T)) {x y : ℝ} (hx : x ∈ Icc 0 T)
    (hy : y ∈ Icc 0 T) (e : x ≤ y) :
    dist (P7Energy.peak f x) (P7Energy.peak f y) ≤ K * dist x y := by
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (P7Energy.history cf e)),
    Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr e),neg_sub,neg_sub,sub_le_iff_le_add]
  simp only [P7Energy.peak,max_eq_right hx.1,max_eq_right hy.1]
  have hi (z : ℝ) (hz : z ∈ Icc 0 x) : f z ≤ sSup (f '' Icc 0 x) :=
    le_csSup (isCompact_Icc.bddAbove_image cf.continuousOn) (mem_image_of_mem _ hz)
  apply csSup_le ((nonempty_Icc.mpr hy.1).image _)
  rintro _ ⟨z,hz,rfl⟩
  rcases le_total z x with h'|h'
  · exact (hi z ⟨hz.1,h'⟩).trans (le_add_of_nonneg_left
      (mul_nonneg K.coe_nonneg (sub_nonneg.mpr e)))
  have r := h.dist_le_mul z ⟨hz.1,hz.2.trans hy.2⟩ x hx
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h')] at r
  exact (sub_le_iff_le_add.mp ((le_abs_self _).trans r)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub hz.2 le_rfl) K.coe_nonneg) (hi x (right_mem_Icc.mpr hx.1)))

def weakening (z : ℝ → E) (r : ℝ) :=
  q.damage (P7Energy.peak (fun t => stretch (z t)) r)

omit [InnerProductSpace ℝ E] in
theorem stretchLip {z : ℝ → E} (h : LipschitzOnWith K z (Icc 0 T)) :
    LipschitzOnWith K (fun t => stretch (z t)) (Icc 0 T) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simpa only [stretch,Real.dist_eq,sub_sub_sub_cancel_right] using h.norm.dist_le_mul x hx y hy

omit [InnerProductSpace ℝ E] in
theorem weakeningLip {z : ℝ → E} (c : Continuous z)
    (h : LipschitzOnWith K z (Icc 0 T)) :
    LipschitzOnWith (⟨q.loss,q.loss_pos.le⟩*K) (weakening q z) (Icc 0 T) := by
  let f := fun t => stretch (z t)
  have cf : Continuous f := c.norm.sub continuous_const
  have hp : LipschitzOnWith K (P7Energy.peak f) (Icc 0 T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rcases le_total x y with e|e
    · exact peak_control cf (stretchLip h) hx hy e
    rw [dist_comm,dist_comm x]
    exact peak_control cf (stretchLip h) hy hx e
  have ql : LipschitzWith ⟨q.loss,q.loss_pos.le⟩ q.damage := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq] using! q.damage_change x y
  exact ql.comp_lipschitzOnWith hp

theorem primitiveLip : LipschitzWith ⟨q.bound,q.bound_pos.le⟩ (primitive q) := by
  apply lipschitzWith_of_nnNorm_deriv_le (fun x => (dp q x).differentiableAt)
  intro x
  change ‖deriv (primitive q) x‖ ≤ q.bound
  rw [(dp q x).deriv,Real.norm_eq_abs]
  exact q.force_bound x

def stored (z : ℝ → E) := (fun r => primitive q (stretch (z r))) * weakening q z

theorem bondWork {z v : ℝ → E} (c : Continuous z)
    (h : LipschitzOnWith K z (Icc 0 T))
    (d : ∀ r ∈ Icc 0 T, HasDerivAt z (v r) r)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (a : s ≤ t)
    (i : IntegrableOn (fun r => ⟪radial q (z r), v r⟫ * weakening q z r) (Ioc s t)) :
    stored q z t - stored q z s ≤
      ∫ r in Ioc s t, ⟪radial q (z r), v r⟫ * weakening q z r := by
  have sub : uIcc s t ⊆ Icc 0 T := by
    rw [uIcc_of_le a]
    exact Icc_subset_Icc hs.1 ht.2
  have w := ((weakeningLip q c h).mono sub).absolutelyContinuousOnInterval
  have p := (((primitiveLip q).comp_lipschitzOnWith
    (stretchLip h)).mono sub).absolutelyContinuousOnInterval
  have ac : AbsolutelyContinuousOnInterval (stored q z) s t := p.mul w
  have e := ac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le a] at e
  rw [← e]
  apply integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le a).mp
    ac.intervalIntegrable_deriv) i
  filter_upwards [ae_restrict_of_ae w.ae_differentiableAt,ae_restrict_mem measurableSet_Ioc]
    with r hr hr'
  have u : r ∈ uIcc s t := by rw [uIcc_of_le a]; exact Ioc_subset_Icc_self hr'
  have p' := radialDerivative q (d r (sub u))
  have e' : deriv (stored q z) r = _ := (p'.mul (hr u).hasDerivAt).deriv
  have m : Antitone (weakening q z) := P7Energy.loss q (c.norm.sub continuous_const)
  rw [e']
  exact add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (P7Energy.stored q _) m.deriv_nonpos)

#print axioms bondWork

end NonLocalLib.Application.P7.Account
end
