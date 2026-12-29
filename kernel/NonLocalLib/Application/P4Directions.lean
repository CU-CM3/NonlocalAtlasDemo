module

public import NonLocalLib.Application.P4Density
public import NonLocalLib.Application.P4JumpBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P4 · Control in every direction on a small patch

The compact parameters are the centre and a unit direction. A
positive damping factor first gives membership in L². For the
uniform estimates the weight is set to one.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ## Directional sampling on an open patch -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}

/-- A strictly positive bounded damping can depend on the displacement.
It permits a test of L² regularity without assuming it in advance. -/
structure Damping (s : Set V) (a : V → ℝ) : Prop where
  meas : AEStronglyMeasurable a (dom s)
  pos : ∀ y, 0 < a y
  small : ∀ y, a y ≤ 1

def testDir (r : ℝ) (x e y : V) : ℝ :=
  min (⟪e,y - x⟫ ^ 2) (max (r - dist x y) 0)

theorem dir_bound {r : ℝ} (hr : 0 < r) (x e y : V) : testDir r x e y ∈ Icc 0 r :=
  ⟨le_min (sq_nonneg _) (le_max_right ..),
    (min_le_right ..).trans (max_le (sub_le_self _ dist_nonneg) hr.le)⟩

theorem dir_cont (r : ℝ) (x e : V) : Continuous (testDir r x e) := by
  unfold testDir
  fun_prop

/-- No nonempty open patch is contained in the plane orthogonal to e. -/
theorem off_plane (hs : IsOpen s) (hne : s.Nonempty) (x : V)
    {e : V} (he : ‖e‖ = 1) : ∃ y ∈ s, ⟪e,y-x⟫ ≠ 0 := by
  obtain ⟨z,hz⟩ := hne
  by_cases h : ⟪e,z-x⟫ = 0
  · obtain ⟨t,ht,hb⟩ := Metric.isOpen_iff.mp hs z hz
    refine ⟨z+(t/2) • e,hb ?_,?_⟩
    · rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,he,mul_one,
        Real.norm_of_nonneg (by positivity : 0 ≤ t/2)]
      exact half_lt_self ht
    rw [add_sub_right_comm,inner_add_right,h,zero_add,real_inner_smul_right,
      real_inner_self_eq_norm_sq,he,one_pow,mul_one]
    positivity
  exact ⟨z,hz,h⟩

variable {a : V → ℝ} {r : ℝ}

theorem damped_bound (ha : Damping s a) (hr : 0 < r) (x e y : V) :
    ‖a y * testDir r x e y‖ ≤ r := by
  have h := dir_bound hr x e y
  rw [Real.norm_of_nonneg (mul_nonneg (ha.pos y).le h.1)]
  exact (mul_le_of_le_one_left h.1 (ha.small y)).trans h.2

theorem damped_integrable (ha : Damping s a) (hb : Bornology.IsBounded s)
    (hr : 0 < r) (x e : V) :
    Integrable (fun y => a y * testDir r x e y) (dom s) := by
  have : IsFiniteMeasure (dom s) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact (integrable_const r).mono' (ha.meas.mul (dir_cont r x e).aestronglyMeasurable)
    (ae_of_all _ (damped_bound ha hr x e))

theorem damped_positive (ha : Damping s a) (ho : IsOpen s) (hb : Bornology.IsBounded s)
    (hr : 0 < r) {x e : V} (hx : (s ∩ ball x r).Nonempty) (he : ‖e‖ = 1) :
    0 < ∫ y in s, a y * testDir r x e y := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ (fun y => mul_nonneg (ha.pos y).le (dir_bound hr x e y).1))
    (damped_integrable ha hb hr x e)).mpr
  apply lt_of_lt_of_le _ (measure_mono (μ:=volume) (show Function.support (testDir r x e) ∩ s ⊆
      Function.support (fun y => a y * testDir r x e y) ∩ s from fun y hy =>
        ⟨mul_ne_zero (ha.pos y).ne' hy.1,hy.2⟩))
  apply ((isOpen_ne_fun (dir_cont r x e) continuous_const).inter ho).measure_pos volume
  obtain ⟨y,hy,hd⟩ := off_plane (ho.inter isOpen_ball) hx x he
  have hl : dist x y < r := (dist_comm x y).trans_lt (mem_ball.mp hy.2)
  exact ⟨y, (lt_min (sq_pos_of_ne_zero hd) (lt_max_of_lt_left (sub_pos.mpr hl))).ne',hy.1⟩

#print axioms dir_bound
#print axioms dir_cont
#print axioms off_plane
#print axioms damped_bound
#print axioms damped_integrable
#print axioms damped_positive

end

/-! ## A uniform test over centres and directions -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}
variable {a : V → ℝ} {r : ℝ} {W X : Set V}

/-- Uniformity is simultaneous in the centre and unit direction. -/
theorem patch_uniform (ha : Damping W a) (ho : IsOpen W) (hb : Bornology.IsBounded W)
    (hr : 0 < r) (hc : IsCompact X) (hx : ∀ x ∈ X, (W ∩ ball x r).Nonempty) :
    ∃ c > 0, ∀ x ∈ X, ∀ e : V, ‖e‖ = 1 → c ≤ ∫ y in W, a y * testDir r x e y := by
  let S := sphere (0 : V) 1
  have : CompactSpace (X ×ˢ S : Set (V × V)) :=
    isCompact_iff_compactSpace.mp (hc.prod (isCompact_sphere _ _))
  have : IsFiniteMeasure (dom W) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let F := fun p : (X ×ˢ S : Set (V × V)) =>
    (fun y => a y * testDir r p.val.1 p.val.2 y)
  have h : Continuous (fun p => ∫ y in W, F p y) := by
    apply continuous_of_dominated (F := F)
      (fun p => (damped_integrable ha hb hr _ _).aestronglyMeasurable)
      (fun p => ae_of_all _ (damped_bound ha hr _ _)) (integrable_const r)
    filter_upwards with y
    unfold F testDir
    fun_prop
  obtain ⟨c,hc',hlo⟩ := Kernel.Coercivity.uniform_positive h
    (fun p => damped_positive ha ho hb hr (hx p.val.1 p.property.1)
      (by simpa [S,mem_sphere] using p.property.2))
  refine ⟨c,hc',fun x h' e he => ?_⟩
  exact hlo ⟨(x,e),h',by simpa [S,mem_sphere] using he⟩

def sample (r : ℝ) (x z y : V) : ℝ := ‖z‖ ^ 2 * testDir r x (‖z‖⁻¹ • z) y

theorem sample_le (r : ℝ) (x z y : V) : sample r x z y ≤ ⟪z,y-x⟫ ^ 2 := by
  by_cases h : z = 0
  · simp [h,sample]
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h
  unfold sample testDir
  apply (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)).trans_eq
  rw [real_inner_smul_left,← mul_pow,← mul_assoc,mul_inv_cancel₀ hn,one_mul]

theorem sample_off {x z y : V} (h : r ≤ dist x y) : sample r x z y = 0 := by
  unfold sample testDir
  rw [max_eq_right (sub_nonpos.mpr h),min_eq_right (sq_nonneg _),mul_zero]

theorem sample_integrable (ha : Damping W a) (hb : Bornology.IsBounded W)
    (hr : 0 < r) (x z : V) :
    Integrable (fun y => a y * sample r x z y) (dom W) := by
  simpa only [sample,mul_left_comm (a _) (‖z‖ ^ 2)] using
    (damped_integrable ha hb hr x (‖z‖⁻¹ • z)).const_mul (‖z‖ ^ 2)

/-- A lower frame bound valid also at zero. -/
theorem sample_frame (ha : Damping W a) (ho : IsOpen W) (hb : Bornology.IsBounded W)
    (hr : 0 < r) (hc : IsCompact X) (hx : ∀ x ∈ X, (W ∩ ball x r).Nonempty) :
    ∃ c > 0, ∀ x ∈ X, ∀ z : V, c * ‖z‖ ^ 2 ≤ ∫ y in W, a y * sample r x z y := by
  obtain ⟨c,hc',h⟩ := patch_uniform ha ho hb hr hc hx
  refine ⟨c,hc', fun x h' z => ?_⟩
  by_cases hz : z = 0
  · simp [hz,sample]
  have hn : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖⁻¹),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  simpa only [sample,mul_left_comm (a _) (‖z‖ ^ 2),integral_const_mul,mul_comm c] using
    mul_le_mul_of_nonneg_left (h x h' _ hn) (sq_nonneg ‖z‖)

#print axioms patch_uniform
#print axioms sample_le
#print axioms sample_off
#print axioms sample_integrable
#print axioms sample_frame

end

/-! ## Recovering a displacement near a controlled patch -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}
variable {a : V → ℝ} {r : ℝ} {W X : Set V}

def bondFactor (H : Material s w κ η) := 2 * H.r ^ 2 / H.l

theorem factor_nonneg (H : Material s w κ η) : 0 ≤ bondFactor H :=
  div_nonneg (by positivity) H.rows.lower_pos.le

theorem split_projection (u : V → V) (x y : V) :
    ⟪u x,y-x⟫ ^ 2 ≤ 2 * (projected u x y ^ 2 * dist x y ^ 2) +
      2 * (‖u y‖ ^ 2 * dist x y ^ 2) := by
  have h := abs_real_inner_le_norm (u y) (y-x)
  rw [← dist_eq_norm,dist_comm y x] at h
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow] at h'
  rw [← mul_pow,projected_dist,inner_sub_left]
  nlinarith [sq_nonneg (2 * ⟪u y,y-x⟫ - ⟪u x,y-x⟫)]

theorem sample_upper (H : Material s w κ η) (ha : Damping W a) (hw : W ⊆ s)
    {x y : V} (hx : x ∈ s) (hy : y ∈ W) (u : V → V) :
    a y * sample H.r x (u x) y ≤ bondFactor H * (w x y * projected u x y ^ 2) +
      (2 * H.r ^ 2) * (a y * ‖u y‖ ^ 2) := by
  have hp := (ha.pos y).le
  have hw' := H.nn x y
  have hb := factor_nonneg H
  rcases le_total H.r (dist x y) with h|h
  · rw [sample_off h,mul_zero]
    positivity
  have hl := H.rows.strong x hx y (hw hy) h
  have hd := pow_le_pow_left₀ dist_nonneg h 2
  have ht : a y * (2 * (projected u x y ^ 2 * dist x y ^ 2)) ≤
      bondFactor H * (w x y * projected u x y ^ 2) := by
    refine (mul_le_of_le_one_left (by positivity) (ha.small y)).trans ?_
    rw [← mul_assoc]
    have he : 2 * H.r ^ 2 ≤ bondFactor H * w x y := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hb)
      exact le_of_eq (div_mul_cancel₀ (2 * H.r ^ 2) H.rows.lower_pos.ne').symm
    nlinarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg (projected u x y)),
      mul_le_mul_of_nonneg_right he (sq_nonneg (projected u x y))]
  refine (mul_le_mul_of_nonneg_left ((sample_le ..).trans (split_projection u x y)) hp).trans ?_
  rw [mul_add]
  refine add_le_add ht ?_
  nlinarith only [mul_le_mul_of_nonneg_left hd (mul_nonneg hp (sq_nonneg ‖u y‖))]

/-- The patch integral controls nearby centres. This only needs a finite
weighted patch integral and a finite row at x. -/
theorem spread_row (H : Material s w κ η) (ha : Damping W a)
    (hw : W ⊆ s) (ho : IsOpen W) {x : V} (hx : x ∈ s)
    (he : Integrable (fun y => w x y * projected u x y ^ 2) (dom s))
    (hi : Integrable (fun y => a y * ‖u y‖ ^ 2) (dom W)) :
    (∫ y in W, a y * sample H.r x (u x) y) ≤
      bondFactor H * strain (dom s) w (projected u) x +
      (2 * H.r ^ 2) * (∫ y in W, a y * ‖u y‖ ^ 2) := by
  have hm := Measure.restrict_mono_set (volume : Measure V) hw
  have h' := he.mono_measure hm
  have hb := sample_integrable ha (H.rows.bounded.subset hw) H.rows.range_pos x (u x)
  have h := setIntegral_mono_on hb ((h'.const_mul (bondFactor H)).add
    (hi.const_mul (2 * H.r ^ 2))) ho.measurableSet (fun y hy => sample_upper H ha hw hx hy u)
  simp only [Pi.add_apply,integral_add (h'.const_mul _) (hi.const_mul _),
    integral_const_mul] at h
  apply h.trans
  apply add_le_add _ le_rfl
  exact mul_le_mul_of_nonneg_left
    (integral_mono_measure hm (ae_of_all _ fun y => mul_nonneg (H.nn x y) (sq_nonneg _)) he)
    (factor_nonneg H)

#print axioms factor_nonneg
#print axioms split_projection
#print axioms sample_upper
#print axioms spread_row

end

/-! ## No prior L² hypothesis for the finite-energy class -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}

def damp (u : V → V) (y : V) : ℝ := 1 / (1 + ‖u y‖ ^ 2)

theorem damp_admissible (hu : AEStronglyMeasurable u (dom s)) :
    Damping s (damp u) := by
  refine ⟨?_,fun y => by unfold damp; positivity,fun y => ?_⟩
  · exact (aemeasurable_const.div (aemeasurable_const.add
      (hu.norm.aemeasurable.pow_const 2))).aestronglyMeasurable
  unfold damp
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖u y‖]

theorem damp_finite (H : Material s w κ η) (hu : AEStronglyMeasurable u (dom s)) :
    Integrable (fun y => damp u y * ‖u y‖ ^ 2) (dom s) := by
  have := H.rows.finite
  have ha := damp_admissible hu
  refine (integrable_const (1:ℝ)).mono_nonneg
    (ha.meas.mul (hu.norm.aemeasurable.pow_const 2).aestronglyMeasurable)
    (ae_of_all _ fun y => mul_nonneg (ha.pos y).le (sq_nonneg _)) ?_
  filter_upwards with y
  rw [damp,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

/-- Finite physical energy forces L² regularity. The auxiliary damping
depends on the individual field only in this preliminary membership step.
Uniform quantitative bounds below use no such dependence. -/
theorem energy_memLp (H : Material s w κ η) (hs : s.Nonempty)
    (h : EnergyClass s w κ η u) : MemLp u 2 (dom s) := by
  have := H.rows.finite
  obtain ⟨F⟩ := factors H hs
  have hi := (lower_energy H F h).1
  have ha := damp_admissible h.meas
  have hr := H.rows.range_pos
  obtain ⟨c,hc,hf⟩ := sample_frame ha H.rows.opened H.rows.bounded hr
    H.rows.bounded.isCompact_closure (fun x hx => by
      obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx H.r hr
      exact ⟨y,hy,mem_ball.mpr ((dist_comm y x).trans_lt hd)⟩)
  let B := 2 * H.r ^ 2 * ∫ y in s, damp u y * ‖u y‖ ^ 2
  refine (memLp_two_iff_integrable_sq_norm h.meas).mpr ?_
  refine (((hi.const_mul (bondFactor H)).add (integrable_const B)).div_const c).mono_nonneg
    (h.meas.norm.aemeasurable.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun _ => sq_nonneg _) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet,h.rows] with x hx he
  exact (le_div_iff₀' hc).mpr ((hf x (subset_closure hx) (u x)).trans
    (spread_row H ha (Set.Subset.refl _) H.rows.opened hx he (damp_finite H h.meas)))

#print axioms damp_admissible
#print axioms damp_finite
#print axioms energy_memLp

end

end NonLocalLib.Application.P4.Body
