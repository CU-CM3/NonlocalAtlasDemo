module

public import NonLocalLib.Application.P4Rigid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P4 · Obtaining a first estimate on a ball

The first moments of the orthogonal field form a symmetric matrix.
After separating variables this forces the cross term to be
nonnegative. The connected-body estimate then applies.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ## Finite expansion of the displacement tested along a bond -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}
variable {a : V → ℝ} {r : ℝ} {W X : Set V}

abbrev Col := Option Axis

/-- Pair with the other endpoint in homogeneous coordinates. -/
def leftCol (u : V → V) : Col → V → ℝ
  | none => fun x => -⟪u x,x⟫
  | some i => fun x => (u x) i

def rightCol : Col → V → ℝ
  | none => fun _ => 1
  | some i => fun x => x i

def oneSide (u : V → V) (x y : V) := ⟪u x,y-x⟫

theorem dyad_sum (u : V → V) (x y : V) :
    oneSide u x y = ∑ i : Col, leftCol u i x * rightCol i y := by
  rw [oneSide,inner_sub_right,Fintype.sum_option]
  have he : ⟪u x,y⟫ = ∑ i, u x i * y i := by
    simp [PiLp.inner_apply,mul_comm]
  rw [he]
  simp only [leftCol,rightCol,mul_one,sub_eq_add_neg,add_comm]

theorem coord_mem (hu : MemLp u 2 (dom W)) (i : Axis) :
    MemLp (fun x => (u x) i) 2 (dom W) := by
  have he : (fun x => (u x) i) = fun x => ⟪u x,axis i⟫ := funext fun _ => (inner_axis ..).symm
  rw [he]
  refine hu.of_le (hu.aestronglyMeasurable.inner aestronglyMeasurable_const) ?_
  filter_upwards with x
  have hn : ‖axis i‖ = 1 := by simp [axis]
  simpa only [hn,mul_one] using norm_inner_le_norm (𝕜:=ℝ) (u x) (axis i)

theorem right_mem (hb : Bornology.IsBounded W) (i : Col) : MemLp (rightCol i) 2 (dom W) := by
  have : IsFiniteMeasure (dom W) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  cases i with
  | none => exact memLp_const 1
  | some i => exact coord_mem (continuous_sq hb (continuous_id : Continuous (id : V → V))) i

theorem left_mem (hb : Bornology.IsBounded W) (ho : IsOpen W)
    (hu : MemLp u 2 (dom W)) (i : Col) : MemLp (leftCol u i) 2 (dom W) := by
  cases i with
  | some i => exact coord_mem hu i
  | none =>
    obtain ⟨D,hD⟩ := hb.exists_norm_le
    refine (hu.norm.const_mul D).of_le
      (hu.aestronglyMeasurable.inner continuous_id.aestronglyMeasurable).neg ?_
    filter_upwards [ae_restrict_mem (μ:=volume) ho.measurableSet] with x hx
    change ‖-⟪u x,x⟫‖ ≤ ‖D * ‖u x‖‖
    rw [norm_neg,Real.norm_eq_abs (D * ‖u x‖)]
    exact (norm_inner_le_norm ..).trans ((mul_le_mul_of_nonneg_left (hD x hx)
      (norm_nonneg _)).trans ((mul_comm ..).trans_le (le_abs_self _)))

def entry (W : Set V) (u : V → V) (i j : Col) :=
  ∫ x in W, leftCol u i x * rightCol j x

theorem entry_nonneg (hb : Bornology.IsBounded W) (ho : IsOpen W)
    (hu : MemLp u 2 (dom W)) (hg : gauged W u) (i j : Col) :
    0 ≤ entry W u i j * entry W u j i := by
  have hc (i : Axis) : entry W u (some i) none = 0 := by
    simpa [entry,leftCol,rightCol,rigidTest,inner_axis] using hg (.inl i)
  rcases i with _|i <;> rcases j with _|j
  · exact mul_self_nonneg _
  · simp [hc]
  · simp [hc]
  have he : entry W u (some i) (some j) = entry W u (some j) (some i) := by
    have h := hg (.inr (i,j))
    simp only [rigidTest,inner_sub_right,real_inner_smul_right,inner_axis] at h
    have hi : Integrable (fun x => x j * u x i) (dom W) :=
      (right_mem hb (some j)).integrable_mul (left_mem hb ho hu (some i))
    have hj : Integrable (fun x => x i * u x j) (dom W) :=
      (right_mem hb (some i)).integrable_mul (left_mem hb ho hu (some j))
    rw [integral_sub hi hj,sub_eq_zero] at h
    simpa only [entry,leftCol,rightCol,mul_comm] using h
  rw [he]
  exact mul_self_nonneg _

#print axioms dyad_sum
#print axioms coord_mem
#print axioms right_mem
#print axioms left_mem
#print axioms entry_nonneg

end

/-! ## The sign of the integrated cross term on a ball -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}
variable {a : V → ℝ} {r : ℝ} {W X : Set V}

def pairTerm (u : V → V) (i j : Col) (z : V × V) : ℝ :=
  (leftCol u i z.1 * rightCol j z.1) * (leftCol u j z.2 * rightCol i z.2)

theorem pair_int (hb : Bornology.IsBounded W) (ho : IsOpen W)
    (hu : MemLp u 2 (dom W)) (i j : Col) :
    Integrable (pairTerm u i j) ((dom W).prod (dom W)) :=
  ((left_mem hb ho hu i).integrable_mul (right_mem hb j)).mul_prod
    ((left_mem hb ho hu j).integrable_mul (right_mem hb i))

theorem cross_expansion (u : V → V) (z : V × V) :
    oneSide u z.1 z.2 * oneSide u z.2 z.1 =
      ∑ i : Col, ∑ j : Col, pairTerm u i j z := by
  rw [dyad_sum,dyad_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold pairTerm
  ring

def cross (u : V → V) (z : V × V) : ℝ := oneSide u z.1 z.2 * oneSide u z.2 z.1

theorem cross_int (hb : Bornology.IsBounded W) (ho : IsOpen W)
    (hu : MemLp u 2 (dom W)) : Integrable (cross u) ((dom W).prod (dom W)) := by
  rw [show cross u = _ from funext (cross_expansion u)]
  exact integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => pair_int hb ho hu i j

/-- Orthogonality to translations annihilates the off-diagonal terms
involving the constant column. The rotational moments are symmetric.
Thus the integrated cross term is a sum of nonnegative products. -/
theorem cross_nonneg (hb : Bornology.IsBounded W) (ho : IsOpen W)
    (hu : MemLp u 2 (dom W)) (hg : gauged W u) :
    0 ≤ ∫ z, cross u z ∂(dom W).prod (dom W) := by
  have : IsFiniteMeasure (dom W) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hi (i : Col) : Integrable (fun z => ∑ j : Col, pairTerm u i j z)
      ((dom W).prod (dom W)) :=
    integrable_finsetSum _ fun j _ => pair_int hb ho hu i j
  rw [show cross u = _ from funext (cross_expansion u),integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_nonneg
  intro i _
  rw [integral_finsetSum _ (fun j _ => pair_int hb ho hu i j)]
  apply Finset.sum_nonneg
  intro j _
  unfold pairTerm
  rw [integral_prod_mul (fun x => leftCol u i x * rightCol j x)
    (fun y => leftCol u j y * rightCol i y)]
  exact entry_nonneg hb ho hu hg i j

theorem patch_point (H : Material s w κ η) {x y : V} (hx : x ∈ s) (hy : y ∈ s)
    (hd : dist x y ≤ H.r) (u : V → V) :
    sample H.r x (u x) y + 2 * cross u (x,y) ≤
      H.r ^ 2 / H.l * (w x y * projected u x y ^ 2) := by
  have he : oneSide u x y + oneSide u y x = -(projected u x y * dist x y) := by
    rw [projected_dist,inner_sub_left,oneSide,oneSide,← neg_sub (y) x,inner_neg_right]
    ring
  have hl : H.r ^ 2 ≤ H.r ^ 2 / H.l * w x y :=
    (div_mul_cancel₀ (H.r ^ 2) H.rows.lower_pos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left (H.rows.strong x hx y hy hd)
        (div_nonneg (sq_nonneg _) H.rows.lower_pos.le))
  calc
    _ ≤ (oneSide u x y + oneSide u y x) ^ 2 := by
      have ha : sample H.r x (u x) y ≤ oneSide u x y ^ 2 := sample_le ..
      change _ + 2 * (oneSide u x y * oneSide u y x) ≤ _
      nlinarith only [ha,sq_nonneg (oneSide u y x)]
    _ ≤ _ := by
      rw [he,neg_sq,mul_pow,← mul_assoc,mul_comm (projected u x y ^ 2)]
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ dist_nonneg hd 2).trans hl)
        (sq_nonneg _)

#print axioms pair_int
#print axioms cross_expansion
#print axioms cross_int
#print axioms cross_nonneg
#print axioms patch_point

end

/-! ## Uniform estimate for the projected representative on one patch -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}
variable {a : V → ℝ} {r : ℝ} {W X : Set V}

theorem patch_row (H : Material s w κ η) (hw : W ⊆ s) (ho : IsOpen W)
    (hd : ∀ x ∈ W, ∀ y ∈ W, dist x y ≤ H.r) {x : V} (hx : x ∈ W)
    (hq : Integrable (fun y => w x y * projected u x y ^ 2) (dom s))
    (hc : Integrable (fun y => cross u (x,y)) (dom W)) :
    (∫ y in W, sample H.r x (u x) y) + 2 * (∫ y in W, cross u (x,y)) ≤
      H.r ^ 2 / H.l * strain (dom s) w (projected u) x := by
  have hd' : Damping W (fun _ => 1) :=
    ⟨aestronglyMeasurable_const,fun _ => one_pos,fun _ => le_rfl⟩
  have hj : Integrable (sample H.r x (u x)) (dom W) := by
    simpa only [one_mul] using sample_integrable hd' (H.rows.bounded.subset hw)
      H.rows.range_pos x (u x)
  have hm := Measure.restrict_mono_set (volume : Measure V) hw
  have ht := setIntegral_mono_on (hj.add (hc.const_mul 2))
    ((hq.mono_measure hm).const_mul (H.r ^ 2 / H.l)) ho.measurableSet
    (fun y hy => patch_point H (hw hx) (hw hy) (hd x hx y hy) u)
  simp only [Pi.add_apply,integral_add hj (hc.const_mul _),integral_const_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (integral_mono_measure hm
    (ae_of_all _ fun y => mul_nonneg (H.nn x y) (sq_nonneg _)) hq)
    (div_nonneg (sq_nonneg _) H.rows.lower_pos.le))

/-- Orthogonality only on W fixes the translation and rotation.
No coercivity assumption on the body or on W enters this estimate. -/
theorem patch_control (H : Material s w κ η) (hw : W ⊆ s) (ho : IsOpen W)
    (hd : ∀ x ∈ W, ∀ y ∈ W, dist x y ≤ H.r) :
    Controlled s w (gauged W) W := by
  have hb := H.rows.bounded.subset hw
  have := H.rows.finite
  have : IsFiniteMeasure (dom W) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hd' : Damping W (fun _ => 1) :=
    ⟨aestronglyMeasurable_const,fun _ => one_pos,fun _ => le_rfl⟩
  obtain ⟨c,hc,h⟩ := sample_frame hd' ho hb H.rows.range_pos hb.isCompact_closure (by
    intro x hx
    obtain ⟨y,hy,hh⟩ := Metric.mem_closure_iff.mp hx _ H.rows.range_pos
    exact ⟨y,hy,mem_ball.mpr ((dist_comm y x).trans_lt hh)⟩)
  simp only [one_mul] at h
  have hp := H.rows.lower_pos
  let D := H.r ^ 2 / H.l
  have hD : 0 ≤ D := div_nonneg (sq_nonneg _) hp.le
  refine ⟨hw,D / c,div_nonneg hD hc.le,fun u hg hu => ?_⟩
  have hm := Measure.restrict_mono_set (volume : Measure V) hw
  have hu' := hu.mono_measure hm
  have hi := cross_int hb ho hu'
  have hx := (integrable_prod_iff hi.aestronglyMeasurable).mp hi
  have he := jump_integrable H hu
  have hj : Integrable (strain (dom s) w (projected u)) (dom s) := he.integral_prod_left
  have hr : FiniteRows s w u := ((integrable_prod_iff he.aestronglyMeasurable).mp he).1
  have he' := (hj.mono_measure hm).const_mul D
  have hh := local_sq hu hw
  have ht := integral_mono_ae ((hh.const_mul c).add (hi.integral_prod_left.const_mul 2)) he' (by
    filter_upwards [ae_restrict_mem (μ:=volume) ho.measurableSet,hx.1,
      ae_restrict_of_ae_restrict_of_subset hw hr] with x hw' hx' hr'
    exact (add_le_add (h x (subset_closure hw') (u x)) le_rfl).trans
      (patch_row H hw ho hd hw' hr' hx'))
  simp only [Pi.add_apply,integral_add (hh.const_mul c)
    (hi.integral_prod_left.const_mul 2),integral_const_mul] at ht
  have hcross := cross_nonneg hb ho hu' hg
  rw [integral_prod _ hi] at hcross
  rw [div_mul_eq_mul_div,le_div_iff₀' hc]
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hcross)).trans
    (ht.trans (mul_le_mul_of_nonneg_left
      (integral_mono_measure hm (ae_of_all _ (strain_nonneg H u)) hj) hD))

#print axioms patch_row
#print axioms patch_control

end

/-! ## Nonlocal Korn inequality and equivalent norms in three dimensions -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}

-- claim: P4-result-5@1
/-- P4, Appendix A.2, Lemma 6, the quotient assertion following (31).
The infimum is over the whole space Z. -/
theorem korn_quotient (H : Material s w κ η) (hs : IsConnected s) :
    ∃ c > 0, ∀ u, EnergyClass s w κ η u →
      c * quotientNorm s w κ η u ≤ elasticNorm s w κ η u := by
  obtain ⟨x,hx⟩ := hs.nonempty
  obtain ⟨d,hd,hw⟩ := Metric.isOpen_iff.mp H.rows.opened x hx
  let t := min d (H.r/2)
  have ht : 0 < t := lt_min hd (half_pos H.rows.range_pos)
  have h : Metric.ball x t ⊆ s := (ball_subset_ball (min_le_left ..)).trans hw
  have hl : ∀ y ∈ Metric.ball x t, ∀ z ∈ Metric.ball x t, dist y z ≤ H.r := by
    intro y hy z hz
    have hy' := (mem_ball.mp hy).trans_le (min_le_right d (H.r/2))
    have hz' := (mem_ball.mp hz).trans_le (min_le_right d (H.r/2))
    linarith [dist_triangle_right y z x]
  exact from_representatives H hs isOpen_ball ⟨x,mem_ball_self ht⟩
    (patch_control H h isOpen_ball hl) (gauge_available H hs.nonempty h)

#print axioms korn_quotient

end

end NonLocalLib.Application.P4.Body
