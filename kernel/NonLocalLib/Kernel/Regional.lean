module

public import NonLocalLib.Kernel.Horizon
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restricting interactions to an open region

The full-space operator and the regional operator agree for all points
once the horizon fits inside the margin around the support. At larger
radii the missing part is controlled by its distance from the support.
This is also the domination needed to justify the principal value.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology Laplacian
open scoped Classical ContDiff

namespace NonLocalLib.Kernel.Regional

open Isotropic Horizon Directional

section Region

variable {E : Type*} [NormedAddCommGroup E] {S : Set E} {v : E → ℝ} {σ : ℝ}

/-- A positive collar around the nonzero values lies in S. -/
structure Margin (S : Set E) (v : E → ℝ) (σ : ℝ) : Prop where
  pos : 0 < σ
  inside : ∀ x, v x ≠ 0 → ∀ y, dist y x < σ → y ∈ S

theorem margin (o : IsOpen S) (compact : HasCompactSupport v) (inside : tsupport v ⊆ S) :
    ∃ σ, Margin S v σ := by
  obtain ⟨σ, pos, sub⟩ := IsCompact.exists_thickening_subset_open compact o inside
  exact ⟨σ, pos, fun x hx y hy =>
    sub (mem_thickening_iff.mpr ⟨x, subset_tsupport v hx, hy⟩)⟩

def edge (S : Set E) (v : E → ℝ) (x y : E) : ℝ :=
  if y ∈ S then v x - v y else 0

theorem Margin.edge_eq (m : Margin S v σ) {x y : E} (close : dist y x < σ) :
    edge S v x y = v x - v y := by
  unfold edge
  split
  · rfl
  · rename_i hy
    have xzero : v x = 0 := Classical.byContradiction fun hx => hy (m.inside x hx y close)
    have yzero : v y = 0 := Classical.byContradiction fun h => hy (m.inside y h y (by simpa using m.pos))
    rw [xzero, yzero, sub_self]

end Region

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Set E} {k : ℝ → ℝ} {v : E → ℝ} {M h σ : ℝ}

/-- One direction in normalized displacement coordinates. -/
def row (S : Set E) (k : ℝ → ℝ) (v : E → ℝ) (h : ℝ) (x z : E) :=
  k ‖z‖ * edge S v x (x + h • z) / h ^ 2

def action (S : Set E) (k : ℝ → ℝ) (v : E → ℝ) (h : ℝ) (x : E) :=
  ∫ z, row S k v h x z + row S k v h x (-z)

theorem row_meas (s : MeasurableSet S) (p : Profile E k) (b : Bounds v M)
    (h : ℝ) (x : E) : Measurable (row S k v h x) := by
  have trans : Measurable (fun z => x + h • z) := by fun_prop
  have ed : Measurable (edge S v x) :=
    Measurable.ite s (measurable_const.sub b.smooth.continuous.measurable) measurable_const
  exact ((p.measurable.comp measurable_norm).mul (ed.comp trans)).div measurable_const

theorem row_bound (p : Profile E k) (b : Bounds v M) (S : Set E) (h : ℝ) (x z : E) :
    |row S k v h x z| ≤ (2 * M / h ^ 2) * k ‖z‖ := by
  have pos := p.nonneg _ (norm_nonneg z)
  have ed : |edge S v x (x + h • z)| ≤ 2 * M := by
    unfold edge
    split
    · exact (abs_sub _ _).trans ((add_le_add (b.value x) (b.value _)).trans_eq (two_mul _).symm)
    · rw [abs_zero]
      exact mul_nonneg zero_le_two b.nonneg
  rw [row, abs_div, abs_mul, abs_of_nonneg (sq_nonneg h), abs_of_nonneg pos,
    div_mul_eq_mul_div, mul_comm (2 * M)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ed pos) (sq_nonneg _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem near (m : Margin S v σ) (k : ℝ → ℝ) (hh : 0 < h) (x z : E)
    (small : h * ‖z‖ < σ) :
    row S k v h x z + row S k v h x (-z) = k ‖z‖ * difference v x h z := by
  have close (w : E) (eq : ‖w‖ = ‖z‖) : dist (x + h • w) x < σ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh.le, eq]
    exact small
  rw [row, row, m.edge_eq (close z rfl), m.edge_eq (close (-z) (norm_neg _)),
    norm_neg, smul_neg, ← sub_eq_add_neg, difference]
  ring

theorem majorant (p : Profile E k) (b : Bounds v M) (m : Margin S v σ)
    (hh : 0 < h) (x z : E) :
    ‖row S k v h x z + row S k v h x (-z)‖ ≤
      (M * h + M + 4 * M / σ ^ 2) * (k ‖z‖ * ‖z‖ ^ 2) := by
  have pos := p.nonneg _ (norm_nonneg z)
  have hm := b.nonneg
  have hs := m.pos
  have mom := mul_nonneg pos (sq_nonneg ‖z‖)
  rcases lt_or_ge (h * ‖z‖) σ with small | large
  · rw [near m k hh _ _ small]
    exact (difference_bound p b hh x z).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) mom)
  rw [Real.norm_eq_abs]
  apply le_trans (abs_add_le _ _)
  have minus := row_bound p b S h x (-z)
  rw [norm_neg] at minus
  apply le_trans (add_le_add (row_bound p b S h x z) minus)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity : 0 ≤ M * h + M)) mom)
  have sq := pow_le_pow_left₀ hs.le large 2
  field_simp
  linarith only [mul_le_mul_of_nonneg_left sq (mul_nonneg hm pos)]

theorem integrable (s : MeasurableSet S) (p : Profile E k)
    (b : Bounds v M) (m : Margin S v σ) (hh : 0 < h) (x : E) :
    Integrable (fun z => row S k v h x z + row S k v h x (-z)) := by
  have meas := row_meas s p b h x
  exact (p.finite.const_mul (M * h + M + 4 * M / σ ^ 2)).mono'
    ((meas.add (meas.comp measurable_neg)).aestronglyMeasurable)
    (Eventually.of_forall (majorant p b m hh x))

theorem uniform (p : Profile E k) (b : Bounds v M) (m : Margin S v σ)
    (hh : 0 < h) (small : h ≤ 1) (x : E) :
    |action S k v h x| ≤ (2 * M + 4 * M / σ ^ 2) * finrank ℝ E := by
  rw [action, ← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le
    (p.finite.const_mul (M * h + M + 4 * M / σ ^ 2))
    (Eventually.of_forall (majorant p b m hh x)))
  rw [integral_const_mul, p.normalized]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [mul_le_of_le_one_right b.nonneg small]) (Nat.cast_nonneg _)

theorem coincide (p : Profile E k) (m : Margin S v σ)
    (hh : 0 < h) (small : h < σ) :
    action S k v h = diffusion k v h := by
  funext x
  apply integral_congr_ae
  filter_upwards with z
  rcases le_or_gt ‖z‖ 1 with short | long
  · exact near m k hh x z ((mul_le_of_le_one_right hh.le short).trans_lt small)
  · simp [row, p.cutoff _ long]

/-- A spherical exclusion, in displacement coordinates. -/
def cut (F : E → ℝ) (ε : ℝ) (z : E) := if ε < ‖z‖ then F z else 0

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem cut_meas {F : E → ℝ} (m : Measurable F) (ε : ℝ) :
    Measurable (cut F ε) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_norm) m measurable_const

theorem cut_integrable (p : Profile E k) {F : E → ℝ} (meas : Measurable F)
    {C : ℝ} (pos : 0 ≤ C) (upper : ∀ z, |F z| ≤ C * k ‖z‖) {ε : ℝ} (hε : 0 < ε) :
    Integrable (cut F ε) := by
  apply (p.finite.const_mul (C / ε ^ 2)).mono' (cut_meas meas ε).aestronglyMeasurable
  filter_upwards with z
  have nonneg := p.nonneg _ (norm_nonneg z)
  rw [Real.norm_eq_abs, cut]
  split
  · rename_i hz
    apply (upper z).trans
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hz.le 2) (mul_nonneg pos nonneg)
  · rw [abs_zero]
    exact mul_nonneg (by positivity) (mul_nonneg nonneg (sq_nonneg _))

theorem paired (s : MeasurableSet S) (p : Profile E k) (b : Bounds v M)
    (h : ℝ) (x : E) {ε : ℝ} (hε : 0 < ε) :
    2 * (∫ z, cut (row S k v h x) ε z) =
      ∫ z, cut (fun w => row S k v h x w + row S k v h x (-w)) ε z := by
  have pos : 0 ≤ 2 * M / h ^ 2 := div_nonneg (mul_nonneg zero_le_two b.nonneg) (sq_nonneg _)
  have meas := row_meas s p b h x
  have hi := cut_integrable p meas pos (row_bound p b S h x) hε
  have neg := cut_integrable p (meas.comp measurable_neg) pos
    (fun z => by simpa only [Function.comp_apply, norm_neg] using row_bound p b S h x (-z)) hε
  have eq : cut (row S k v h x ∘ Neg.neg) ε = fun z => cut (row S k v h x) ε (-z) := by
    funext z
    simp only [cut, norm_neg, Function.comp_apply]
  rw [eq] at neg
  rw [two_mul]
  let R := LinearIsometryEquiv.neg ℝ (E := E)
  have change : (∫ z, cut (row S k v h x) ε (-z)) = ∫ z, cut (row S k v h x) ε z :=
    R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding _
  conv_lhs => rhs; rw [← change]
  rw [← integral_add hi neg]
  apply integral_congr_ae
  filter_upwards with z
  simp only [cut, norm_neg]
  split <;> simp

/-- Physical coordinates, with the original horizon scaling and exclusion
of the ball of radius ε about the evaluation point. -/
def truncated (S : Set E) (k : ℝ → ℝ) (v : E → ℝ) (h : ℝ) (x : E) (ε : ℝ) :=
  ∫ y : E, if ε < ‖y - x‖ then
    2 * k (‖y - x‖ / h) * edge S v x y / h ^ (finrank ℝ E + 2) else 0

theorem rescale (S : Set E) (k : ℝ → ℝ) (v : E → ℝ) (hh : 0 < h) (x : E) (ε : ℝ) :
    truncated S k v h x ε = 2 * ∫ z, cut (row S k v h x) (ε / h) z := by
  rw [truncated, ← integral_add_left_eq_self _ x]
  let F := cut (row S k v h x) (ε / h)
  calc
    _ = ∫ z : E, (2 / h ^ finrank ℝ E) * F (h⁻¹ • z) := by
      apply integral_congr_ae
      filter_upwards with z
      have scale : ‖h⁻¹ • z‖ = ‖z‖ / h := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hh).le, div_eq_inv_mul]
      simp only [add_sub_cancel_left, F, cut, row, scale, smul_inv_smul₀ hh.ne',
        div_lt_div_iff_of_pos_right hh]
      split
      · rw [pow_add]
        ring
      · simp
    _ = _ := by
      rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume F hh.le,
        smul_eq_mul]
      change 2 / h ^ finrank ℝ E * (h ^ finrank ℝ E * ∫ z, F z) = 2 * ∫ z, F z
      field_simp

theorem principal_value (s : MeasurableSet S) (p : Profile E k)
    (b : Bounds v M) (m : Margin S v σ) (hh : 0 < h) (x : E) :
    Tendsto (truncated S k v h x) (𝓝[>] 0) (𝓝 (action S k v h x)) := by
  let F (z : E) := row S k v h x z + row S k v h x (-z)
  have fm : Measurable F := (row_meas s p b h x).add ((row_meas s p b h x).comp measurable_neg)
  have hi : Integrable F := integrable s p b m hh x
  have lim : Tendsto (fun ε => ∫ z, cut F (ε / h) z) (𝓝[>] 0) (𝓝 (∫ z, F z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖F z‖)
      (Eventually.of_forall fun _ => (cut_meas fm _).aestronglyMeasurable) _ hi.norm
    · filter_upwards with z
      apply tendsto_const_nhds.congr'
      rcases eq_or_ne z 0 with rfl | hz
      · have zero : F 0 = 0 := by simp [F, row, edge]
        exact Eventually.of_forall fun ε => by simp [cut, zero]
      · have pos := mul_pos (norm_pos_iff.mpr hz) hh
        filter_upwards [Ioo_mem_nhdsGT pos] with ε hε
        simp only [cut, (div_lt_iff₀ hh).mpr hε.2, ↓reduceIte]
    · filter_upwards with ε
      filter_upwards with z
      unfold cut
      split
      · exact le_rfl
      · rw [norm_zero]
        exact norm_nonneg _
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [rescale S k v hh, paired s p b h x (div_pos hε hh)]

end NonLocalLib.Kernel.Regional
