module

public import NonLocalLib.Kernel.SourceForm
public import NonLocalLib.Kernel.Regional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Distributional tests of the first-endpoint volume form

At each displacement one can transfer both differences to a smooth
test by translation. After rescaling, the resulting integrand is
controlled by the finite second moment times the absolute value of
the state. Thus no first moment of the profile is needed. For compact
interior tests the bonds starting outside make no contribution once
the horizon fits inside the support margin.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Set Filter Topology Laplacian
open scoped Classical ContDiff

namespace NonLocalLib.Kernel.SourceForm

open BondScale Isotropic Directional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {u v : E → ℝ} {k : ℝ → ℝ} {δ σ M : ℝ}

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)

theorem by_parts (hu : Square u) (hv : Square v) (s : E) :
    (∫ x, increment univ u s x * increment univ v s x) =
      ∫ x, u x * (2 * v x - v (x + s) - v (x - s)) := by
  let F (a x : E) := -(u x * increment univ v a x)
  have i (a : E) : Integrable (F a) := by
    have inc : Square (increment univ v a) :=
      ⟨(hv.meas MeasurableSet.univ).comp (measurable_const.prodMk measurable_id),
        hv.integrable MeasurableSet.univ a⟩
    exact (hu.product inc).neg
  have eq (x) : increment univ u s x * increment univ v s x = F s x + F (-s) (x + s) := by
    simp only [F, increment, add_neg_cancel_right, mem_univ, and_self, ↓reduceIte]
    ring
  simp_rw [eq]
  rw [integral_add (i s) ((i (-s)).comp_add_right s),
    integral_add_right_eq_self (F (-s)) s, ← integral_add (i s) (i (-s))]
  apply integral_congr_ae
  filter_upwards with x
  simp only [F, increment, mem_univ, and_self, ↓reduceIte, sub_eq_add_neg]
  ring

def tested (k : ℝ → ℝ) (δ : ℝ) (u v : E → ℝ) (z : E) :=
  ∫ x, u x * (k ‖z‖ * difference v x δ z)

theorem rescaled (hu : Square u) (hv : Square v) (k : ℝ → ℝ) (h : 0 < δ) (s : E) :
    scaled (finrank ℝ E) k δ ‖s‖ * (∫ x, increment univ u s x * increment univ v s x) =
      (δ ^ finrank ℝ E)⁻¹ * tested k δ u v (δ⁻¹ • s) := by
  rw [by_parts hu hv, tested, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have scale : ‖δ⁻¹ • s‖ = ‖s‖ / δ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr h).le, div_eq_inv_mul]
  rw [difference, smul_inv_smul₀ h.ne', scale, scaled, pow_add]
  ring

theorem tested_product (p : Profile E k) (b : Horizon.Bounds v M) (h : 0 < δ)
    (hu : Square u) (i : Integrable u) :
    Integrable (fun z : E × E => u z.1 * (k ‖z.2‖ * difference v z.1 δ z.2)) ν := by
  have c := b.smooth.continuous
  have cd : Continuous (fun z : E × E => difference v z.1 δ z.2) := by
    unfold difference
    fun_prop
  have meas := (hu.measurable.comp measurable_fst).mul
    ((p.measurable.comp measurable_snd.norm).mul cd.measurable)
  apply (i.norm.mul_prod (p.finite.const_mul (M * δ + M))).mono' meas.aestronglyMeasurable
  filter_upwards with z
  change ‖u z.1 * (k ‖z.2‖ * difference v z.1 δ z.2)‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (Horizon.difference_bound p b h z.1 z.2) (norm_nonneg _)

theorem smooth_finite (p : Profile E k) (b : Horizon.Bounds v M) (h : 0 < δ)
    (compact : HasCompactSupport v) : FiniteEnergy univ v k δ := by
  have hv := square_of_compact b.smooth.continuous compact
  have i : Integrable v := b.smooth.continuous.integrable_of_hasCompactSupport compact
  have j : Integrable (tested k δ v v) := (tested_product p b h hv i).integral_prod_right
  apply ((j.comp_smul (inv_ne_zero h.ne')).const_mul (δ ^ finrank ℝ E)⁻¹).congr
  filter_upwards with s
  simpa only [shift, sq] using (rescaled hv hv k h s).symm

theorem tested_full (p : Profile E k) (b : Horizon.Bounds v M) (h : 0 < δ)
    (compact : HasCompactSupport v) (hu : Square u) (i : Integrable u)
    (fu : FiniteEnergy univ u k δ) :
    bilinear univ k δ u v = ∫ x, u x * Horizon.diffusion k v δ x := by
  have hv := square_of_compact b.smooth.continuous compact
  rw [bilinear_shift MeasurableSet.univ p h hu hv fu (smooth_finite p b h compact)]
  simp_rw [rescaled hu hv k h]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume _ h.le, smul_eq_mul]
  change (δ ^ finrank ℝ E)⁻¹ * (δ ^ finrank ℝ E * ∫ z, tested k δ u v z) = _
  rw [inv_mul_cancel_left₀ (pow_ne_zero _ h.ne')]
  unfold tested Horizon.diffusion
  simp_rw [← integral_const_mul]
  exact (integral_integral_swap (tested_product p b h hu i)).symm

theorem smooth_trial (s : MeasurableSet Ω) (p : Profile E k) (b : Horizon.Bounds v M)
    (h : 0 < δ) (compact : HasCompactSupport v) (inside : tsupport v ⊆ Ω) :
    Trial Ω k δ v := by
  have hv := square_of_compact b.smooth.continuous compact
  exact ⟨hv, fun x hx => Classical.byContradiction fun nz => hx (inside (subset_tsupport v nz)),
    density_integrable s p h hv (smooth_finite p b h compact)⟩

/-- Removing the first endpoint restriction is valid on smooth interior
tests for small horizons. It need not hold on every trial function. -/
theorem source_eq_full (s : MeasurableSet Ω) (p : Profile E k)
    (m : Regional.Margin Ω v σ) (h : 0 < δ) (small : δ < σ)
    (hu : Square u) (hv : Square v) (fu : FiniteEnergy univ u k δ)
    (fv : FiniteEnergy univ v k δ) :
    sourceBilinear Ω k δ u v = bilinear univ k δ u v := by
  rw [source_integral s p h hu hv fu fv, bilinear_integral MeasurableSet.univ p h hu hv fu fv]
  apply integral_congr_ae
  filter_upwards with z
  unfold paired
  by_cases hx : z ∈ starts Ω
  · rw [indicator_of_mem hx]
  rw [indicator_of_notMem hx]
  obtain ⟨a, x⟩ := z
  change x ∉ Ω at hx
  rw [gradient_product p h]
  rcases le_or_gt ‖a‖ δ with near | far
  · have zero : v x = 0 := Classical.byContradiction fun nz =>
      hx (m.inside x nz x (by simpa using m.pos))
    have other : v (x + a) = 0 := by
      apply Classical.byContradiction
      intro nz
      apply hx (m.inside _ nz x _)
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
      exact near.trans_lt small
    simp [increment, zero, other]
  · simp [scaled, p.cutoff _ ((one_lt_div h).mpr far)]

theorem Trial.tested {a c : ℝ} (hu : Trial Ω k δ u)
    (core : Core k a c) (s : MeasurableSet Ω) (finite : volume Ω ≠ ⊤)
    (p : Profile E k) (b : Horizon.Bounds v M) (compact : HasCompactSupport v)
    (m : Regional.Margin Ω v σ) (h : 0 < δ) (small : δ < σ) :
    sourceBilinear Ω k δ u v = ∫ x in Ω, u x * Horizon.diffusion k v δ x := by
  have full := ((trial_iff core s p h).mp hu).finite
  have i : Integrable u := by
    have eq : Ω.indicator u = u := by
      ext x
      by_cases hx : x ∈ Ω
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx, hu.outside x hx]
    simpa only [eq] using (hu.square.on_finite finite).integrable_indicator s
  rw [source_eq_full s p m h small hu.square (square_of_compact b.smooth.continuous compact)
    full (smooth_finite p b h compact), tested_full p b h compact hu.square i full,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hu.outside x hx])]

theorem square_restricted (s : MeasurableSet Ω) (bounded : Bornology.IsBounded Ω)
    {v : E → ℝ} (cont : Continuous v) : Square (Ω.indicator v) := by
  refine ⟨cont.measurable.indicator s, ?_⟩
  have i : IntegrableOn (fun x => v x ^ 2) Ω :=
    ((cont.pow 2).continuousOn.integrableOn_compact bounded.isCompact_closure).mono_set subset_closure
  apply (i.integrable_indicator s).congr
  filter_upwards with x
  by_cases hx : x ∈ Ω <;> simp [hx]

theorem norm_difference (s : MeasurableSet Ω) (hu : Square (Ω.indicator u))
    (hv : Square (Ω.indicator v)) :
    ‖hu.asLp - hv.asLp‖ = lpNorm (fun x => u x - v x) 2 (volume.restrict Ω) := by
  have eq : Ω.indicator u - Ω.indicator v = Ω.indicator (fun x => u x - v x) := by
    ext x
    by_cases hx : x ∈ Ω <;> simp [hx]
  rw [Square.asLp, Square.asLp, ← MemLp.toLp_sub hu.memLp hv.memLp,
    Lp.norm_toLp, eq, eLpNorm_indicator_eq_eLpNorm_restrict s.nullMeasurableSet,
    toReal_eLpNorm]

variable {r : ℕ → ℝ} {w : ℕ → E → ℝ} {g : Lp ℝ 2 (volume : Measure E)}

theorem test_strong (s : MeasurableSet Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (b : Horizon.Bounds v M) (pos : ∀ n, 0 < r n)
    (lim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => (square_restricted s bounded
      (Horizon.continuous_diffusion p b (pos n))).asLp) atTop
      (𝓝 (square_restricted s bounded (Horizon.continuous_laplacian b).neg).asLp) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr bounded.measure_lt_top.ne
  have gt : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨lim, Eventually.of_forall pos⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp_rw [norm_difference s]
  exact (Horizon.lp_limit p b (volume.restrict Ω) (q := 2) (by norm_num) (by simp)).comp gt

theorem test_limit {a c : ℝ} (core : Core k a c) (o : IsOpen Ω)
    (bounded : Bornology.IsBounded Ω) (p : Profile E k)
    (smooth : ContDiff ℝ ∞ v) (compact : HasCompactSupport v) (inside : tsupport v ⊆ Ω)
    (pos : ∀ n, 0 < r n) (lim : Tendsto r atTop (𝓝 0))
    (tr : ∀ n, Trial Ω k (r n) (w n))
    (sol : Tendsto (fun n => (tr n).square.asLp) atTop (𝓝 g)) :
    Tendsto (fun n => sourceBilinear Ω k (r n) (w n) v) atTop
      (𝓝 (∫ x in Ω, g x * (-(Δ v) x))) := by
  obtain ⟨M, b⟩ := Horizon.bounds smooth compact
  obtain ⟨σ, m⟩ := Regional.margin o compact inside
  have t := sol.inner (𝕜 := ℝ) (test_strong o.measurableSet bounded p b pos lim)
  have restrict (u q : E → ℝ) :
      (∫ x, u x * Ω.indicator q x) = ∫ x in Ω, u x * q x := by
    rw [← integral_indicator o.measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Ω <;> simp [hx]
  simp only [Square.test, test_lp g, restrict, Pi.neg_apply] at t
  apply t.congr'
  filter_upwards [lim.eventually (gt_mem_nhds m.pos)] with n hn
  exact ((tr n).tested core o.measurableSet bounded.measure_lt_top.ne p b compact m (pos n) hn).symm

end NonLocalLib.Kernel.SourceForm
