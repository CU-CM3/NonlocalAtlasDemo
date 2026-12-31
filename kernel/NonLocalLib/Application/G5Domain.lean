module

public import NonLocalLib.Application.G6DirectionalSlices
public import NonLocalLib.Application.G6CloudSampling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G5, finite measures for the continuum functional

The weighted L¹ problem uses Lebesgue measure times ρ on D. For the
chart estimate we take restricted volume, so no probability normalization
or dimension restriction from the empirical sampling theorem enters.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric Module
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Kernel.BondScale (Regular)
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical

section
variable {d : ℕ} {E ι : Type*} [MetricSpace E] [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {D : Set E}
    {e : ι → Grid d ≃ₜ E} {a b L : ℝ}

theorem finite_chart_mass (h : Windows μ D e a b L) {x : E} (hx : x ∈ D)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ L) :
    a / (2*L)^d * t^d ≤ μ.real (ball x t) := by
  rw [h.cover] at hx
  obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hx
  have hp := h.bound
  let s := t / (2*L)
  have hs : 0 < s := by unfold s; positivity
  have hs' : s < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨u,hu,hsub⟩ := box_near hy hs hs'
  have hball : e i '' block u s ⊆ ball (e i y) t := by
    rintro _ ⟨z,hz,rfl⟩
    apply mem_ball.mpr
    refine (h.speed i _ _).trans_lt ((mul_le_mul_of_nonneg_left
      (block_distance u hs.le z hz y hu) hp.le).trans_lt ?_)
    have he : L * s = t / 2 := by unfold s; field_simp
    rw [he]
    linarith
  have hl := (h.volume_control i _ (measurable_block u s) hsub).1
  rw [volume_block u hs.le] at hl
  refine le_trans (le_of_eq ?_) (hl.trans (measureReal_mono hball))
  unfold s
  rw [div_pow]
  ring

#print axioms finite_chart_mass
end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {f : E → ℝ}

local notation "vol" => (volume : Measure E)

/-- No boundary values of the density are used. -/
structure DensityDomain (D : Set E) (μ : Measure E) (ρ : E → ℝ) (a b : ℝ) : Prop where
  nontrivial : Nontrivial E
  domain : IsOpen D
  bounded : Bornology.IsBounded D
  inhabited : D.Nonempty
  boundary : graphBoundary D (finrank ℝ E)
  continuous : ContinuousOn ρ D
  lower : 0 < a
  limits : ∀ x ∈ D, a ≤ ρ x ∧ ρ x ≤ b
  law : μ = volume.withDensity (fun x => ENNReal.ofReal (D.indicator ρ x))

theorem toDomain (h : Region D μ ρ a b) : DensityDomain D μ ρ a b :=
  ⟨h.nontrivial,h.domain,h.bounded,h.connected.nonempty,h.boundary,h.continuous,
    h.lower,h.limits,h.law⟩

theorem DensityDomain.pos (h : DensityDomain D μ ρ a b) : 0 < b := by
  obtain ⟨x,hx⟩ := h.inhabited
  exact h.lower.trans_le ((h.limits x hx).1.trans (h.limits x hx).2)

theorem DensityDomain.cut (h : DensityDomain D μ ρ a b) : Measurable (D.indicator ρ) :=
  h.continuous.measurable_piecewise (g:=fun _ => 0) continuousOn_const
    h.domain.measurableSet

theorem DensityDomain.concentrated (h : DensityDomain D μ ρ a b) : ∀ᵐ x ∂μ, x ∈ D := by
  have he := h.law
  rw [he,ae_withDensity_iff h.cut.ennreal_ofReal]
  exact Eventually.of_forall fun x hx => by
    by_contra hn
    exact hx (by simp [indicator_of_notMem hn])

theorem DensityDomain.density_nn (h : DensityDomain D μ ρ a b) (x : E) : 0 ≤ D.indicator ρ x :=
  indicator_nonneg (fun _ hx => h.lower.le.trans (h.limits _ hx).1) _

theorem DensityDomain.average (h : DensityDomain D μ ρ a b) (u : E → ℝ) :
    (∫ x, u x ∂μ) = ∫ x, D.indicator ρ x * u x := by
  rw [h.law,integral_withDensity_eq_integral_toReal_smul
    h.cut.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.density_nn _),smul_eq_mul]

theorem DensityDomain.weighted (h : DensityDomain D μ ρ a b) {f : E → ℝ} :
    Integrable f μ ↔ Integrable (fun x => D.indicator ρ x * f x) volume := by
  rw [h.law]
  exact weighted_int h.cut h.density_nn

theorem DensityDomain.upper (h : DensityDomain D μ ρ a b) (x : E) : D.indicator ρ x ≤ b := by
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx]
    exact (h.limits x hx).2
  rw [indicator_of_notMem hx]
  exact h.pos.le

theorem DensityDomain.joint_law (h : DensityDomain D μ ρ a b) :
    Measurable (joint D ρ) ∧ (∀ z, 0 ≤ joint D ρ z) ∧
    μ.prod μ = ((vol).prod vol).withDensity (fun z => ENNReal.ofReal (joint D ρ z)) := by
  refine ⟨(h.cut.comp measurable_fst).mul (h.cut.comp measurable_snd),
    fun _ => mul_nonneg (h.density_nn _) (h.density_nn _),?_⟩
  rw [h.law,prod_withDensity h.cut.ennreal_ofReal h.cut.ennreal_ofReal]
  simp only [joint,ENNReal.ofReal_mul (h.density_nn _)]

theorem DensityDomain.lens_meas (h : DensityDomain D μ ρ a b) (k : E) : Measurable (lens D ρ k) :=
  h.cut.mul (h.cut.comp (measurable_id.add measurable_const))

theorem DensityDomain.lens_bounds (h : DensityDomain D μ ρ a b) (k x : E) :
    0 ≤ lens D ρ k x ∧ lens D ρ k x ≤ b^2 := by
  rw [sq]
  exact ⟨mul_nonneg (h.density_nn _) (h.density_nn _),
    mul_le_mul (h.upper _) (h.upper _) (h.density_nn _) h.pos.le⟩

theorem DensityDomain.lens_int (h : DensityDomain D μ ρ a b) (hf : Integrable f volume) (k : E) :
    Integrable (fun x => lens D ρ k x * f x) volume := by
  refine (hf.norm.const_mul (b^2)).mono'
    ((h.lens_meas k).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul,Real.norm_of_nonneg (h.lens_bounds k x).1]
  exact mul_le_mul_of_nonneg_right (h.lens_bounds k x).2 (norm_nonneg _)

theorem DensityDomain.finite (h : DensityDomain D μ ρ a b) : IsFiniteMeasure μ := by
  rw [h.law]
  apply isFiniteMeasure_withDensity
  refine ne_of_lt (lt_of_le_of_lt (lintegral_mono
    (g := D.indicator (fun _ => ENNReal.ofReal b)) ?_) ?_)
  · intro x
    by_cases hx : x ∈ D
    · simp only [indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal (h.limits x hx).2
    simp [hx]
  rw [lintegral_indicator h.domain.measurableSet,setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.bounded.measure_lt_top

theorem DensityDomain.regular (h : DensityDomain D μ ρ a b) : ∃ κ, Regular D D κ := by
  obtain ⟨t,e,ht,hcov,hLip⟩ :=
    h.boundary.finite_cover rfl h.domain h.inhabited h.bounded
  let ν := (vol).restrict D
  have : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    simpa [ν] using h.bounded.measure_lt_top (μ:=vol)
  have hd : densityBounds ν vol D 1 1 := by
    intro S hS hs
    simp [ν,Measure.real,Measure.restrict_apply hS,inter_eq_self_of_subset_left hs]
  obtain ⟨l,u,L,hW⟩ := charts_windows rfl hcov hLip hd
    zero_lt_one zero_lt_one (ae_restrict_mem h.domain.measurableSet) h.bounded
  let c := min (1/2:ℝ) L
  have hp := hW.bound
  have hl := hW.lower
  have hc : 0 < c := by unfold c; positivity
  refine ⟨l / (2*L)^finrank ℝ E * c^finrank ℝ E,h.domain.measurableSet,
    h.domain.measurableSet,h.bounded,Subset.rfl,by positivity,?_⟩
  intro x hx R hR
  have hm : c*R ≤ L := (mul_le_of_le_one_right hc.le hR.2).trans (min_le_right _ _)
  have hs : c*R ≤ R/2 := by
    have := mul_le_mul_of_nonneg_right (show c ≤ 1/2 from min_le_left _ _) hR.1.le
    linarith
  have h1 := finite_chart_mass hW hx (mul_pos hc hR.1) hm
  rw [mul_pow c R,← mul_assoc,Measure.real,Measure.restrict_apply measurableSet_ball,
    inter_comm] at h1
  exact h1.trans (measureReal_mono (inter_subset_inter Subset.rfl (ball_subset_ball hs)))

#print axioms toDomain
#print axioms DensityDomain.pos
#print axioms DensityDomain.cut
#print axioms DensityDomain.concentrated
#print axioms DensityDomain.density_nn
#print axioms DensityDomain.average
#print axioms DensityDomain.weighted
#print axioms DensityDomain.upper
#print axioms DensityDomain.joint_law
#print axioms DensityDomain.lens_meas
#print axioms DensityDomain.lens_bounds
#print axioms DensityDomain.lens_int
#print axioms DensityDomain.finite
#print axioms DensityDomain.regular

section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {m : Measure X} {u : X → ℝ} {p : ℕ} {ε : ℝ}

theorem finite_energy_congr (η : ℝ → ℝ) (d p : ℕ) (r : ℝ) (u v : X → ℝ)
    (h : u =ᵐ[m] v) : energy η m d p r u = energy η m d p r v := by
  unfold energy
  congr 1
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with z hx hy
  simp only [pair,hx,hy]

variable [OpensMeasurableSpace X] [SecondCountableTopology X] [IsFiniteMeasure m]

theorem finite_pair_integrable (h : Profile η) (he : 0 < ε) (hu : MemLp u p m) :
    Integrable (pair η ε p u) (m.prod m) := by
  have hi := ((hu.comp_fst m).sub (hu.comp_snd m)).integrable_norm_pow'
  have hm : Measurable (fun z : X × X => η (dist z.1 z.2 / ε)) :=
    h.decreasing.measurable.comp ((measurable_fst.dist measurable_snd).div_const ε)
  refine (hi.const_mul (η 0)).mono' (hm.aestronglyMeasurable.mul
    hi.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  change ‖η (dist z.1 z.2 / ε) * ‖u z.1 - u z.2‖ ^ p‖ ≤ η 0 * ‖u z.1 - u z.2‖ ^ p
  rw [Real.norm_of_nonneg (mul_nonneg (h.nonneg _) (by positivity))]
  exact mul_le_mul_of_nonneg_right (h.decreasing (by positivity)) (by positivity)

#print axioms finite_energy_congr
#print axioms finite_pair_integrable
end

end NonLocalLib.Application.G5.Variation
