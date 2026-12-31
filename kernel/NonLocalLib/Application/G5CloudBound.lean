module

public import NonLocalLib.Application.G5Domain
public import NonLocalLib.Application.G5Averages
public import NonLocalLib.Application.G5Detours
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G5, from variation to finite-scale compactness

Pass between the sampling law and volume on D, then control larger scales using the positive core of the radial profile.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric Module
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Kernel.BondScale (increment Regular tests tests_finite)
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {D S K A : Set E} {ρ : E → ℝ}
    {a b c : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
    {V : Finset E} {R δ L B M r κ : ℝ} {x h k : E} {u v : E → ℝ}

local notation "vol" => (volume : Measure E)

open NonLocalLib.Kernel.CellAverage

theorem SummableField.sub (hu : SummableField u) (hv : SummableField v) :
    SummableField (fun x => u x - v x) :=
  ⟨hu.measurable.sub hv.measurable,hu.finite.sub hv.finite⟩

omit [IsFiniteMeasure μ] in
theorem same (h : DensityDomain D μ ρ a b) (hu : MemLp u 1 μ) :
    rep D μ u =ᵐ[μ] u := by
  rw [rep,dite_eq_left hu.aestronglyMeasurable]
  filter_upwards [h.concentrated,hu.aestronglyMeasurable.ae_eq_mk] with x hx hy
  rw [indicator_of_mem hx,hy]

omit [IsFiniteMeasure μ] in
theorem rep_integrable (h : DensityDomain D μ ρ a b) (hu : MemLp u 1 μ) :
    SummableField (rep D μ u) := by
  have hm : Measurable (rep D μ u) := by
    rw [rep,dite_eq_left hu.aestronglyMeasurable]
    exact hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator h.domain.measurableSet
  have he := same h hu
  have hi := (h.weighted.mp ((memLp_one_iff_integrable.mp hu).congr he.symm).norm).const_mul a⁻¹
  refine ⟨hm,hi.mono' hm.aestronglyMeasurable ?_⟩
  filter_upwards with x
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx,le_inv_mul_iff₀ h.lower]
    exact mul_le_mul_of_nonneg_right (h.limits _ hx).1 (norm_nonneg _)
  simp [rep_off μ u hx]

omit [IsFiniteMeasure μ] in
theorem from_volume (h : DensityDomain D μ ρ a b) (hu : SummableField u) :
    MemLp u 1 μ ∧ (∫ x, |u x| ∂μ) ≤ b*total u := by
  have hi : ∀ᵐ x ∂volume, ‖D.indicator ρ x * |u x|‖ ≤ b*|u x| := by
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (h.density_nn _) (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_right (h.upper x) (abs_nonneg _)
  have hj := (hu.finite.abs.const_mul b).mono'
    (h.cut.mul hu.measurable.norm).aestronglyMeasurable hi
  have hk : Integrable (fun x => |u x|) μ := h.weighted.mpr hj
  refine ⟨memLp_one_iff_integrable.mpr (hk.mono' hu.measurable.aestronglyMeasurable
    (Eventually.of_forall fun _ => le_rfl)),?_⟩
  rw [total,h.average,← integral_const_mul]
  exact integral_mono hj (hu.finite.abs.const_mul b) (fun x =>
    mul_le_mul_of_nonneg_right (h.upper x) (abs_nonneg _))

omit [IsFiniteMeasure μ] in
theorem to_volume (h : DensityDomain D μ ρ a b) (hu : SummableField u)
    (ho : ∀ x ∉ D, u x = 0) :
    total u ≤ a⁻¹ * (∫ x, |u x| ∂μ) := by
  have hi := h.weighted.mp (memLp_one_iff_integrable.mp (from_volume h hu).1).abs
  rw [total,h.average,← integral_const_mul]
  refine integral_mono hu.finite.abs (hi.const_mul _) (fun x => ?_)
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx,le_inv_mul_iff₀ h.lower]
    exact mul_le_mul_of_nonneg_right (h.limits _ hx).1 (abs_nonneg _)
  simp [ho x hx]

omit [IsFiniteMeasure μ] in
theorem error_back (h : DensityDomain D μ ρ a b) (hu : MemLp u 1 μ) (hv : MemLp v 1 μ) :
    (∫ x, |rep D μ u x - rep D μ v x|) ≤ a⁻¹ * error μ 1 u v := by
  have ht := to_volume h ((rep_integrable h hu).sub (rep_integrable h hv))
    (fun x hx => by simp [rep_off μ _ hx])
  refine ht.trans_eq ?_
  apply congrArg (a⁻¹ * ·)
  apply integral_congr_ae
  filter_upwards [same h hu,same h hv] with x h1 h2
  simp [h1,h2,Real.norm_eq_abs]

omit [IsFiniteMeasure μ] in
theorem error_forward (h : DensityDomain D μ ρ a b) (hu : MemLp u 1 μ) (hv : SummableField v) :
    error μ 1 u v ≤ b * dist (rep_integrable h hu).asLp hv.asLp := by
  rw [dist_eq_total]
  refine le_trans (le_of_eq ?_) (from_volume h ((rep_integrable h hu).sub hv)).2
  apply integral_congr_ae
  filter_upwards [same h hu] with x hx
  simp [hx,Real.norm_eq_abs]

#print axioms SummableField.sub
#print axioms same
#print axioms rep_integrable
#print axioms from_volume
#print axioms to_volume
#print axioms error_back
#print axioms error_forward

end NonLocalLib.Application.G5.Variation

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric Module
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Kernel.BondScale (increment Regular tests tests_finite)
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {D S K A : Set E} {ρ : E → ℝ}
    {a b c : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
    {V : Finset E} {R δ L B M r κ : ℝ} {x h k : E} {u v : E → ℝ}

local notation "vol" => (volume : Measure E)
local notation "eng" => NonLocalLib.Kernel.RadialGraph.energy

def rawOne (D : Set E) (ρ : E → ℝ) (η : ℝ → ℝ) (u : E → ℝ) (r : ℝ) (p : E × E) :=
  η (‖p.1‖/r) * ((D.indicator ρ p.2 * D.indicator ρ (p.2+p.1)) *
    |u (p.2+p.1)-u p.2|)

theorem rawOne_formula (h : DensityDomain D μ ρ a b) (hp : Profile η)
    (hr : 0 < r) (hu : MemLp u 1 μ) :
    Integrable (rawOne D ρ η u r) ((vol).prod vol) ∧
    eng η μ (finrank ℝ E) 1 r u =
      (∫ p, rawOne D ρ η u r p ∂(vol).prod vol) / r^(finrank ℝ E+1) := by
  obtain ⟨hm,hn,he⟩ := h.joint_law
  have hi := finite_pair_integrable hp (p:=1) hr (by simpa using hu : MemLp u (↑(1:ℕ)) μ)
  rw [he] at hi
  have hj := (weighted_int hm hn).mp hi
  let T : E × E → E × E := fun p => (p.2,p.2+p.1)
  have ht : MeasurePreserving T ((vol).prod vol) ((vol).prod vol) :=
    (measurePreserving_prod_add vol vol).comp (Measure.measurePreserving_swap)
  obtain ⟨hf,hg⟩ := shear_integral ht hj
  have hx : (fun z => joint D ρ z * pair η r 1 u z) ∘ T = rawOne D ρ η u r := by
    funext z
    simp only [T,Function.comp_apply,joint,rawOne,pair,dist_self_add_right,Real.norm_eq_abs,pow_one,abs_sub_comm (u z.2) (u (z.2+z.1))]
    ring
  refine ⟨hx ▸ hf,?_⟩
  unfold NonLocalLib.Kernel.RadialGraph.energy
  rw [he,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul,← hx,Function.comp_apply,hg]

omit [IsFiniteMeasure μ] in
theorem rawOne_shift (h : DensityDomain D μ ρ a b) (hp : Profile η)
    (hu : SummableField u) (hr : 0 < r) (z : E)
    (hi : Integrable (fun x => rawOne D ρ η u r (z,x))) :
    η c * a^2 * (if ‖z‖ ≤ c*r then shift D u z else 0) ≤
      ∫ x, rawOne D ρ η u r (z,x) := by
  have h0 (x : E) : 0 ≤ rawOne D ρ η u r (z,x) :=
    mul_nonneg (hp.nonneg _) (mul_nonneg (mul_nonneg (h.density_nn _) (h.density_nn _))
      (abs_nonneg _))
  split
  next hz =>
    rw [shift,← integral_const_mul]
    apply integral_mono ((hu.integrable h.domain.measurableSet z).const_mul _) hi
    intro x
    change η c * a^2 * |increment D u z x| ≤ rawOne D ρ η u r (z,x)
    by_cases hx : x ∈ D ∧ x+z ∈ D
    · simp only [increment,ite_eq_left hx,rawOne,indicator_of_mem hx.1,indicator_of_mem hx.2]
      rw [← mul_assoc,sq a]
      have ha := h.lower
      have h1 := mul_le_mul (h.limits _ hx.1).1 (h.limits _ hx.2).1 ha.le
        (ha.le.trans (h.limits _ hx.1).1)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hp.decreasing ((div_le_iff₀ hr).mpr hz)) h1 (mul_nonneg ha.le ha.le)
          (hp.nonneg _)) (abs_nonneg _)
    rw [increment,ite_eq_right hx,abs_zero,mul_zero]
    exact h0 x
  next =>
    rw [mul_zero]
    exact integral_nonneg h0

theorem scatter_est (h : DensityDomain D μ ρ a b) (hp : Profile η)
    (hu : SummableField u) (hr : 0 < r) (hc : 0 < η c) :
    η c*a^2 * scatter D u (c*r) ≤ eng η μ (finrank ℝ E) 1 r u * r^(finrank ℝ E + 1) := by
  obtain ⟨hi,he⟩ := rawOne_formula h hp hr (from_volume h hu).1
  rw [he,div_mul_cancel₀ _ (by positivity),integral_prod _ hi,scatter,← integral_const_mul]
  have hm : Measurable (fun z : E => η c*a^2 * (if ‖z‖ ≤ c*r then shift D u z else 0)) :=
    measurable_const.mul (Measurable.ite (measurableSet_le measurable_id.norm measurable_const)
      (hu.meas_shift h.domain.measurableSet) measurable_const)
  have hj := hi.integral_prod_left
  have hk := hi.prod_right_ae.mono (fun z hz => rawOne_shift h (c:=c) hp hu hr z hz)
  refine integral_mono_ae (hj.mono' hm.aestronglyMeasurable ?_) hj hk
  filter_upwards [hk] with z hz
  rw [Real.norm_of_nonneg]
  · exact hz
  exact mul_nonneg (mul_nonneg hc.le (sq_nonneg _))
    (by split; exact shift_nonneg _ _ _; rfl)

#print axioms rawOne_formula
#print axioms rawOne_shift
#print axioms scatter_est

end NonLocalLib.Application.G5.Variation

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric Module
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Kernel.BondScale (increment Regular tests tests_finite)
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {D S K A : Set E} {ρ : E → ℝ}
    {a b c : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
    {V : Finset E} {R δ L B M r κ : ℝ} {x h k : E} {u v : E → ℝ}

local notation "vol" => (volume : Measure E)
open NonLocalLib.Kernel.CellAverage
local notation "eng" => NonLocalLib.Kernel.RadialGraph.energy

omit [IsFiniteMeasure μ] in
theorem extract_limit (h : DensityDomain D μ ρ a b)
    {w : ℕ → E → ℝ} (hw : ∀ n, MemLp (w n) 1 μ)
    (hc : IsCompact (closure (range fun n => (rep_integrable h (hw n)).asLp))) :
    ∃ (φ : ℕ → ℕ) (u : E → ℝ), StrictMono φ ∧ MemLp u 1 μ ∧
      Tendsto (fun n => error μ 1 (w (φ n)) u) atTop (𝓝 0) := by
  obtain ⟨f,_,φ,hφ,ht⟩ := hc.tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  have hf : SummableField (⇑f) := ⟨(Lp.stronglyMeasurable f).measurable,memLp_one_iff_integrable.mp (Lp.memLp f)⟩
  have he : hf.asLp = f := by
    apply Lp.ext
    exact hf.coe_asLp
  refine ⟨φ,⇑f,hφ,(from_volume h hf).1,?_⟩
  have ht' := (tendsto_iff_dist_tendsto_zero.mp ht).const_mul b
  rw [mul_zero] at ht'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun _ => error_pos) (fun n => by
      have h1 := error_forward h (hw (φ n)) hf
      rw [he] at h1
      exact h1)

omit [IsFiniteMeasure μ] in
theorem vol_bound (h : DensityDomain D μ ρ a b) (hu : MemLp u 1 μ)
    (hb : (∫ x, ‖u x‖^1 ∂μ) ≤ B) :
    total (rep D μ u) ≤ a⁻¹ * B := by
  refine (to_volume h (rep_integrable h hu) (fun x hx => rep_off μ u hx)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr h.lower.le)
  refine le_trans (le_of_eq ?_) hb
  apply integral_congr_ae
  filter_upwards [same h hu] with x hx
  simp [hx,Real.norm_eq_abs]

theorem local_scatter (h : DensityDomain D μ ρ a b) (hp : Profile η)
    (hr : 0 < r) (hc : 0 < c) (hc' : 0 < η c) (hu : MemLp u 1 μ)
    (hb : eng η μ (finrank ℝ E) 1 r u ≤ B) :
    scatter D (rep D μ u) (c*r) ≤ B/(η c*a^2*c^(finrank ℝ E+1))*(c*r)^(finrank ℝ E+1) := by
  have ha := h.lower
  have he := scatter_est h hp (rep_integrable h hu) hr hc'
  rw [finite_energy_congr η (finrank ℝ E) 1 r _ _ (same h hu)] at he
  apply le_of_mul_le_mul_left _ (mul_pos hc' (sq_pos_of_pos ha))
  refine he.trans ((mul_le_mul_of_nonneg_right hb (pow_nonneg hr.le (finrank ℝ E+1))).trans_eq ?_)
  rw [mul_pow c r]
  field_simp

theorem coarse (h : DensityDomain D μ ρ a b) (hp : Profile η)
    (he : ∀ n, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0)) {w : ℕ → E → ℝ}
    (hw : ∀ n, MemLp (w n) 1 μ) (hB : 0 ≤ B)
    (hb : ∀ n, (∫ x, ‖w n x‖^1 ∂μ) ≤ B ∧ eng η μ (finrank ℝ E) 1 (ε n) (w n) ≤ B) :
    IsCompact (closure (range fun n => (rep_integrable h (hw n)).asLp)) := by
  obtain ⟨κ,H⟩ := h.regular
  obtain ⟨V,δ,L,J⟩ := detours h.boundary h.domain h.bounded
  obtain ⟨c,hc,hc'⟩ := positive_core hp
  let K := B/(η c*a^2*c^(finrank ℝ E+1))
  have ha := h.lower
  have hk : 0 ≤ K := by unfold K; positivity
  have hm : 0 ≤ a⁻¹*B := by positivity
  refine precompact H (fun n => rep_integrable h (hw n)) (fun n x hx => rep_off _ _ hx)
    (P:=volume.real (closedBall (0:E) 1) *
      ((V.card:ℝ) * 2 * (4*K/κ) * (2*L+1) + 2*(a⁻¹*B) / δ))
    (fun n => vol_bound h (hw n) (hb n).1) ?_
  intro R hR
  have ht' := ht.const_mul c
  rw [mul_zero] at ht'
  filter_upwards [ht'.eventually (gt_mem_nhds hR.1)] with n hn
  exact all_resolutions H J (rep_integrable h (hw n)) ⟨mul_pos hc (he n),hn.le.trans hR.2⟩
    hn.le (vol_bound h (hw n) (hb n).1) hm hk
    (local_scatter h hp (he n) hc hc' (hw n) (hb n).2)

/-- Compactness for the weighted nonlocal energies on the original
domain. This step uses the positive core of the radial profile. -/
theorem compact (h : DensityDomain D μ ρ a b) (hp : Profile η) :
    LocalCompact μ η (finrank ℝ E) 1 := by
  intro r hr ht w hw M hm
  obtain ⟨N,hN⟩ := eventually_atTop.mp hm
  have hw' (n : ℕ) : MemLp (w (n+N)) 1 μ := by simpa using hw (n+N)
  have hb : 0 ≤ M := le_trans (integral_nonneg (fun _ => by positivity)) (hN N le_rfl).1
  have hc := coarse h hp (fun n => hr (n+N)) (ht.comp (tendsto_add_atTop_nat N))
    hw' hb (fun n => hN _ (Nat.le_add_left N n))
  obtain ⟨φ,u,hφ,hu,he⟩ := extract_limit h hw' hc
  exact ⟨fun n => φ n + N,u,fun _ _ hn => Nat.add_lt_add_right (hφ hn) N,by simpa using hu,he⟩

#print axioms extract_limit
#print axioms vol_bound
#print axioms local_scatter
#print axioms coarse
#print axioms compact

end NonLocalLib.Application.G5.Variation
