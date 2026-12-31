module

public import NonLocalLib.Application.G6ScaleControl
public import NonLocalLib.Application.G6WeightedLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G6, control of continuum oscillation from energy
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
open Module Metric
open NonLocalLib.Kernel.BondScale
variable {u v : E → ℝ} {g : E → E} {r κ B : ℝ}
open NonLocalLib.Kernel.CellAverage
local notation "vol" => (volume : Measure E)
local notation "eng" => NonLocalLib.Kernel.RadialGraph.energy

/-- Densities include the domain restriction. -/
def joint (D : Set E) (ρ : E → ℝ) (p : E × E) := D.indicator ρ p.1 * D.indicator ρ p.2

def raw (D : Set E) (ρ : E → ℝ) (η : ℝ → ℝ) (u : E → ℝ) (r : ℝ) (p : E × E) :=
  η (‖p.1‖/r) * ((D.indicator ρ p.2 * D.indicator ρ (p.2+p.1)) *
    (u (p.2+p.1)-u p.2)^2)

omit [IsProbabilityMeasure μ] in
theorem Region.joint_law (h : Region D μ ρ a b) :
    Measurable (joint D ρ) ∧ (∀ z, 0 ≤ joint D ρ z) ∧
    μ.prod μ = ((vol).prod vol).withDensity (fun z => ENNReal.ofReal (joint D ρ z)) := by
  refine ⟨(h.cut.comp measurable_fst).mul (h.cut.comp measurable_snd),
    fun _ => mul_nonneg (h.density_nn _) (h.density_nn _),?_⟩
  rw [h.law,prod_withDensity h.cut.ennreal_ofReal h.cut.ennreal_ofReal]
  simp only [joint,ENNReal.ofReal_mul (h.density_nn _)]

theorem shear_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ξ : Measure X} {ξ' : Measure Y} {T : X → Y} {f : Y → ℝ}
    (ht : MeasurePreserving T ξ ξ') (hi : Integrable f ξ') :
    Integrable (f ∘ T) ξ ∧ (∫ x, f (T x) ∂ξ) = ∫ y, f y ∂ξ' := by
  refine ⟨(ht.integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
  rw [← ht.map_eq] at hi ⊢
  exact (integral_map ht.measurable.aemeasurable hi.aestronglyMeasurable).symm

theorem Region.raw_formula (h : Region D μ ρ a b) (hp : Profile η)
    (hr : 0 < r) (hu : MemLp u 2 μ) :
    Integrable (raw D ρ η u r) ((vol).prod vol) ∧
    eng η μ (finrank ℝ E) 2 r u =
      (∫ p, raw D ρ η u r p ∂(vol).prod vol) / r^(finrank ℝ E+2) := by
  obtain ⟨hm,hn,he⟩ := h.joint_law
  have hi := hp.integrable (p:=2) hr (by simpa using hu : MemLp u (↑(2:ℕ)) μ)
  rw [he] at hi
  have hj := (weighted_int hm hn).mp hi
  let T : E × E → E × E := fun p => (p.2,p.2+p.1)
  have ht : MeasurePreserving T ((vol).prod vol) ((vol).prod vol) :=
    (measurePreserving_prod_add vol vol).comp (Measure.measurePreserving_swap)
  obtain ⟨hf,hg⟩ := shear_integral ht hj
  have hx : (fun z => joint D ρ z * pair η r 2 u z) ∘ T = raw D ρ η u r := by
    funext z
    simp only [T,Function.comp_apply,joint,raw,pair,dist_self_add_right,Real.norm_eq_abs,sq_abs]
    ring
  refine ⟨hx ▸ hf,?_⟩
  unfold NonLocalLib.Kernel.RadialGraph.energy
  rw [he,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul,← hx,Function.comp_apply,hg]

#print axioms Region.joint_law
#print axioms shear_integral
#print axioms Region.raw_formula

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
open Module Metric
open NonLocalLib.Kernel.BondScale
variable {u v : E → ℝ} {g : E → E} {r κ B : ℝ}
open NonLocalLib.Kernel.CellAverage
local notation "vol" => (volume : Measure E)
local notation "eng" => NonLocalLib.Kernel.RadialGraph.energy
variable {c : ℝ}

theorem positive_core (h : Profile η) : ∃ c, 0 < c ∧ 0 < η c := by
  have he : Tendsto η (𝓝[>] 0) (𝓝 (η 0)) :=
    h.regular.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have he' : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  exact (he'.and (he.eventually (lt_mem_nhds h.origin))).exists

omit [IsProbabilityMeasure μ] in
theorem Region.raw_shift (h : Region D μ ρ a b) (hp : Profile η)
    (hu : Square u) (hr : 0 < r) (z : E)
    (hi : Integrable (fun x => raw D ρ η u r (z,x))) :
    η c * a^2 * (if ‖z‖ ≤ c*r then shift D u z else 0) ≤
      ∫ x, raw D ρ η u r (z,x) := by
  have h0 (x : E) : 0 ≤ raw D ρ η u r (z,x) :=
    mul_nonneg (hp.nonneg _) (mul_nonneg (mul_nonneg (h.density_nn _) (h.density_nn _))
      (sq_nonneg _))
  split
  next hz =>
    rw [shift,← integral_const_mul]
    apply integral_mono ((hu.integrable h.domain.measurableSet z).const_mul _) hi
    intro x
    change η c * a^2 * increment D u z x^2 ≤ raw D ρ η u r (z,x)
    by_cases hx : x ∈ D ∧ x+z ∈ D
    · simp only [increment,ite_eq_left hx,raw,indicator_of_mem hx.1,indicator_of_mem hx.2]
      rw [← mul_assoc,sq a]
      have ha := h.lower
      have h1 := mul_le_mul (h.limits _ hx.1).1 (h.limits _ hx.2).1 ha.le
        (ha.le.trans (h.limits _ hx.1).1)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hp.decreasing ((div_le_iff₀ hr).mpr hz)) h1 (mul_nonneg ha.le ha.le)
          (hp.nonneg _)) (sq_nonneg _)
    rw [increment,ite_eq_right hx,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact h0 x
  next =>
    rw [mul_zero]
    exact integral_nonneg h0

theorem Region.scatter_energy (h : Region D μ ρ a b) (hp : Profile η)
    (hu : Square u) (hr : 0 < r) (hc : 0 < η c) :
    η c*a^2 * scatter D u (c*r) ≤ eng η μ (finrank ℝ E) 2 r u * r^(finrank ℝ E + 2) := by
  obtain ⟨hi,he⟩ := h.raw_formula hp hr (h.from_volume hu).1
  rw [he,div_mul_cancel₀ _ (by positivity),integral_prod _ hi,scatter,← integral_const_mul]
  have hm : Measurable (fun z : E => η c*a^2 * (if ‖z‖ ≤ c*r then shift D u z else 0)) :=
    measurable_const.mul (Measurable.ite (measurableSet_le measurable_id.norm measurable_const)
      (hu.meas_shift h.domain.measurableSet) measurable_const)
  have hj := hi.integral_prod_left
  have hk := hi.prod_right_ae.mono (fun z hz => h.raw_shift (c:=c) hp hu hr z hz)
  refine integral_mono_ae (hj.mono' hm.aestronglyMeasurable ?_) hj hk
  filter_upwards [hk] with z hz
  rw [Real.norm_of_nonneg]
  · exact hz
  exact mul_nonneg (mul_nonneg hc.le (sq_nonneg _))
    (by split; exact shift_nonneg _ _ _; rfl)

#print axioms positive_core
#print axioms Region.raw_shift
#print axioms Region.scatter_energy

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
open Module Metric
open NonLocalLib.Kernel.BondScale
variable {u v : E → ℝ} {g : E → E} {r κ B : ℝ}
open NonLocalLib.Kernel.CellAverage
local notation "vol" => (volume : Measure E)
local notation "eng" => NonLocalLib.Kernel.RadialGraph.energy
variable {c : ℝ}

omit [IsProbabilityMeasure μ] in
theorem Region.select (h : Region D μ ρ a b)
    {w : ℕ → E → ℝ} (hw : ∀ n, MemLp (w n) 2 μ)
    (hc : IsCompact (closure (range fun n => (h.square (hw n)).asLp))) :
    ∃ (φ : ℕ → ℕ) (u : E → ℝ), StrictMono φ ∧ MemLp u 2 μ ∧
      Tendsto (fun n => error μ 2 (w (φ n)) u) atTop (𝓝 0) := by
  obtain ⟨f,_,φ,hφ,ht⟩ := hc.tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  have hf : Square (⇑f) := ⟨(Lp.stronglyMeasurable f).measurable,(Lp.memLp f).integrable_sq⟩
  have he : hf.asLp = f := by
    apply Lp.ext
    exact hf.coe_asLp
  refine ⟨φ,⇑f,hφ,(h.from_volume hf).1,?_⟩
  have ht' := ((tendsto_iff_dist_tendsto_zero.mp ht).pow 2).const_mul b
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at ht'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun _ => error_pos) (fun n => by
      have h1 := h.error_forward (hw (φ n)) hf
      rw [he] at h1
      exact h1)

omit [IsProbabilityMeasure μ] in
theorem Region.vol_bound (h : Region D μ ρ a b) (hu : MemLp u 2 μ)
    (hb : (∫ x, ‖u x‖^2 ∂μ) ≤ B) :
    NonLocalLib.Kernel.BondScale.mass (rep D μ u) ≤ a⁻¹ * B := by
  refine (h.to_volume (h.square hu) (fun x hx => rep_off μ u hx)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr h.lower.le)
  refine le_trans (le_of_eq ?_) hb
  apply integral_congr_ae
  filter_upwards [h.rep_eq hu] with x hx
  simp [hx,Real.norm_eq_abs]

#print axioms Region.select
#print axioms Region.vol_bound

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
open Module Metric
open NonLocalLib.Kernel.BondScale
variable {u v : E → ℝ} {g : E → E} {r κ B : ℝ}
open NonLocalLib.Kernel.CellAverage
local notation "vol" => (volume : Measure E)
local notation "eng" => NonLocalLib.Kernel.RadialGraph.energy
variable {c : ℝ}

theorem Region.local_scatter (h : Region D μ ρ a b) (hp : Profile η)
    (hr : 0 < r) (hc : 0 < c) (hc' : 0 < η c) (hu : MemLp u 2 μ)
    (hb : eng η μ (finrank ℝ E) 2 r u ≤ B) :
    scatter D (rep D μ u) (c*r) ≤ B/(η c*a^2*c^(finrank ℝ E+2))*(c*r)^(finrank ℝ E+2) := by
  have ha := h.lower
  have he := h.scatter_energy hp (h.square hu) hr hc'
  rw [energy_respects η (finrank ℝ E) 2 r _ _ (h.rep_eq hu)] at he
  apply le_of_mul_le_mul_left _ (mul_pos hc' (sq_pos_of_pos ha))
  refine he.trans ((mul_le_mul_of_nonneg_right hb (pow_nonneg hr.le (finrank ℝ E+2))).trans_eq ?_)
  rw [mul_pow c r]
  field_simp

theorem Region.coarse (h : Region D μ ρ a b) (hp : Profile η)
    (he : ∀ n, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0)) {w : ℕ → E → ℝ}
    (hw : ∀ n, MemLp (w n) 2 μ) (hB : 0 ≤ B)
    (hb : ∀ n, (∫ x, ‖w n x‖^2 ∂μ) ≤ B ∧ eng η μ (finrank ℝ E) 2 (ε n) (w n) ≤ B) :
    IsCompact (closure (range fun n => (h.square (hw n)).asLp)) := by
  obtain ⟨κ,H⟩ := h.regular
  obtain ⟨V,δ,L,J⟩ := detours h.boundary h.domain h.bounded
  obtain ⟨c,hc,hc'⟩ := positive_core hp
  let K := B/(η c*a^2*c^(finrank ℝ E+2))
  have ha := h.lower
  have hk : 0 ≤ K := by unfold K; positivity
  have hm : 0 ≤ a⁻¹*B := by positivity
  refine precompact H (fun n => h.square (hw n)) (fun n x hx => rep_off _ _ hx)
    (P:=volume.real (closedBall (0:E) 1) *
      ((V.card:ℝ) * 6 * (4*K/κ) * (2*L+1)^2 + 4*(a⁻¹*B) / δ^2))
    (fun n => h.vol_bound (hw n) (hb n).1) ?_
  intro R hR
  have ht' := ht.const_mul c
  rw [mul_zero] at ht'
  filter_upwards [ht'.eventually (gt_mem_nhds hR.1)] with n hn
  exact all_resolutions H J (h.square (hw n)) ⟨mul_pos hc (he n),hn.le.trans hR.2⟩
    hn.le (h.vol_bound (hw n) (hb n).1) hm hk
    (h.local_scatter hp (he n) hc hc' (hw n) (hb n).2)

/-- Compactness for the weighted nonlocal energies on the original
domain. Only positivity near the origin is used from the moment data. -/
theorem Region.compact (h : Region D μ ρ a b) (hp : Profile η) :
    LocalCompact μ η (finrank ℝ E) 2 := by
  intro r hr ht w hw M hm
  obtain ⟨N,hN⟩ := eventually_atTop.mp hm
  have hw' (n : ℕ) : MemLp (w (n+N)) 2 μ := by simpa using hw (n+N)
  have hb : 0 ≤ M := le_trans (integral_nonneg (fun _ => sq_nonneg _)) (hN N le_rfl).1
  have hc := h.coarse hp (fun n => hr (n+N)) (ht.comp (tendsto_add_atTop_nat N))
    hw' hb (fun n => hN _ (Nat.le_add_left N n))
  obtain ⟨φ,u,hφ,hu,he⟩ := h.select hw' hc
  exact ⟨fun n => φ n + N,u,fun _ _ hn => Nat.add_lt_add_right (hφ hn) N,by simpa using hu,he⟩

#print axioms Region.local_scatter
#print axioms Region.coarse
#print axioms Region.compact

end NonLocalLib.Application.G6.Physical
