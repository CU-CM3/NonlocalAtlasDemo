module

public import NonLocalLib.Application.G5Boundary
public import NonLocalLib.Application.G5ContinuumFloor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G5, the recovery sequence for bounded variation

Transport both endpoint weights along the segment. The only moment needed to recover finite values with a constant sequence is the first one.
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
open scoped ContDiff RealInnerProductSpace
variable {ν : Measure E} {z : E} {g : E → E} {f φ : E → ℝ}

attribute [local instance] time_prob
variable {t : ℝ} {w : E → ℝ}

def transported (D : Set E) (ρ : E → ℝ) (g : E → E) (k z : E) (p : ℝ × E) :=
  lens D ρ k (p.2-p.1 • k) * |⟪z,g p.2⟫|

omit [IsFiniteMeasure μ] in
theorem transported_int (h : DensityDomain D μ ρ a b) (hv : BVData D u ν g) (k z : E) :
    Integrable (transported D ρ g k z) (unitTime.prod ν) := by
  have := hv.finite
  have hh : Measurable (fun p : ℝ × E => lens D ρ k (p.2-p.1 • k)) :=
    (h.lens_meas k).comp (measurable_snd.sub (measurable_fst.smul measurable_const))
  refine ((hv.mem.const_inner (𝕜:=ℝ) z).abs.comp_snd unitTime).bdd_mul
    (c:=b^2) hh.aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (h.lens_bounds _ _).1]
  exact (h.lens_bounds _ _).2

omit [IsFiniteMeasure μ] in
theorem strip_weight (h : DensityDomain D μ ρ a b) (hu : SummableField u) (hv : BVData D u ν g)
    (hr : 0 < r) (z : E) :
    (∫ x in strip D (r • z), lens D ρ (r • z) x * rawJump u (r • z) x) ≤
      r * ∫ p, transported D ρ g (r • z) z p ∂unitTime.prod ν := by
  let k := r • z
  have hc : ContinuousOn (lens D ρ k) (strip D k) := by
    intro x hx
    have hh : ContinuousAt (fun y => D.indicator ρ (y+k)) x :=
      (cut_at h (ends hx).2).comp (f:=fun y => y+k) (continuousAt_id.add continuousAt_const)
    exact ((cut_at h (ends hx).1).mul hh).continuousWithinAt
  have hl (x) (hx : x ∈ strip D k) : a^2 ≤ lens D ρ k x := by
    obtain ⟨h1,h2⟩ := ends hx
    rw [lens,indicator_of_mem h1,indicator_of_mem h2,sq]
    exact mul_le_mul (h.limits _ h1).1 (h.limits _ h2).1 h.lower.le
      (h.lower.le.trans (h.limits _ h1).1)
  rw [← integral_const_mul]
  refine segment_bound hu hv (open_strip h.domain k)
    (h.bounded.subset (fun _ hx => (ends hx).1)) Subset.rfl hc (sq_pos_of_pos h.lower)
    hl (fun x _ => (h.lens_bounds _ x).2)
    ((transported_int h hv k z).const_mul r)
    (fun p => mul_nonneg hr.le (mul_nonneg (h.lens_bounds _ _).1 (abs_nonneg _))) ?_
  intro t ht y hy
  change lens D ρ k (y-t • k) * |⟪r • z,g y⟫| ≤ r * (lens D ρ k (y-t • k) * |⟪z,g y⟫|)
  rw [real_inner_smul_left,abs_mul,abs_of_pos hr,mul_left_comm]

omit [IsFiniteMeasure μ] in
theorem transported_limit (h : DensityDomain D μ ρ a b) (hv : BVData D u ν g)
    {d : ℕ → E} (hd : Tendsto d atTop (𝓝 0)) (z : E) :
    Tendsto (fun n => ∫ p, transported D ρ g (d n) z p ∂unitTime.prod ν)
      atTop (𝓝 (directionMass D ρ ν g z)) := by
  have := hv.finite
  have hi := weight_integrable h (hv.mem.const_inner (𝕜:=ℝ) z).abs
  have he : directionMass D ρ ν g z =
      ∫ p : ℝ × E, sqWeight D ρ p.2 * |⟪z,g p.2⟫| ∂unitTime.prod ν := by
    rw [integral_prod _ (hi.comp_snd unitTime)]
    simp [directionMass]
  rw [he]
  refine tendsto_integral_of_dominated_convergence
    (fun p => b^2 * |⟪z,g p.2⟫|)
    (fun n => (transported_int h hv (d n) z).aestronglyMeasurable)
    (((hv.mem.const_inner (𝕜:=ℝ) z).abs.comp_snd unitTime).const_mul _)
    (fun n => Eventually.of_forall fun p => ?_) ?_
  · unfold transported
    rw [Real.norm_of_nonneg (mul_nonneg (h.lens_bounds _ _).1 (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_right (h.lens_bounds _ _).2 (abs_nonneg _)
  · have hs : ∀ᵐ p ∂unitTime.prod ν, p.2 ∈ D :=
      Measure.quasiMeasurePreserving_snd.ae (ae_iff.mpr hv.inside)
    filter_upwards [hs] with p hp
    have hm := (cut_at h hp).tendsto
    have hx : Tendsto (fun n => p.2-p.1 • d n) atTop (𝓝 p.2) := by
      simpa using (tendsto_const_nhds (x:=p.2)).sub (hd.const_smul p.1)
    have hy : Tendsto (fun n => p.2-p.1 • d n + d n) atTop (𝓝 p.2) := by
      simpa using hx.add hd
    rw [sqWeight,sq]
    exact ((hm.comp hx).mul (hm.comp hy)).mul_const _

#print axioms transported_int
#print axioms strip_weight
#print axioms transported_limit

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
open scoped ContDiff RealInnerProductSpace
variable {ν : Measure E} {z : E} {g : E → E} {f φ : E → ℝ}

attribute [local instance] time_prob
variable {t : ℝ} {w : E → ℝ}

def outside (D : Set E) (u : E → ℝ) (k : E) :=
  ∫ x in (strip D k)ᶜ, |increment D u k x|

theorem outside_ratio (J : Detours D V δ L) (hb : Bornology.IsBounded D)
    (hu : SummableField u) (hv : BVData D u ν g)
    (hp : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0)) (z : E) :
    Tendsto (fun n => outside D u (ε n • z) / ε n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => ε n • z) atTop (𝓝 0) := by simpa using he.smul_const z
  apply tendsto_order.mpr
  constructor
  · intro c hc
    exact Eventually.of_forall fun n =>
      hc.trans_le (div_nonneg (integral_nonneg fun _ => abs_nonneg _) (hp n).le)
  intro c hc
  obtain ⟨s,hs,hh⟩ := outside_small J hb hu hv
    (show 0 < c/(‖z‖+1) by positivity)
  filter_upwards [ht.eventually (ball_mem_nhds _ hs)] with n hn
  rw [div_lt_iff₀ (hp n)]
  refine (hh (ε n • z) (by simpa using (mem_ball.mp hn).le)).trans_lt ?_
  rw [norm_smul,Real.norm_of_nonneg (hp n).le,mul_left_comm, mul_comm c]
  refine mul_lt_mul_of_pos_left ?_ (hp n)
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0 < ‖z‖+1)]
  linarith

theorem slice_div (D : Set E) (ρ u : E → ℝ) (hr : 0 < r) (z : E) :
    sliceOne D ρ u r z =
      (∫ x, lens D ρ (r • z) x * |increment D u (r • z) x|) / r := by
  simp only [sliceOne,quotient,abs_div,abs_of_pos hr,← mul_div_assoc,integral_div]

omit [IsFiniteMeasure μ] in
theorem slice_dom (h : DensityDomain D μ ρ a b) (hu : SummableField u) (hv : BVData D u ν g) :
    ∃ C > (0:ℝ), ∀ r > (0:ℝ), ∀ z : E, sliceOne D ρ u r z ≤ C * ‖z‖ := by
  obtain ⟨V,δ,L,J⟩ := detours h.boundary h.domain h.bounded
  obtain ⟨C,hC,hb⟩ := uniform_shift J h.bounded hu hv
  have := h.pos
  refine ⟨b^2*C,by positivity,fun r hr z => ?_⟩
  rw [slice_div _ _ _ hr,div_le_iff₀ hr]
  have hi := hu.integrable h.domain.measurableSet (r • z)
  refine le_trans (b:=b^2 * shift D u (r • z)) ?_ ?_
  · rw [shift,← integral_const_mul]
    exact integral_mono (h.lens_int hi _) (hi.const_mul _) fun x =>
      mul_le_mul_of_nonneg_right (h.lens_bounds _ _).2 (abs_nonneg _)
  · refine (mul_le_mul_of_nonneg_left (hb _) (sq_nonneg _)).trans_eq ?_
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    ring

omit [IsFiniteMeasure μ] in
theorem split_slice (h : DensityDomain D μ ρ a b) (hu : SummableField u)
    (hv : BVData D u ν g) (hr : 0 < r) (z : E) :
    sliceOne D ρ u r z ≤ (∫ p, transported D ρ g (r • z) z p ∂unitTime.prod ν) +
      b^2 * (outside D u (r • z) / r) := by
  let k := r • z
  let W := fun x => lens D ρ k x * |increment D u k x|
  have hi := hu.integrable h.domain.measurableSet k
  have hw : Integrable W vol := h.lens_int hi k
  have hs := (open_strip h.domain k).measurableSet
  have he : (∫ x in strip D k, W x) = ∫ x in strip D k, lens D ρ k x * rawJump u k x := by
    apply setIntegral_congr_fun hs
    intro x hx
    simp only [W,increment,ite_eq_left (ends hx),rawJump]
  have h1 := he.le.trans (strip_weight h hu hv hr z)
  have h2 : (∫ x in (strip D k)ᶜ, W x) ≤ b^2 * outside D u k := by
    rw [outside,← integral_const_mul]
    exact integral_mono hw.integrableOn (hi.integrableOn.const_mul _) fun x =>
      mul_le_mul_of_nonneg_right (h.lens_bounds _ _).2 (abs_nonneg _)
  rw [slice_div _ _ _ hr,div_le_iff₀ hr,← integral_add_compl hs hw]
  refine (add_le_add h1 h2).trans_eq ?_
  rw [add_mul,mul_comm r, mul_assoc,div_mul_cancel₀ _ hr.ne']

#print axioms outside_ratio
#print axioms slice_div
#print axioms slice_dom
#print axioms split_slice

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
open scoped ContDiff RealInnerProductSpace
variable {ν : Measure E} {z : E} {g : E → E} {f φ : E → ℝ}

variable {w : ℕ → E → ℝ} {ι : ℕ → ℕ} {e : E}
local notation "eng" => NonLocalLib.Kernel.RadialGraph.energy

open NonLocalLib.Kernel.CellAverage

omit [IsFiniteMeasure μ] in
theorem slice_limit (h : DensityDomain D μ ρ a b) (hu : SummableField u)
    (ho : ∀ x ∉ D, u x = 0) (hv : BVData D u ν g)
    (hp : ∀ n, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0)) (z : E) :
    Tendsto (fun n => sliceOne D ρ u (ε n) z) atTop (𝓝 (directionMass D ρ ν g z)) := by
  obtain ⟨V,δ,L,J⟩ := detours h.boundary h.domain h.bounded
  let s := fun n => sliceOne D ρ u (ε n) z
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨C,_,hC⟩ := slice_dom h hu hv
    have hupp : IsBoundedUnder (· ≤ ·) atTop s :=
      isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => hC _ (hp n) z)
    have hlow : IsBoundedUnder (· ≥ ·) atTop s :=
      isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => slice_nn h u (ε n) z)
    obtain ⟨ι,hι,hι'⟩ := exists_seq_tendsto_liminf hupp.isCoboundedUnder_ge hlow
    have hS : OneSequence D u (fun _ => u) ε :=
      ⟨hu,ho,fun _ => hu,fun _ => ho,by simp,hp,ht⟩
    have hh := dual_bound h hv (z:=z)
      (fun _ hf => test_limit h (hS.pick hι') hι hf)
    exact eventually_lt_of_lt_liminf (hc.trans_le hh) hlow
  · intro c hc
    have he : Tendsto (fun n => ε n • z) atTop (𝓝 0) := by simpa using ht.smul_const z
    have ha := (transported_limit h hv he z).add
      ((outside_ratio J h.bounded hu hv hp ht z).const_mul (b^2))
    rw [mul_zero,add_zero] at ha
    exact (ha.eventually (gt_mem_nhds hc)).mono fun n hn =>
      (split_slice h hu hv (hp n) z).trans_lt hn

theorem recovery (h : DensityDomain D μ ρ a b) (hp : Profile η)
    (hm : firstMoment η (finrank ℝ E)) (he : ‖e‖ = 1)
    (hε : ∀ n, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0))
    (hu : MemLp u 1 μ) (hv : BVData D (rep D μ u) ν g) :
    Tendsto (fun n => eng η μ (finrank ℝ E) 1 (ε n) u) atTop
      (𝓝 (tension η e * mass D ρ ν g)) := by
  have := h.nontrivial
  have := hv.finite
  let v := rep D μ u
  have hw : SummableField v := rep_integrable h hu
  obtain ⟨C,_,hC⟩ := slice_dom h hw hv
  have hs (n : ℕ) := slices_one h hp (hε n) (from_volume h hw).1
  rw [← (angular_one h hp hm he hv.mem).2]
  have H : Tendsto (fun n => ∫ z, η ‖z‖ * sliceOne D ρ v (ε n) z) atTop
      (𝓝 (∫ z, η ‖z‖ * directionMass D ρ ν g z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => C*(‖z‖ * η ‖z‖))
      (fun n => (hs n).1.aestronglyMeasurable) ((moment_int hm).const_mul C)
      (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg _) (slice_nn h _ _ _))]
      exact (mul_le_mul_of_nonneg_left (hC _ (hε n) z) (hp.nonneg _)).trans_eq (by ring)
    exact (slice_limit h hw (fun _ hx => rep_off _ _ hx) hv hε ht z).const_mul _
  exact H.congr fun n => (hs n).2.symm.trans
    (finite_energy_congr _ _ _ _ _ _ (same h hu))

theorem continuum (h : DensityDomain D μ ρ a b) (hp : Profile η)
    (hm : firstMoment η (finrank ℝ E)) (he : ‖e‖ = 1) :
    LocalLimit μ η (finrank ℝ E) 1 (limitTV D μ ρ (tension η e)) := by
  constructor
  · intro ε hε ht u w hu hw hc
    exact lower_bound_one h hp hm he hε ht (by simpa using hu)
      (fun n => by simpa using hw n) hc
  intro ε hε ht u hu
  refine ⟨fun _ => u,fun _ => hu,?_,?_⟩
  · simp [error]
  by_cases ht' : limitTV D μ ρ (tension η e) u = ⊤
  · rw [ht']; exact le_top
  have := h.nontrivial
  have hp' := tension_pos hp hm he
  have hfin : variation D (sqWeight D ρ) (rep D μ u) ≠ ⊤ := by
    intro hbad
    apply ht'
    rw [limitTV,hbad,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp').ne']
  have hu' : MemLp u 1 μ := by simpa using hu
  have hv := rep_integrable h hu'
  obtain ⟨ν,g,hg⟩ := bv_of_finite h hv hfin
  rw [limitTV,variation_formula h hv hg,← ENNReal.ofReal_mul hp'.le]
  exact (ENNReal.tendsto_ofReal (recovery h hp hm he hε ht hu' hg)).limsup_eq.le

#print axioms slice_limit
#print axioms recovery
#print axioms continuum

end NonLocalLib.Application.G5.Variation
