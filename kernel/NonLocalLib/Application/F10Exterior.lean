module

public import NonLocalLib.Application.F10Modes
public import NonLocalLib.Application.F10Neumann
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F10 · Recovering the exterior equation from the energy identity

A signed distance-squared test is admissible even when the sign is
only measurable. Its support is exterior. The test recovers zero
flux almost everywhere off the closure. A weighted average then
specifies the representative at every point of this open exterior.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F10Exterior

open MeasureTheory Set Filter Metric Topology NonLocalLib.Application.F5
open NonLocalLib.Application.F10Graph NonLocalLib.Application.F10Poincare NonLocalLib.Application.F10Density
open NonLocalLib.Application.F10Smooth NonLocalLib.Application.F10BoundaryCost NonLocalLib.Application.F10Edges
open NonLocalLib.Application.F10Load
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ} {Ω : Set (Space n)} {s c : ℝ} {f v : Space n → ℝ}

local notation "R" => Space n
local notation "ν" => Measure.prod (volume : Measure R) (volume : Measure R)

def distance (Ω : Set R) (x : R) := min (infDist x Ω) 1

def probe (Ω : Set R) (g : R → ℝ) (x : R) :=
  if 0 ≤ g x then distance Ω x ^ 2 else -(distance Ω x ^ 2)

theorem probe_abs {g : R → ℝ} (x : R) :
    |probe Ω g x| = distance Ω x ^ 2 := by
  unfold probe
  split <;> simp

theorem probe_zero {g : R → ℝ} {x : R} (hx : x ∈ Ω) : probe Ω g x = 0 := by
  simp [probe,distance,infDist_zero_of_mem hx]

theorem probe_pair {g : R → ℝ} (x : R) : g x * probe Ω g x = |g x| * distance Ω x ^ 2 := by
  unfold probe
  split
  · rename_i h; rw [abs_of_nonneg h]
  rename_i h
  rw [abs_of_neg (lt_of_not_ge h),neg_mul,mul_neg]

theorem bounds {g : R → ℝ} (hg : Measurable g) : Bounds Ω (probe Ω g) 2 := by
  have hn (x : R) : 0 ≤ distance Ω x := le_min infDist_nonneg zero_le_one
  have near (x : R) (hx : x ∈ Ω) (z : R) :
      |probe Ω g (x+z)| ≤ stepSize z ^ 2 := by
    rw [probe_abs]
    apply pow_le_pow_left₀ (hn _)
    exact min_le_min (by simpa [dist_eq_norm] using infDist_le_dist_of_mem hx (x := x+z)) le_rfl
  refine ⟨by norm_num,?_,?_,?_,?_⟩
  · have hm : Measurable (distance Ω) := (continuous_infDist_pt Ω).measurable.min measurable_const
    exact Measurable.ite (measurableSet_le measurable_const hg) (hm.pow_const _) (hm.pow_const _).neg
  · intro x
    rw [probe_abs]
    exact (pow_le_one₀ (hn x) (min_le_right _ _)).trans (by norm_num)
  · intro x hx z
    rw [probe_zero hx,zero_sub,abs_neg]
    have hl : stepSize z ≤ 1 := min_le_right _ _
    exact (near x hx z).trans (by nlinarith [step_nonneg z])
  intro x hx z
  rw [evenDiff,probe_zero hx,mul_zero,zero_sub]
  have hi := near x hx (-z)
  rw [← sub_eq_add_neg,show stepSize (-z) = stepSize z by simp [stepSize]] at hi
  exact (abs_sub _ _).trans (by rw [abs_neg]; linarith [near x hx z])

theorem measurable_flux (hf : Measurable f) (s : ℝ) (Ω : Set R) :
    Measurable (flux Ω s f) := by
  have hm : Measurable (fun z : R × R => kernel s (z.2,z.1)*(f z.1-f z.2)) := by
    unfold kernel; fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right').measurable


theorem on_cross (hv : ∀ x ∈ Ω, v x = 0) (f : R → ℝ) {z : R × R}
    (hz : z ∈ Ω ×ˢ Ωᶜ) :
    paired Ω s f v z = outside Ω s f v z := by
  rw [paired,gradient,gradient,rate,indicator_of_mem (show z ∈ incident Ω from Or.inl hz.1),
    hv _ hz.1,outside,indicator_of_mem hz]
  have h : Real.sqrt (kernel s z) ^ 2 = kernel s z :=
    Real.sq_sqrt (by unfold kernel; positivity)
  linear_combination ((f z.2-f z.1)*v z.2) * h

theorem decompose (hv : ∀ x ∈ Ω, v x = 0) (f : R → ℝ) (z : R × R) :
    paired Ω s f v z = outside Ω s f v z + outside Ω s f v z.swap := by
  have e : paired Ω s f v z.swap = paired Ω s f v z := by
    by_cases hz : z ∈ incident Ω
    · have hz' : z.swap ∈ incident Ω := Or.symm hz
      simp only [paired,gradient,rate,indicator_of_mem hz,indicator_of_mem hz',swapped,
        Prod.fst_swap,Prod.snd_swap]
      ring
    have hz' : z.swap ∉ incident Ω := fun h => hz (Or.symm h)
    simp [paired,gradient,rate,hz,hz']
  by_cases h : z.1 ∈ Ω
  · have hx : z.swap ∉ Ω ×ˢ Ωᶜ := fun h' => h'.2 h
    rw [show outside Ω s f v z.swap = 0 by rw [outside,indicator_of_notMem hx],add_zero]
    by_cases h' : z.2 ∈ Ω
    · have hx' : z ∉ Ω ×ˢ Ωᶜ := fun h'' => h''.2 h'
      simp [paired,gradient,hv _ h,hv _ h',outside,hx']
    exact on_cross hv f ⟨h,h'⟩
  have hx : z ∉ Ω ×ˢ Ωᶜ := fun h' => h h'.1
  rw [show outside Ω s f v z = 0 by rw [outside,indicator_of_notMem hx],zero_add]
  by_cases h' : z.2 ∈ Ω
  · exact e.symm.trans (on_cross hv f ⟨h',h⟩)
  have hx' : z.swap ∉ Ω ×ˢ Ωᶜ := fun h'' => h' h''.1
  have hi : z ∉ incident Ω := not_or.mpr ⟨h,h'⟩
  simp [paired,gradient,rate,hi,outside,hx']

theorem exterior_int (ho : MeasurableSet Ω)
    (hi : Integrable (outside Ω s f v) ν) :
    IntegrableOn (fun y => flux Ω s f y * v y) Ωᶜ := by
  refine hi.integral_prod_right.integrableOn.congr ?_
  filter_upwards [ae_restrict_mem ho.compl] with y hy
  rw [flux,← integral_mul_const,← integral_indicator ho]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ω
  · rw [outside,indicator_of_mem (show (x,y) ∈ Ω ×ˢ Ωᶜ from ⟨hx,hy⟩),indicator_of_mem hx]
  rw [outside,indicator_of_notMem (show (x,y) ∉ Ω ×ˢ Ωᶜ from fun h => hx h.1),
    indicator_of_notMem hx]


theorem flux_ae [NeZero n] (hs : 0 < s) (h1 : s < 1) (hc : 0 < c)
    (ho : MeasurableSet Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    {U : space Ω s} (hu : represents Ω s U.val f)
    (h : ∀ V, state Ω s V = 0 → form Ω s c U V = 0) :
    ∀ᵐ y ∂volume, y ∉ closure Ω → flux Ω s f y = 0 := by
  let g := flux Ω s f
  let w := probe Ω g
  have hw : admissible Ω s w := admissible_smooth hs h1 hb ho
    (bounds (measurable_flux hu.1 s Ω))
  have hv : ∀ x ∈ Ω, w x = 0 := fun _ hx => probe_zero hx
  obtain ⟨V,hV⟩ := lift hw
  have hz : state Ω s V = 0 := by
    apply Lp.ext
    refine hV.2.1.trans (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
    filter_upwards with x
    by_cases hx : x ∈ Ω <;> simp [hx,hv]
  have e := h V hz
  rw [form_eq hu hV, energy] at e
  have hi : Integrable (paired Ω s f w) ν := (admissible_rep hu).2.2.integrable_mul hw.2.2
  have he : outside Ω s f w = (Ω ×ˢ Ωᶜ).indicator (paired Ω s f w) := by
    funext z
    by_cases hx : z ∈ Ω ×ˢ Ωᶜ
    · rw [indicator_of_mem hx,on_cross hv f hx]
    simp [outside,hx]
  have hg : Integrable (outside Ω s f w) ν := he.symm ▸ hi.indicator (ho.prod ho.compl)
  simp_rw [decompose hv f] at e
  rw [integral_add hg (show Integrable (fun z => outside Ω s f w z.swap) ν from hg.swap),
    integral_prod_swap,outside_eq ho hg] at e
  have eq : (∫ y in Ωᶜ, flux Ω s f y * w y) = 0 := by
    linarith only [(mul_eq_zero.mp e).resolve_left (_root_.half_pos hc).ne']
  have hpos : 0 ≤ fun y => flux Ω s f y * w y := by
    intro y
    change 0 ≤ g y * probe Ω g y
    rw [probe_pair]
    exact mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hh := (integral_eq_zero_iff_of_nonneg hpos (exterior_int ho hg)).mp eq
  filter_upwards [(ae_restrict_iff' ho.compl).mp hh] with y hy
  intro hy'
  have he' : g y * probe Ω g y = 0 := hy (fun e' => hy' (subset_closure e'))
  rw [probe_pair] at he'
  have hne' : infDist y Ω ≠ 0 := fun e' => hy' ((mem_closure_iff_infDist_zero hne).mpr e')
  have hdist : 0 < distance Ω y := lt_min (lt_of_le_of_ne infDist_nonneg hne'.symm) one_pos
  exact abs_eq_zero.mp ((mul_eq_zero.mp he').resolve_right (pow_ne_zero _ hdist.ne'))

private theorem integrable_kernel (hs : 0 < s) (ho : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) {y : R} (hy : y ∉ closure Ω) :
    MemLp (fun x => kernel s (x,y)) 2 (volume.restrict Ω) := by
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let B := (infDist y Ω)^(-(n:ℝ)-2*s)
  have hd := (infDist_pos_iff_notMem_closure hne).mp hy
  have hm : Measurable (fun x => kernel s (x,y)) := by unfold kernel; fun_prop
  refine (memLp_const B).mono hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem ho] with x hx
  have hx' : infDist y Ω ≤ ‖x-y‖ := by
    rw [← dist_eq_norm,dist_comm]
    exact infDist_le_dist_of_mem hx
  have h : 0 ≤ kernel s (x,y) := by unfold kernel; positivity
  rw [Real.norm_of_nonneg h,Real.norm_of_nonneg (show 0 ≤ B by unfold B; positivity)]
  exact Real.rpow_le_rpow_of_nonpos hd hx' (by linarith [Nat.cast_nonneg (α := ℝ) n])

def mass (Ω : Set R) (s : ℝ) (y : R) := ∫ x in Ω, kernel s (x,y)

theorem mass_pos (hs : 0 < s) (ho : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) (hp : 0 < volume Ω) {y : R} (hy : y ∉ closure Ω) :
    0 < mass Ω s y := by
  have hne := nonempty_of_measure_ne_zero hp.ne'
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hi := (integrable_kernel hs ho hb hne hy).integrable (by norm_num)
  have hpos : 0 ≤ fun x => kernel s (x,y) := by
    intro x
    change 0 ≤ kernel s (x,y)
    unfold kernel; positivity
  apply (integral_pos_iff_support_of_nonneg hpos hi).mpr
  rw [Measure.restrict_apply' ho]
  refine hp.trans_le (measure_mono (fun x hx => ⟨?_,hx⟩))
  have hxy : x ≠ y := fun e => hy (e ▸ subset_closure hx)
  exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _).ne'

theorem row_integrable (hs : 0 < s) (ho : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) {y : R} (hy : y ∉ closure Ω)
    (hf : admissible Ω s f) :
    IntegrableOn (fun x => kernel s (x,y) * (f y-f x)) Ω := by
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have h := (memLp_indicator_iff_restrict ho.nullMeasurableSet).mp hf.2.1
  exact (integrable_kernel hs ho hb hne hy).integrable_mul ((memLp_const _).sub h)

def adjust (Ω : Set R) (s : ℝ) (f : R → ℝ) (x : R) :=
  f x - (closure Ω)ᶜ.indicator (fun y => flux Ω s f y / mass Ω s y) x

theorem adjust_meas (hf : Measurable f) : Measurable (adjust Ω s f) := by
  have hm : Measurable (mass Ω s) := by
    have h : Measurable (fun z : R × R => kernel s (z.2,z.1)) := by unfold kernel; fun_prop
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  exact hf.sub (((measurable_flux hf s Ω).div hm).indicator isClosed_closure.measurableSet.compl)

theorem adjust_flux (hs : 0 < s) (ho : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) (hp : 0 < volume Ω) {y : R} (hy : y ∉ closure Ω)
    (hf : admissible Ω s f) :
    flux Ω s (adjust Ω s f) y = 0 := by
  let a := flux Ω s f y / mass Ω s y
  have hne := nonempty_of_measure_ne_zero hp.ne'
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hi := (integrable_kernel hs ho hb hne hy).integrable (by norm_num)
  have e : flux Ω s (adjust Ω s f) y =
      ∫ x in Ω, kernel s (x,y) * (f y-f x) - kernel s (x,y)*a := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem ho] with x hx
    have hx' : x ∉ (closure Ω)ᶜ := fun e => e (subset_closure hx)
    rw [adjust,indicator_of_mem (show y ∈ (closure Ω)ᶜ from hy),adjust,
      indicator_of_notMem hx',sub_zero]
    unfold a
    ring
  rw [e,integral_sub (row_integrable hs ho hb hne hy hf) (hi.mul_const _),
    integral_mul_const]
  change flux Ω s f y - mass Ω s y * (flux Ω s f y / mass Ω s y) = 0
  rw [mul_div_cancel₀ _ (mass_pos hs ho hb hp hy).ne',sub_self]

theorem exterior [NeZero n] (hs : 0 < s) (h1 : s < 1) (hc : 0 < c)
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (U : space Ω s) (h : ∀ V, state Ω s V = 0 → form Ω s c U V = 0) :
    ∃ u : R → ℝ, represents Ω s U.val u ∧ ∀ y ∉ closure Ω,
      IntegrableOn (fun x => kernel s (x,y) * (u y-u x)) Ω ∧ flux Ω s u y = 0 := by
  obtain ⟨f,hf⟩ := U.property
  have hz := flux_ae hs h1 hc ho.measurableSet hb hne hf h
  let u := adjust Ω s f
  have he : f =ᵐ[volume] u := by
    filter_upwards [hz] with x hx
    by_cases h : x ∈ closure Ω
    · simp [u,adjust,h]
    simp [u,adjust,h,hx h]
  have hu : represents Ω s U.val u := by
    refine ⟨adjust_meas hf.1,hf.2.1.trans ?_,hf.2.2.trans ?_⟩
    · filter_upwards [he] with x hx
      by_cases h : x ∈ Ω <;> simp [h,hx]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
      Measure.quasiMeasurePreserving_snd.ae he] with z hx hy
    rw [gradient,gradient,hx,hy]
  refine ⟨u,hu,fun y hy => ⟨?_,?_⟩⟩
  · exact row_integrable hs ho.measurableSet hb hne hy (admissible_rep hu)
  exact adjust_flux hs ho.measurableSet hb (ho.measure_pos volume hne) hy (admissible_rep hf)

#print axioms exterior

end NonLocalLib.Application.F10Exterior
