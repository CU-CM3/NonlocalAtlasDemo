module

public import NonLocalLib.Application.G5Divergence
public import NonLocalLib.Application.G6SegmentIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G5, interior segments and the boundary remainder

Translate the test function while keeping the derivative measure fixed. Detours outside an interior compact set give an error smaller than first order.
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
    {μ : Measure E} [IsProbabilityMeasure μ] {D S K A : Set E} {ρ : E → ℝ}
    {a b c : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
    {V : Finset E} {R δ L B M r κ : ℝ} {x h k : E} {u v : E → ℝ}

local notation "vol" => (volume : Measure E)
open scoped ContDiff RealInnerProductSpace
variable {ν : Measure E} {z : E} {g : E → E} {f φ : E → ℝ}

attribute [local instance] time_prob
variable {t : ℝ} {w : E → ℝ}

def swept (f : E → ℝ) (g : E → E) (k : E) (p : ℝ × E) :=
  f (p.2-p.1 • k) * ⟪k,g p.2⟫

omit [FiniteDimensional ℝ E] in
theorem swept_int [SFinite ν] (hf : Test S f) (hg : Integrable g ν) (k : E) :
    Integrable (swept f g k) (unitTime.prod ν) := by
  obtain ⟨C,hC⟩ := hf.compact.exists_bound_of_continuous hf.regular.continuous
  have hc : Continuous (fun p : ℝ × E => f (p.2-p.1 • k)) :=
    hf.regular.continuous.comp (continuous_snd.sub (continuous_fst.smul continuous_const))
  exact ((hg.const_inner (𝕜:=ℝ) k).comp_snd unitTime).bdd_mul hc.aestronglyMeasurable
    (Eventually.of_forall fun p => hC (p.2-p.1 • k))

theorem swept_id (hf : Test (strip D k) f) (hu : SummableField u)
    (hv : BVData D u ν g) :
    (∫ x, f x * (u (x+k)-u x)) = -∫ p, swept f g k p ∂unitTime.prod ν := by
  have := hv.finite
  let H := fun p : ℝ × E => diff f k (p.2 - p.1 • k) * u p.2
  have hh : Integrable H (unitTime.prod vol) := by
    have hm := hf.regular.continuous_fderiv (by simp)
    obtain ⟨C,hC⟩ := (hf.compact.fderiv ℝ).exists_bound_of_continuous hm
    have hc : Continuous (fun p : ℝ × E => diff f k (p.2 - p.1 • k)) :=
      (hm.comp (continuous_snd.sub (continuous_fst.smul continuous_const))).clm_apply
        continuous_const
    exact (hu.finite.comp_snd unitTime).bdd_mul hc.aestronglyMeasurable
      (Eventually.of_forall fun p => ((fderiv ℝ f _).le_opNorm k).trans
        (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg k)))
  have he : (∫ p, swept f g k p ∂unitTime.prod ν) = ∫ p, H p ∂unitTime.prod vol := by
    rw [integral_prod _ (swept_int hf hv.mem k),integral_prod _ hh]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hi := hv.parts k _ (hf.slide ht)
    unfold action at hi
    simp_rw [hf.slide_diff] at hi
    exact hi.symm
  rw [he,integral_prod_symm _ hh,← integral_neg]
  have hj : Integrable (fun x => f (x-k) * u x) vol := by
    obtain ⟨C,hC⟩ := hf.compact.exists_bound_of_continuous hf.regular.continuous
    exact hu.finite.bdd_mul (hf.regular.continuous.comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun x => hC (x-k))
  simp_rw [mul_sub]
  rw [integral_sub (smooth_mul hf (hu.finite.comp_add_right _)) (smooth_mul hf hu.finite),
    shift_pair,← integral_sub hj (smooth_mul hf hu.finite)]
  apply integral_congr_ae
  filter_upwards with x
  change f (x-k) * u x - f x * u x = -(∫ t, diff f k (x-t • k) * u x ∂unitTime)
  rw [← sub_mul,← hf.line_integral k x,integral_neg,integral_mul_const,neg_mul]

theorem segment_bound (hu : SummableField u) (hv : BVData D u ν g)
    (hs : IsOpen S) (hb : Bornology.IsBounded S) (hk : S ⊆ strip D k)
    (hw : ContinuousOn w S) (ha : 0 < a)
    (hl : ∀ x ∈ S, a ≤ w x) (hr : ∀ x ∈ S, w x ≤ b)
    {F : ℝ × E → ℝ} (hi : Integrable F (unitTime.prod ν))
    (hn : ∀ p, 0 ≤ F p)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, ∀ y, y-t • k ∈ S →
        w (y-t • k) * |⟪k,g y⟫| ≤ F (t,y)) :
    (∫ x in S, w x * rawJump u k x) ≤ ∫ p, F p ∂unitTime.prod ν := by
  have := hv.finite
  have : IsFiniteMeasure ((vol).restrict S) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  refine scalar_dual (((hu.finite.comp_add_right k).sub hu.finite).integrableOn)
    hs hb (ae_restrict_mem hs.measurableSet) hw ha hl hr ?_
  intro f hf
  have ht : Test (strip D k) f := ⟨hf.regular,hf.compact,hf.inside.trans hk⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
    mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport (mt (@hf.inside x) hx)) _)]
  change (∫ x, f x * (u (x+k)-u x)) ≤ _
  rw [swept_id ht hu hv,← integral_neg]
  refine integral_mono_ae (swept_int ht hv.mem k).neg hi ?_
  have htime : ∀ᵐ p ∂unitTime.prod ν, p.1 ∈ Icc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [htime] with p hp
  change -(f (p.2-p.1 • k) * ⟪k,g p.2⟫) ≤ F p
  by_cases hx : p.2-p.1 • k ∈ S
  · refine (neg_le_abs _).trans ?_
    rw [abs_mul,← Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hf.bound _ hx) (abs_nonneg _)).trans (hm p.1 hp p.2 hx)
  rw [image_eq_zero_of_notMem_tsupport (mt (@hf.inside (p.2-p.1 • k)) hx),zero_mul,neg_zero]
  exact hn _

#print axioms swept_int
#print axioms swept_id
#print axioms segment_bound

end NonLocalLib.Application.G5.Variation

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric Module
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Kernel.BondScale (increment Regular tests tests_finite)
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S K A : Set E} {ρ : E → ℝ}
    {a b c : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
    {V : Finset E} {R δ L B M r κ : ℝ} {x h k : E} {u v : E → ℝ}

local notation "vol" => (volume : Measure E)
open scoped ContDiff RealInnerProductSpace
variable {ν : Measure E} {z : E} {g : E → E} {f φ : E → ℝ}

attribute [local instance] time_prob
variable {t : ℝ} {w : E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ends {x k : E} (hx : x ∈ strip D k) : x ∈ D ∧ x+k ∈ D := by
  exact ⟨by simpa using hx 0 (left_mem_Icc.mpr zero_le_one),
    by simpa using hx 1 (right_mem_Icc.mpr zero_le_one)⟩

theorem local_leg (hd : IsOpen D) (hb : Bornology.IsBounded D)
    (hu : SummableField u) (hv : BVData D u ν g) (ha : IsOpen A)
    (hk : ‖k‖ ≤ R) {m : E → ℝ} (hn : ∀ y, 0 ≤ m y) (hi : Integrable m ν)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, ∀ y, y-t • k ∈ A → ‖g y‖ ≤ m y) :
    (∫ x in strip D k ∩ A, rawJump u k x) ≤ R * ∫ y, m y ∂ν := by
  have := hv.finite
  have hs := (open_strip hd k).inter ha
  have hS : strip D k ∩ A ⊆ D := fun _ hx => (ends hx.1).1
  have hj : Integrable (fun p : ℝ × E => R * m p.2) (unitTime.prod ν) :=
    (hi.comp_snd _).const_mul R
  have he : (∫ p : ℝ × E, R * m p.2 ∂unitTime.prod ν) = R * ∫ y, m y ∂ν := by
    rw [integral_prod _ hj]
    simp [integral_const_mul]
  have ht := segment_bound hu hv hs (hb.subset hS) inter_subset_left
    (w:=fun _ => (1:ℝ)) continuousOn_const zero_lt_one
    (fun _ _ => le_rfl) (b:=1) (fun _ _ => le_rfl) hj
    (fun p => mul_nonneg ((norm_nonneg _).trans hk) (hn _)) (by
      intro t ht y hy
      rw [one_mul]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hk (hm t ht y hy.2) (norm_nonneg _) ((norm_nonneg _).trans hk)))
  simpa only [one_mul,he] using ht

theorem local_shift (H : Detours D V δ L) (hb : Bornology.IsBounded D)
    (hu : SummableField u) (hv : BVData D u ν g)
    (hR : R ∈ Ioc (0:ℝ) δ) (hh : ‖h‖ ≤ R) (hs : MeasurableSet S)
    (ha : IsOpen A) (hsa : ∀ x ∈ S, x ∈ A ∧ x+h ∈ A)
    {m : E → ℝ} (hn : ∀ y, 0 ≤ m y) (hi : Integrable m ν)
    (hm : ∀ k : E, ‖k‖ ≤ L*R → ∀ t ∈ Icc (0:ℝ) 1, ∀ y, y-t • k ∈ A → ‖g y‖ ≤ m y) :
    (∫ x in S, |increment D u h x|) ≤ (V.card*2*L * ∫ y, m y ∂ν) * R := by
  refine (paths H hu hR hh hs ha.measurableSet hsa
    (fun k hk => local_leg H.openSet hb hu hv ha hk hn hi (hm k hk))).trans_eq ?_
  ring

theorem uniform_shift (H : Detours D V δ L) (hb : Bornology.IsBounded D)
    (hu : SummableField u) (hv : BVData D u ν g) :
    ∃ C > (0:ℝ), ∀ k : E, shift D u k ≤ C * ‖k‖ := by
  let C : ℝ := V.card*2*L * ∫ y, ‖g y‖ ∂ν
  have hl := H.speed
  have hd := H.radius
  have hc : 0 ≤ C := by
    have := zero_le_one.trans hl
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  have ht : 0 ≤ total u := integral_nonneg fun _ => abs_nonneg _
  refine ⟨C+(2*total u/δ+1),by positivity,fun k => ?_⟩
  rw [add_mul]
  by_cases he : k = 0
  · simp [he,shift,increment]
  have hk := norm_pos_iff.mpr he
  by_cases hδ : ‖k‖ ≤ δ
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have hs := local_shift H hb hu hv (R:=‖k‖) (h:=k) ⟨hk,hδ⟩ le_rfl
      MeasurableSet.univ isOpen_univ (fun _ _ => ⟨trivial,trivial⟩)
      (fun _ => norm_nonneg _) hv.mem.norm (fun _ _ _ _ _ _ => le_rfl)
    simpa only [setIntegral_univ,shift,C] using hs
  apply le_add_of_nonneg_of_le (by positivity)
  refine (shift_bound hu H.openSet.measurableSet k).trans ?_
  rw [add_mul]
  exact le_add_of_le_of_nonneg
    ((div_mul_cancel₀ (2*total u) hd.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (le_of_not_ge hδ) (by positivity))) (by positivity)

#print axioms ends
#print axioms local_leg
#print axioms local_shift
#print axioms uniform_shift

end NonLocalLib.Application.G5.Variation

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric Module
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Kernel.BondScale (increment Regular tests tests_finite)
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S K A : Set E} {ρ : E → ℝ}
    {a b c : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
    {V : Finset E} {R δ L B M r κ : ℝ} {x h k : E} {u v : E → ℝ}

local notation "vol" => (volume : Measure E)
open scoped ContDiff RealInnerProductSpace
variable {ν : Measure E} {z : E} {g : E → E} {f φ : E → ℝ}

attribute [local instance] time_prob
variable {t : ℝ} {w : E → ℝ}

theorem interior_mass (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hv : BVData D u ν g) (hc : 0 < c) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ D ∧ (∫ y, Kᶜ.indicator (fun y => ‖g y‖) y ∂ν) < c := by
  obtain ⟨θ,hθ,ht⟩ := interior_cuts ho hb
  let W := fun n => (tsupport (θ n))ᶜ.indicator (fun y => ‖g y‖)
  have he : Tendsto (fun n => ∫ y, W n y ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero E ℝ (μ:=ν)]
    refine tendsto_integral_of_dominated_convergence (fun y => ‖g y‖)
      (fun n => (hv.mem.norm.indicator
        (isClosed_tsupport (θ n)).measurableSet.compl).aestronglyMeasurable)
      hv.mem.norm (fun n => Eventually.of_forall fun y => ?_) ?_
    · simpa only [Real.norm_of_nonneg (norm_nonneg _)] using
        norm_indicator_le_norm_self (s:=(tsupport (θ n))ᶜ) (fun y => ‖g y‖) y
    · have hs : ∀ᵐ y ∂ν, y ∈ D := ae_iff.mpr hv.inside
      filter_upwards [hs] with y hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ht y hy] with n hn
      have hmem : y ∈ tsupport (θ n) := subset_closure (show θ n y ≠ 0 by rw [hn]; exact one_ne_zero)
      exact (indicator_of_notMem (notMem_compl_iff.mpr hmem) _).symm
  obtain ⟨n,hn⟩ := (he.eventually (gt_mem_nhds hc)).exists
  exact ⟨_,(hθ n).2.1,(hθ n).2.2.1,hn⟩

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem near_endpoints {y : E} (hy : y ∈ cthickening R K) (hr : 0 ≤ R)
    (hxy : dist x y ≤ R) : x ∈ cthickening (R+R) K :=
  cthickening_cthickening_subset hr hr K (mem_cthickening_of_dist_le x y R _ hy hxy)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem avoids_interior (hh : ‖h‖ ≤ R) (hr : 0 ≤ R) (hD : cthickening (3*R) K ⊆ D)
    (hx : x ∈ (strip D h)ᶜ) :
    x ∈ (cthickening R K)ᶜ ∧ x+h ∈ (cthickening R K)ᶜ := by
  have hy : x ∉ cthickening (R+R) K := by
    intro he
    apply hx
    intro t ht
    have hm : dist (x+t • h) x ≤ R := by
      rw [dist_self_add_left,norm_smul,Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hh
    apply hD
    rw [show 3*R = R + (R+R) by ring]
    exact cthickening_cthickening_subset hr (add_nonneg hr hr) K
      (mem_cthickening_of_dist_le _ _ _ _ he hm)
  refine ⟨fun hx => hy (cthickening_mono (le_add_of_nonneg_right hr) K hx),
    fun hx => hy (near_endpoints hx hr ?_)⟩
  rw [dist_self_add_right]
  exact hh

theorem outside_small (H : Detours D V δ L) (hb : Bornology.IsBounded D)
    (hu : SummableField u) (hv : BVData D u ν g) (hc : 0 < c) :
    ∃ s > (0:ℝ), ∀ h : E, ‖h‖ ≤ s →
      (∫ x in (strip D h)ᶜ, |increment D u h x|) ≤ c * ‖h‖ := by
  have hl := zero_lt_one.trans_le H.speed
  let C : ℝ := V.card*2*L
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨K,hK,hKD,hsmall⟩ := interior_mass H.openSet hb hv
    (show 0 < c/(C+1) by positivity)
  obtain ⟨d,hd,hne⟩ := hK.exists_cthickening_subset_open H.openSet hKD
  refine ⟨min δ (d/(3*L)),lt_min H.radius (by positivity),fun h hh => ?_⟩
  by_cases he : h = 0
  · simp [he,increment]
  have hr := norm_pos_iff.mpr he
  obtain ⟨hδ,hlim⟩ := le_min_iff.mp hh
  let R := L * ‖h‖
  have ht := le_mul_of_one_le_left hr.le H.speed
  have hR := hr.le.trans ht
  have hD : cthickening (3*R) K ⊆ D := (cthickening_mono
    (show 3*R ≤ d by unfold R; linarith only [(le_div_iff₀ (by positivity : 0 < 3*L)).mp hlim]) K).trans hne
  let m := Kᶜ.indicator (fun y => ‖g y‖)
  have hm (y) : 0 ≤ m y := indicator_nonneg (fun _ _ => norm_nonneg _) _
  have hi := hv.mem.norm.indicator hK.measurableSet.compl
  have ha : IsOpen (cthickening R K)ᶜ := isClosed_cthickening.isOpen_compl
  refine (local_shift H hb hu hv (R:=‖h‖) ⟨hr,hδ⟩ le_rfl
    (open_strip H.openSet h).measurableSet.compl ha
    (fun _ hx => avoids_interior ht hR hD hx) hm hi ?_).trans ?_
  · intro k hk t hT y hy
    have hnk : y ∉ K := by
      intro hmem
      apply hy
      apply mem_cthickening_of_dist_le _ y R _ hmem
      rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
        Real.norm_of_nonneg hT.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hT.2).trans hk
    rw [show m y = ‖g y‖ from indicator_of_mem (mem_compl hnk) _]
  · apply mul_le_mul_of_nonneg_right _ hr.le
    have ht' : 0 ≤ ∫ y, m y ∂ν := integral_nonneg hm
    change C * (∫ y, m y ∂ν) ≤ c
    change (∫ y, m y ∂ν) < c/(C+1) at hsmall
    linarith only [(lt_div_iff₀ (by positivity : 0 < C+1)).mp hsmall,ht']

#print axioms interior_mass
#print axioms near_endpoints
#print axioms avoids_interior
#print axioms outside_small

end NonLocalLib.Application.G5.Variation
