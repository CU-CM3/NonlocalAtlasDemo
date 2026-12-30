module

public import Mathlib.Probability.Martingale.OptionalStopping
public import NonLocalLib.Application.H5ClockEquation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5 · Left endpoints, compact localization and averaged error

Meerschaert and Straka (2014), Theorem 4.1. Evaluate the left step
strictly before a grid point. The comparison at a jump uses the left
limit. Localize the path before estimating a stochastic integral.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

def leftIndex (m : ℕ) (s : ℝ) := ⌈(m:ℝ)*s⌉₊ - 1

def knot (r : ℝ≥0) (m i : ℕ) := r * Real.toNNReal ((i:ℝ) / m)

theorem measurable_leftIndex (m : ℕ) : Measurable (leftIndex m) := by
  apply Monotone.measurable
  intro s t h
  exact Nat.sub_le_sub_right (Nat.ceil_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m))) 1

theorem knot_le (hi : i ≤ m) : knot r m i ≤ r := by
  unfold knot
  apply mul_le_of_le_one_right zero_le
  rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ (by positivity),NNReal.coe_one]
  rcases eq_or_ne m 0 with h|h
  · simp [h]
  exact div_le_one_of_le₀ (by exact_mod_cast hi) (by positivity)

theorem leftIndex_bounds (hm : 0 < m) (hs : 0 < s) :
    s - 1/(m:ℝ) ≤ (leftIndex m s:ℝ)/m ∧ (leftIndex m s:ℝ)/m < s := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hx : 0 < ⌈(m:ℝ)*s⌉₊ := Nat.ceil_pos.mpr (mul_pos hp hs)
  constructor
  · rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne',leftIndex,Nat.cast_sub hx,Nat.cast_one]
    rw [mul_comm]
    exact sub_le_sub (Nat.le_ceil _) le_rfl
  rw [div_lt_iff₀ hp,mul_comm s,← Nat.lt_ceil,leftIndex]
  omega

theorem knots_from_below (hr : 0 < r) (hs : 0 < s) :
    Tendsto (fun m => knot r m (leftIndex m s)) atTop (𝓝[<] (r*s.toNNReal)) := by
  apply tendsto_nhdsWithin_iff.mpr
  have hl : Tendsto (fun m : ℕ => s - 1/(m:ℝ)) atTop (𝓝 s) := by
    simpa using (tendsto_const_nhds (x:=s)).sub tendsto_one_div_atTop_nhds_zero_nat
  constructor
  · apply Tendsto.const_mul
    apply NNReal.tendsto_coe.mp
    rw [Real.coe_toNNReal _ hs.le]
    have aux (m : ℕ) : ((Real.toNNReal ((leftIndex m s:ℝ)/m)):ℝ) = (leftIndex m s:ℝ)/m := by
      rw [Real.coe_toNNReal _ (by positivity)]
    simp only [aux]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
      ((eventually_gt_atTop 0).mono fun _ hm => (leftIndex_bounds hm hs).1)
      ((eventually_gt_atTop 0).mono fun _ hm => (leftIndex_bounds hm hs).2.le)
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact mul_lt_mul_of_pos_left ((Real.toNNReal_lt_toNNReal_iff hs).mpr
    (leftIndex_bounds hm hs).2) hr

#print axioms measurable_leftIndex
#print axioms knot_le
#print axioms leftIndex_bounds
#print axioms knots_from_below

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem path_local_bound (Y : Path X) (u : ℝ≥0) :
    ∃ K : ℝ, ∀ᶠ s in 𝓝 u, ‖Y s‖ ≤ K := by
  have left : ∃ K : ℝ, ∀ᶠ s in 𝓝[<] u, ‖Y s‖ ≤ K := by
    rcases eq_zero_or_pos u with h|h
    · subst u
      exact ⟨0,by simp⟩
    obtain ⟨z,hz⟩ := Y.property.left u h
    exact ⟨_,(hz.norm.eventually (ge_mem_nhds (lt_add_one ‖z‖)))⟩
  obtain ⟨K,hK⟩ := left
  refine ⟨max K (‖Y u‖+1),?_⟩
  rw [← nhdsLT_sup_nhdsGE,show 𝓝[≥] u = 𝓝[>] u ⊔ pure u by
    rw [show Ici u = Ioi u ∪ {u} by ext; simp [le_iff_eq_or_lt],
      nhdsWithin_union,nhdsWithin_singleton],Filter.eventually_sup,Filter.eventually_sup]
  refine ⟨hK.mono (fun _ hs => hs.trans (le_max_left _ _)),?_,?_⟩
  · exact (Y.property.right u).norm.eventually
      (ge_mem_nhds ((lt_add_one _).trans_le (le_max_right _ _)))
  exact eventually_pure.mpr ((lt_add_one _).le.trans (le_max_right _ _))

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem path_compact_bound (Y : Path X) (r : ℝ≥0) :
    ∃ K : ℕ, ∀ s ≤ r, ‖Y s‖ ≤ K := by
  choose B hB using path_local_bound Y
  obtain ⟨S,_,hS⟩ := (isCompact_Icc (a:=(0:ℝ≥0)) (b:=r)).elim_nhds_subcover
    (fun u => {s | ‖Y s‖ ≤ B u}) (fun u _ => hB u)
  obtain ⟨c,hc⟩ := (S.finite_toSet.image B).bddAbove
  obtain ⟨K,hK⟩ := exists_nat_gt c
  refine ⟨K,fun s hs => ?_⟩
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hS (show s ∈ Icc (0:ℝ≥0) r from ⟨zero_le,hs⟩))
  obtain ⟨hx',hx''⟩ := mem_iUnion.mp hx
  exact (show ‖Y s‖ ≤ B x from hx'').trans ((hc (mem_image_of_mem _ hx')).trans hK.le)

#print axioms path_local_bound
#print axioms path_compact_bound

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

def startStep (r : ℝ≥0) (m : ℕ) (Y : Path X) (s : ℝ) : X × ℝ :=
  Y (knot r m (leftIndex m s))

def preJump (r : ℝ≥0) (Y : Path X) (s : ℝ) : X × ℝ :=
  sample true (r*s.toNNReal) Y

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem startStep_preJump (r : ℝ≥0) (Y : Path X) (hs : 0 < s) :
    Tendsto (fun m => startStep r m Y s) atTop (𝓝 (preJump r Y s)) := by
  rcases eq_zero_or_pos r with h|h
  · simp only [startStep,knot,preJump,h,zero_mul,sample_zero]
    exact tendsto_const_nhds
  have ht := mul_pos h (Real.toNNReal_pos.mpr hs)
  obtain ⟨z,hz⟩ := Y.property.left _ ht
  unfold preJump sample
  rw [show limUnder atTop (fun n => Y (timeAt true n (r*s.toNNReal))) = z from
    (hz.comp (from_left ht)).limUnder_eq]
  exact hz.comp (knots_from_below h hs)

omit [NormedSpace ℝ X] [BorelSpace X] [ProperSpace X] in
theorem measurable_startStep (r : ℝ≥0) (m : ℕ) :
    Measurable (fun y : Path X × ℝ => startStep r m y.1 y.2) :=
  (measurable_from_prod_countable_left
    (f:=fun y : Path X × ℕ => y.1 (knot r m y.2))
    (fun i => slot_meas (Y:=X) (knot r m i))).comp
    (measurable_fst.prodMk ((measurable_leftIndex m).comp measurable_snd))

omit [NormedSpace ℝ X] in
theorem measurable_preJump (r : ℝ≥0) :
    Measurable (fun y : Path X × ℝ => preJump r y.1 y.2) :=
  (sample_meas true).comp
    ((measurable_const.mul measurable_snd.real_toNNReal).prodMk measurable_fst)

#print axioms startStep_preJump
#print axioms measurable_startStep
#print axioms measurable_preJump

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

open TopologicalSpace

def along (Y : Ω → Path X) (r : ℝ≥0) (R : ℝ) : Set Ω :=
  {ω | ∀ s ≤ r, ‖Y ω s‖ ≤ R}

omit [NormedSpace ℝ X] [ProperSpace X] in
theorem along_meas {Y : Ω → Path X} (hY : Measurable Y) (r : ℝ≥0) (R : ℝ) :
    MeasurableSet (along Y r R) := by
  have eq : along Y r R = {ω | ‖Y ω r‖ ≤ R} ∩
      ⋂ i : ℕ, {ω | denseSeq ℝ≥0 i < r → ‖Y ω (denseSeq ℝ≥0 i)‖ ≤ R} := by
    ext ω
    constructor
    · intro h
      exact ⟨h r le_rfl,mem_iInter.mpr fun i hi => h _ hi.le⟩
    intro h s hs
    rcases hs.eq_or_lt with hs|hs
    · subst s; exact h.1
    have ht := from_right s
    have hb := (tendsto_nhdsWithin_iff.mp ht).1.eventually (gt_mem_nhds hs)
    apply le_of_tendsto ((Y ω).property.right s |>.comp ht).norm
    filter_upwards [hb] with n hn
    change ‖Y ω (timeAt false n s)‖ ≤ R
    simp only [timeAt,Bool.false_eq_true,false_and,ite_false] at hn ⊢
    exact mem_iInter.mp h.2 _ hn
  rw [eq]
  refine (measurableSet_le ((slot_meas _).comp hY).norm measurable_const).inter
    (MeasurableSet.iInter ?_)
  intro i
  by_cases hi : denseSeq ℝ≥0 i < r
  · simp only [hi, true_implies]
    exact measurableSet_le ((slot_meas _).comp hY).norm measurable_const
  simp [hi]

omit [NormedSpace ℝ X] [ProperSpace X] in
theorem localization {Y : Ω → Path X} (hY : Measurable Y) (r : ℝ≥0) (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ MeasurableSet (along Y r R) ∧ μ.real (along Y r R)ᶜ ≤ δ := by
  let S := fun i : ℕ => (along Y r (i:ℝ))ᶜ
  have hs : Antitone S := by
    intro i j hij
    exact compl_subset_compl.mpr fun ω h t ht => (h t ht).trans (by exact_mod_cast hij)
  have h0 : ⋂ i, S i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro ω h
    obtain ⟨i,hi⟩ := path_compact_bound (Y ω) r
    exact mem_iInter.mp h i hi
  have h := tendsto_measure_iInter_atTop (μ:=μ) (s:=S)
    (fun i => (along_meas hY r (i:ℝ)).compl.nullMeasurableSet) hs
    ⟨0,measure_ne_top _ _⟩
  rw [h0, measure_empty] at h
  have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simp only [ENNReal.toReal_zero] at hh
  obtain ⟨i,hi,hi'⟩ := ((eventually_gt_atTop (0:ℕ)).and (hh.eventually (ge_mem_nhds hδ))).exists
  exact ⟨i,by positivity,along_meas hY _ _,hi'⟩

#print axioms along_meas
#print axioms localization

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

def radial (R : ℝ) (x : X × ℝ) : X × ℝ := (R / max R ‖x‖) • x

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem radial_continuous (hR : 0 < R) : Continuous (radial (X:=X) R) := by
  exact (continuous_const.div (continuous_const.max continuous_norm)
    fun x => (hR.trans_le (le_max_left _ _)).ne').smul continuous_id

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem radial_inside (hR : 0 < R) {x : X × ℝ} (hx : ‖x‖ ≤ R) :
    radial R x = x := by
  rw [radial,max_eq_left hx,div_self hR.ne',one_smul]

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem radial_bound (hR : 0 < R) (x : X × ℝ) : ‖radial R x‖ ≤ R := by
  have hm : 0 < max R ‖x‖ := hR.trans_le (le_max_left _ _)
  rw [radial,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hR hm),div_mul_eq_mul_div,
    div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le

def errorSize (R : ℝ) (r : ℝ≥0) (m : ℕ) (Y : Path X) (s : ℝ) :=
  ‖radial R (preJump r Y s) - radial R (startStep r m Y s)‖

def weightError (R : ℝ) (r : ℝ≥0) (m : ℕ) (Y : Path X) (s : ℝ) :=
  errorSize R r m Y s + errorSize R r m Y s ^ 2

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem weight_range (hR : 0 < R) (r : ℝ≥0) (m : ℕ) (Y : Path X) (s : ℝ) :
    weightError R r m Y s ∈ Icc (0:ℝ) (2*R+(2*R)^2) := by
  have h : errorSize R r m Y s ≤ 2*R := by
    rw [errorSize,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (radial_bound hR _) (radial_bound hR _))
  have h' : 0 ≤ errorSize R r m Y s := norm_nonneg _
  exact ⟨add_nonneg h' (sq_nonneg _),add_le_add h (pow_le_pow_left₀ h' h _)⟩

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem weight_limit (hR : 0 < R) (r : ℝ≥0) (Y : Path X) (hs : 0 < s) :
    Tendsto (fun m => weightError R r m Y s) atTop (𝓝 0) := by
  have h : Tendsto (fun m => errorSize R r m Y s) atTop (𝓝 0) := by
    have ht := (radial_continuous hR).continuousAt.tendsto.comp (startStep_preJump r Y hs)
    simpa [Function.comp_def,errorSize] using
      ((tendsto_const_nhds (x:=radial R (preJump r Y s))).sub ht).norm
  simpa [weightError] using h.add (h.pow 2)

theorem weight_meas (hR : 0 < R) (r : ℝ≥0) (m : ℕ) :
    Measurable (fun y : Path X × ℝ => weightError R r m y.1 y.2) := by
  have h := (((radial_continuous (X:=X) hR).measurable.comp (measurable_preJump r)).sub
    ((radial_continuous hR).measurable.comp (measurable_startStep r m))).norm
  exact h.add (h.pow_const 2)

#print axioms radial_continuous
#print axioms radial_inside
#print axioms radial_bound
#print axioms weight_range
#print axioms weight_limit
#print axioms weight_meas

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

abbrev unitSpan := volume.restrict (Ioc (0:ℝ) 1)

def averageGap (R : ℝ) (r : ℝ≥0) (m : ℕ) (Y : Path X) :=
  ∫ s, weightError R r m Y s ∂unitSpan

omit [NormedSpace ℝ X] [BorelSpace X] [ProperSpace X] in
theorem measurable_at_path {g : Path X → ℝ → ℝ} (Y : Path X)
    (hg : Measurable (fun y : Path X × ℝ => g y.1 y.2)) :
    Measurable (g Y) :=
  hg.comp (show Measurable fun s : ℝ => (Y,s) from measurable_const.prodMk measurable_id)

theorem weight_on_time (hR : 0 < R) (r : ℝ≥0) (m : ℕ) (Y : Path X) :
    Measurable (weightError R r m Y) :=
  measurable_at_path (g:=weightError R r m) Y (weight_meas hR r m)

theorem integrable_weight (hR : 0 < R) (r : ℝ≥0) (m : ℕ) (Y : Path X) :
    Integrable (weightError R r m Y) unitSpan := by
  refine (integrable_const (μ:=unitSpan) (2*R+(2*R)^2)).mono'
    (weight_on_time hR r m Y).aestronglyMeasurable ?_
  filter_upwards with s
  have h := weight_range hR r m Y s
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

theorem gap_range (hR : 0 < R) (r : ℝ≥0) (m : ℕ) (Y : Path X) :
    averageGap R r m Y ∈ Icc (0:ℝ) (2*R+(2*R)^2) := by
  refine ⟨integral_nonneg (fun s => (weight_range hR r m Y s).1),?_⟩
  have h := integral_mono (integrable_weight hR r m Y)
    (integrable_const (μ:=unitSpan) (2*R+(2*R)^2)) (fun s => (weight_range hR r m Y s).2)
  simpa [unitSpan,setIntegral_const,Real.volume_real_Ioc,averageGap] using h

theorem gap_limit (hR : 0 < R) (r : ℝ≥0) (Y : Path X) :
    Tendsto (fun m => averageGap R r m Y) atTop (𝓝 0) := by
  rw [← integral_zero ℝ ℝ (μ:=unitSpan)]
  refine tendsto_integral_of_dominated_convergence (F:=fun m => weightError R r m Y)
    (fun _ => 2*R+(2*R)^2) (fun m => (integrable_weight hR r m Y).1)
    (integrable_const _) ?_ ?_
  · intro m
    filter_upwards with s
    have h := weight_range hR r m Y s
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2
  exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun _ hs =>
    weight_limit hR r Y hs.1)

theorem gap_meas (hR : 0 < R) (r : ℝ≥0) (m : ℕ) :
    Measurable (averageGap (X:=X) R r m) :=
  ((weight_meas hR r m).stronglyMeasurable.integral_prod_right' (ν:=unitSpan)).measurable

theorem integrable_gap {Y : Ω → Path X} (hY : Measurable Y) (hR : 0 < R) (r : ℝ≥0) (m : ℕ) :
    Integrable (fun ω => averageGap R r m (Y ω)) μ := by
  refine (integrable_const (μ:=μ) (2*R+(2*R)^2)).mono'
    ((gap_meas hR r m).comp hY).aestronglyMeasurable ?_
  filter_upwards with ω
  have h := gap_range hR r m (Y ω)
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

theorem mean_gap_limit {Y : Ω → Path X} (hY : Measurable Y) (hR : 0 < R) (r : ℝ≥0) :
    Tendsto (fun m => ∫ ω, averageGap R r m (Y ω) ∂μ) atTop (𝓝 0) := by
  rw [← integral_zero Ω ℝ (μ:=μ)]
  refine tendsto_integral_of_dominated_convergence (F:=fun m ω => averageGap R r m (Y ω))
    (fun _ => 2*R+(2*R)^2) (fun m => (integrable_gap hY hR r m).1)
    (integrable_const _) ?_ (Eventually.of_forall fun ω => gap_limit hR r (Y ω))
  intro m
  filter_upwards with ω
  have h := gap_range hR r m (Y ω)
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

#print axioms measurable_at_path
#print axioms weight_on_time
#print axioms integrable_weight
#print axioms gap_range
#print axioms gap_limit
#print axioms gap_meas
#print axioms integrable_gap
#print axioms mean_gap_limit

end NonLocalLib.Application.H5Path
