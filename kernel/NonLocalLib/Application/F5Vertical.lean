module

public import NonLocalLib.Application.F5Stability
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

/-!
# F5 · vertical sections of a cylinder

For a horizontal pair p and a vertical displacement h, integrate over
the first vertical coordinate. The active set of coordinates has length
at most twice the window length. Keeping one extra copy of the exterior
phase in the profile allows the lower bound to use *directed* interactions.
-/

namespace NonLocalLib.Application.F5Vertical

open MeasureTheory Set Filter Topology
open scoped Classical ENNReal

variable {X : Type*} {B E F : Set X} {L : ℝ} {C : Set (X × ℝ)}

def bit (E : Set X) (x : X) := E.indicator (fun _ => (1:ℝ)) x

def span (L : ℝ) := Ioc (-L/2) (L/2)

def column (E : Set X) := E ×ˢ (univ : Set ℝ)

def box (B : Set X) (L : ℝ) := B ×ˢ span L

def touches (B : Set X) (p : X × X) := p.1 ∈ B ∨ p.2 ∈ B

def jump (B E : Set X) (p : X × X) :=
  if touches B p then max (bit E p.1 - bit E p.2) 0 else 0

def active (B : Set X) (L : ℝ) (p : X × X) (h : ℝ) :=
  {t : ℝ | (p.1,t) ∈ box B L ∨ (p.2,t+h) ∈ box B L}

def pay (B : Set X) (L : ℝ) (C : Set (X × ℝ)) (p : X × X) (h : ℝ) (t : ℝ) :=
  (active B L p h).indicator (fun t => max (bit C (p.1,t) - bit C (p.2,t+h)) 0) t

def spent (B : Set X) (L : ℝ) (C : Set (X × ℝ)) (p : X × X) (h : ℝ) :=
  ∫ t, pay B L C p h t

def sectionMass (L : ℝ) (C : Set (X × ℝ)) (x : X) := ∫ t in span L, bit C (x,t)

def profile (L : ℝ) (E : Set X) (C : Set (X × ℝ)) (x : X) :=
  L * bit E x + sectionMass L C x

def rise (B : Set X) (f : X → ℝ) (p : X × X) :=
  if touches B p then max (f p.1 - f p.2) 0 else 0

def trial (L : ℝ) (E F : Set X) :=
  (F ×ˢ span L) ∪ (E ×ˢ (span L)ᶜ)

theorem bit_eq (E : Set X) (x : X) : bit E x = if x ∈ E then 1 else 0 := rfl

theorem bit_nn (E : Set X) (x : X) : 0 ≤ bit E x :=
  indicator_nonneg (fun _ _ => zero_le_one) _

theorem bit_le (E : Set X) (x : X) : bit E x ≤ 1 := by
  rw [bit_eq]
  split <;> norm_num

theorem jump_nn (B E : Set X) (p : X × X) : 0 ≤ jump B E p := by
  unfold jump
  split
  · exact le_max_right _ _
  exact le_rfl

theorem rise_nn (B : Set X) (f : X → ℝ) (p : X × X) : 0 ≤ rise B f p := by
  unfold rise
  split
  · exact le_max_right _ _
  exact le_rfl

theorem jump_col (B E : Set X) (p : X × X) (L h t : ℝ) :
    pay B L (column E) p h t = bit (active B L p h) t * jump B E p := by
  by_cases ht : t ∈ active B L p h
  · have hp : touches B p := ht.imp (fun h => h.1) (fun h => h.1)
    simp [pay,ht,bit_eq,jump,hp,column]
  simp [pay,ht,bit_eq]

theorem span_mass (hl : 0 < L) : volume.real (span L) = L := by
  rw [span,Real.volume_real_Ioc_of_le (by linarith)]
  ring

theorem bit_int (L : ℝ) : Integrable (bit (span L)) :=
  (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (measure_Ioc_lt_top.ne))

theorem bit_sum (hl : 0 < L) : (∫ t, bit (span L) t) = L := by
  unfold bit
  rw [integral_indicator (show MeasurableSet (span L) from measurableSet_Ioc), setIntegral_const, smul_eq_mul,mul_one,span_mass hl]

theorem bit_move (hl : 0 < L) (h : ℝ) : (∫ t, bit (span L) (t+h)) = L := by
  rw [integral_add_right_eq_self,bit_sum hl]

theorem move_int (L h : ℝ) : Integrable (fun t => bit (span L) (t+h)) :=
  ((measurePreserving_add_right volume h).integrable_comp (bit_int L).aestronglyMeasurable).mpr
    (bit_int L)

theorem active_meas (B : Set X) (L : ℝ) (p : X × X) (h : ℝ) :
    MeasurableSet (active B L p h) := by
  change MeasurableSet ({t : ℝ | p.1 ∈ B ∧ t ∈ span L} ∪
    {t : ℝ | p.2 ∈ B ∧ t+h ∈ span L})
  exact ((MeasurableSet.const _).inter measurableSet_Ioc).union
    ((MeasurableSet.const _).inter ((measurable_id.add_const h) measurableSet_Ioc))

theorem act_le (B : Set X) (L : ℝ) (p : X × X) (h t : ℝ) :
    bit (active B L p h) t ≤ bit (span L) t + bit (span L) (t+h) := by
  rw [bit_eq (active B L p h)]
  split
  next ht =>
    rcases ht with hx|hy
    · rw [bit_eq _ t,ite_eq_left hx.2]
      exact le_add_of_nonneg_right (bit_nn _ _)
    rw [bit_eq _ (t+h),ite_eq_left hy.2]
    exact le_add_of_nonneg_left (bit_nn _ _)
  exact add_nonneg (bit_nn _ _) (bit_nn _ _)

theorem act_int (B : Set X) (L : ℝ) (p : X × X) (h : ℝ) :
    Integrable (bit (active B L p h)) := by
  refine ((bit_int L).add (move_int L h)).mono'
    (measurable_const.indicator (active_meas B L p h)).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (bit_nn _ _)]
  exact act_le _ _ _ _ _

theorem act_upper (hl : 0 < L) (B : Set X) (p : X × X) (h : ℝ) :
    (∫ t, bit (active B L p h) t) ≤ 2*L := by
  have hi : Integrable (fun t => bit (span L) t + bit (span L) (t+h)) :=
    (bit_int L).add (move_int L h)
  refine (integral_mono (act_int B L p h) hi (act_le _ _ _ _)).trans_eq ?_
  rw [integral_add (bit_int L) (move_int L h),bit_sum hl,bit_move hl,two_mul]

theorem spent_col (B E : Set X) (L : ℝ) (p : X × X) (h : ℝ) :
    spent B L (column E) p h = (∫ t, bit (active B L p h) t) * jump B E p := by
  unfold spent
  simp_rw [jump_col,integral_mul_const]

theorem base_lower (hl : 0 < L) (B E : Set X) (p : X × X) (h : ℝ) :
    L * jump B E p ≤ spent B L (column E) p h := by
  rw [spent_col]
  by_cases hp : touches B p
  · apply mul_le_mul_of_nonneg_right _ (jump_nn _ _ _)
    rcases hp with hx|hy
    · conv_lhs => rw [← bit_sum hl]
      refine integral_mono (bit_int L) (act_int _ _ _ _) fun t => ?_
      by_cases ht : t ∈ span L
      · rw [bit_eq _ t,ite_eq_left ht,bit_eq,ite_eq_left (show t ∈ active B L p h from Or.inl ⟨hx,ht⟩)]
      rw [bit_eq _ t,ite_eq_right ht]
      exact bit_nn _ _
    conv_lhs => rw [← bit_move hl h]
    refine integral_mono (move_int L h) (act_int _ _ _ _) fun t => ?_
    by_cases ht : t+h ∈ span L
    · rw [bit_eq _ (t+h),ite_eq_left ht,bit_eq,ite_eq_left (show t ∈ active B L p h from Or.inr ⟨hy,ht⟩)]
    rw [bit_eq _ (t+h),ite_eq_right ht]
    exact bit_nn _ _
  simp [jump,hp]

theorem base_upper (hl : 0 < L) (B E : Set X) (p : X × X) (h : ℝ) :
    spent B L (column E) p h ≤ 2*L * jump B E p := by
  rw [spent_col]
  exact mul_le_mul_of_nonneg_right (act_upper hl B p h) (jump_nn _ _ _)

variable [MeasurableSpace X]

theorem bit_meas (he : MeasurableSet E) : Measurable (bit E) :=
  measurable_const.indicator he

omit [MeasurableSpace X] in
theorem pay_nn (B : Set X) (L : ℝ) (C : Set (X × ℝ)) (p : X × X) (h t : ℝ) :
    0 ≤ pay B L C p h t :=
  indicator_nonneg (fun _ _ => le_max_right _ _) _

omit [MeasurableSpace X] in
theorem spent_nn (B : Set X) (L : ℝ) (C : Set (X × ℝ)) (p : X × X) (h : ℝ) :
    0 ≤ spent B L C p h := integral_nonneg (pay_nn _ _ _ _ _)

theorem pay_int (hc : MeasurableSet C) (B : Set X) (L : ℝ) (p : X × X) (h : ℝ) :
    Integrable (pay B L C p h) := by
  have hm : Measurable (fun t => max (bit C (p.1,t) - bit C (p.2,t+h)) 0) :=
    (((bit_meas hc).comp (measurable_const.prodMk measurable_id)).sub
      ((bit_meas hc).comp (measurable_const.prodMk (measurable_id.add_const h)))).max measurable_const
  refine (act_int B L p h).mono' (hm.indicator (active_meas B L p h)).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (pay_nn _ _ _ _ _ _),pay,bit]
  by_cases ht : t ∈ active B L p h
  · rw [indicator_of_mem ht,indicator_of_mem ht]
    exact max_le ((sub_le_self _ (bit_nn _ _)).trans (bit_le _ _)) zero_le_one
  simp [ht]

theorem sec_int (hc : MeasurableSet C) (L : ℝ) (x : X) :
    Integrable (fun t => (span L).indicator (fun t => bit C (x,t)) t) := by
  have hm : Measurable (fun t => bit C (x,t)) :=
    (bit_meas hc).comp (measurable_const.prodMk measurable_id)
  refine (bit_int L).mono' (hm.indicator measurableSet_Ioc).aestronglyMeasurable ?_
  filter_upwards with t
  by_cases ht : t ∈ span L
  · rw [indicator_of_mem ht,Real.norm_of_nonneg (bit_nn _ _),bit_eq _ t,ite_eq_left ht]
    exact bit_le _ _
  rw [indicator_of_notMem ht,norm_zero]
  exact bit_nn _ _

theorem profile_meas (L : ℝ) (he : MeasurableSet E) (hc : MeasurableSet C) :
    Measurable (profile L E C) := by
  have h : Measurable (fun p : X × ℝ => bit C (p.1,p.2)) := bit_meas hc
  exact (measurable_const.mul (bit_meas he)).add
    (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (span L))).measurable

omit [MeasurableSpace X] in
theorem profile_nn (hl : 0 < L) (E : Set X) (C : Set (X × ℝ)) (x : X) :
    0 ≤ profile L E C x := add_nonneg (mul_nonneg hl.le (bit_nn _ _))
      (integral_nonneg fun _ => bit_nn _ _)

theorem profile_le (hl : 0 < L) (hc : MeasurableSet C) (E : Set X) (x : X) :
    profile L E C x ≤ 2*L := by
  have h : sectionMass L C x ≤ L := by
    rw [sectionMass,← integral_indicator (show MeasurableSet (span L) from measurableSet_Ioc)]
    refine (integral_mono (sec_int hc L x) (bit_int L) ?_).trans_eq (bit_sum hl)
    intro t
    dsimp only
    by_cases ht : t ∈ span L
    · rw [indicator_of_mem ht,bit_eq _ t,ite_eq_left ht]
      exact bit_le _ _
    rw [indicator_of_notMem ht]
    exact bit_nn _ _
  unfold profile
  nlinarith [bit_le E x]

omit [MeasurableSpace X] in
theorem profile_out (hl : 0 < L) (ext : ∀ p ∉ box B L, p ∈ C ↔ p.1 ∈ E)
    {x : X} (hx : x ∉ B) : profile L E C x = 2 * L * bit E x := by
  have he (t : ℝ) : bit C (x,t) = bit E x := by
    rw [bit_eq,bit_eq]
    exact if_congr (ext (x,t) (fun h => hx h.1)) rfl rfl
  unfold profile sectionMass
  simp_rw [he]
  rw [setIntegral_const,smul_eq_mul,span_mass hl]
  ring

def deviation (L : ℝ) (E : Set X) (C : Set (X × ℝ)) (x : X) (t : ℝ) :=
  (span L).indicator (fun τ => bit C (x,τ)) t - bit (span L) t * bit E x

theorem dev_int (hc : MeasurableSet C) (L : ℝ) (E : Set X) (x : X) :
    Integrable (deviation L E C x) :=
  (sec_int hc L x).sub ((bit_int L).mul_const _)

theorem dev_val (hl : 0 < L) (hc : MeasurableSet C) (E : Set X) (x : X) :
    (∫ t, deviation L E C x t) = profile L E C x - 2*L*bit E x := by
  unfold deviation profile sectionMass
  rw [integral_sub (sec_int hc L x) ((bit_int L).mul_const _),
    integral_indicator (show MeasurableSet (span L) from measurableSet_Ioc),
    integral_mul_const,bit_sum hl]
  ring

omit [MeasurableSpace X] in
theorem dev_out (ext : ∀ p ∉ box B L, p ∈ C ↔ p.1 ∈ E)
    (x : X) (t : ℝ) : deviation L E C x t = bit C (x,t) - bit E x := by
  by_cases ht : t ∈ span L
  · rw [deviation,indicator_of_mem ht,bit_eq _ t,ite_eq_left ht,one_mul]
  have eq : bit C (x,t) = bit E x := if_congr
    (ext (x,t) (fun h => ht h.2)) rfl rfl
  rw [deviation,indicator_of_notMem ht,bit_eq _ t,ite_eq_right ht,zero_mul,eq,sub_self,sub_self]

omit [MeasurableSpace X] in
theorem dev_direction (ext : ∀ p ∉ box B L, p ∈ C ↔ p.1 ∈ E)
    (p : X × X) (h t : ℝ) :
    deviation L E C p.1 t - deviation L E C p.2 (t+h) +
        bit (active B L p h) t * (bit E p.1 - bit E p.2) ≤ pay B L C p h t := by
  rw [dev_out ext,dev_out ext]
  by_cases ht : t ∈ active B L p h
  · rw [bit_eq _ t,ite_eq_left ht,one_mul,pay,indicator_of_mem ht]
    linarith only [le_max_left (bit C (p.1,t) - bit C (p.2,t+h)) 0]
  have he (q : X × ℝ) (hq : q ∉ box B L) : bit C q = bit E q.1 :=
    if_congr (ext q hq) rfl rfl
  rw [he (p.1,t) (fun h => ht (.inl h)),he (p.2,t+h) (fun h => ht (.inr h)),
    bit_eq _ t,ite_eq_right ht,zero_mul,pay,indicator_of_notMem ht]
  simp

theorem comparison (hl : 0 < L) (hc : MeasurableSet C)
    (ext : ∀ p ∉ box B L, p ∈ C ↔ p.1 ∈ E) (p : X × X) (h : ℝ) :
    spent B L (column E) p h + rise B (profile L E C) p ≤
      spent B L C p h + 2*L*jump B E p := by
  have hb := base_upper hl B E p h
  have hn := spent_nn B L C p h
  unfold rise
  split
  next ht =>
    have h₁ := dev_int hc L E p.1
    have h₂ : Integrable (fun t => deviation L E C p.2 (t+h)) :=
      ((measurePreserving_add_right volume h).integrable_comp
        (dev_int hc L E p.2).aestronglyMeasurable).mpr (dev_int hc L E p.2)
    have h₃ := (act_int B L p h).mul_const (bit E p.1 - bit E p.2)
    have hd : Integrable (fun t => deviation L E C p.1 t - deviation L E C p.2 (t+h)) :=
      h₁.sub h₂
    have H := integral_mono (show Integrable (fun t =>
        deviation L E C p.1 t - deviation L E C p.2 (t+h) +
        bit (active B L p h) t * (bit E p.1 - bit E p.2)) from hd.add h₃)
        (pay_int hc _ _ _ _) (dev_direction ext p h)
    rw [integral_add hd h₃,integral_sub h₁ h₂,integral_add_right_eq_self,
      dev_val hl hc,dev_val hl hc,integral_mul_const] at H
    rw [add_max, max_le_iff]
    refine ⟨?_,by linarith⟩
    have hk := mul_nonneg (sub_nonneg.mpr (act_upper hl B p h))
      (sub_nonneg.mpr (show bit E p.1 - bit E p.2 ≤ jump B E p by
        rw [jump,ite_eq_left ht]; exact le_max_left _ _))
    rw [spent_col]
    unfold spent
    linarith only [H,hk]
  linarith

theorem trial_meas (L : ℝ) (he : MeasurableSet E) (hf : MeasurableSet F) :
    MeasurableSet (trial L E F) :=
  (hf.prod measurableSet_Ioc).union (he.prod measurableSet_Ioc.compl)

omit [MeasurableSpace X] in
theorem trial_out (L : ℝ) (ext : ∀ x ∉ B, x ∈ F ↔ x ∈ E)
    (p : X × ℝ) (hp : p ∉ box B L) : p ∈ trial L E F ↔ p.1 ∈ E := by
  by_cases ht : p.2 ∈ span L
  · simp [trial,ht,ext _ (fun h => hp ⟨h,ht⟩)]
  simp [trial,ht]

omit [MeasurableSpace X] in
theorem trial_pay (B E F : Set X) (L : ℝ) (p : X × X) (h t : ℝ) :
    pay B L (trial L E F) p h t ≤
      bit (span L) t * jump B F p +
        |bit (span L) t - bit (span L) (t+h)| * bit {q | touches B q} p := by
  have hn : 0 ≤ bit (span L) t * jump B F p + |bit (span L) t - bit (span L) (t+h)| *
      bit {q | touches B q} p := add_nonneg (mul_nonneg (bit_nn _ _) (jump_nn _ _ _))
        (mul_nonneg (abs_nonneg _) (bit_nn _ _))
  rw [pay]
  by_cases ht : t ∈ active B L p h
  · have hp : touches B p := ht.imp (fun h => h.1) (fun h => h.1)
    rw [indicator_of_mem ht,bit_eq {q | touches B q},ite_eq_left (show p ∈ {q | touches B q} from hp),mul_one]
    by_cases h₁ : t ∈ span L
    · by_cases h₂ : t+h ∈ span L
      · simp [bit_eq,trial,h₁,h₂,jump,hp]
      rw [bit_eq _ t,ite_eq_left h₁,bit_eq _ (t+h),ite_eq_right h₂,sub_zero,abs_one]
      exact (max_le ((sub_le_self _ (bit_nn _ _)).trans (bit_le _ _)) zero_le_one).trans
        (le_add_of_nonneg_left (mul_nonneg zero_le_one (jump_nn _ _ _)))
    have h₂ : t+h ∈ span L := (Or.resolve_left ht (fun h => h₁ h.2)).2
    rw [bit_eq _ t,ite_eq_right h₁,bit_eq _ (t+h),ite_eq_left h₂,zero_mul,zero_add,
      zero_sub,abs_neg,abs_one]
    exact max_le ((sub_le_self _ (bit_nn _ _)).trans (bit_le _ _)) zero_le_one
  rw [indicator_of_notMem ht]
  exact hn

def overlap (L h : ℝ) := Ioc (max (-L/2) (-L/2-h)) (min (L/2) (L/2-h))

theorem overlap_mass (hl : 0 < L) (h : ℝ) :
    (∫ t, |bit (span L) t - bit (span L) (t+h)|) ≤ 2 * min L |h| := by
  have eq (t : ℝ) : |bit (span L) t - bit (span L) (t+h)| =
      bit (span L) t + bit (span L) (t+h) - 2*bit (overlap L h) t := by
    have hx : t ∈ overlap L h ↔ t ∈ span L ∧ t+h ∈ span L := by
      simp only [overlap,span,mem_Ioc,max_lt_iff,le_min_iff,sub_lt_iff_lt_add,le_sub_iff_add_le]
      tauto
    by_cases ht : t ∈ span L <;> by_cases ht' : t+h ∈ span L <;>
      norm_num [bit_eq,ht,ht',hx]
  have hi : Integrable (fun t => bit (span L) t + bit (span L) (t+h)) :=
    (bit_int L).add (move_int L h)
  have ho : Integrable (bit (overlap L h)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (measure_Ioc_lt_top.ne))
  simp_rw [eq]
  rw [integral_sub hi (ho.const_mul 2),integral_add (bit_int L) (move_int L h),
    bit_sum hl,bit_move hl,integral_const_mul]
  have he : (∫ t, bit (overlap L h) t) = volume.real (overlap L h) := by
    unfold bit
    rw [integral_indicator (show MeasurableSet (overlap L h) from measurableSet_Ioc),
      setIntegral_const,smul_eq_mul,mul_one]
  rw [he,overlap,Real.volume_real_Ioc]
  rcases le_total h 0 with hh|hh
  · rw [abs_of_nonpos hh,max_eq_right (by linarith : -L/2 ≤ -L/2-h),
      min_eq_left (by linarith : L/2 ≤ L/2-h)]
    rcases le_total L (-h) with h'|h'
    · rw [min_eq_left h']; linarith [le_max_right (L/2-(-L/2-h)) (0:ℝ)]
    rw [min_eq_right h']; linarith [le_max_left (L/2-(-L/2-h)) (0:ℝ)]
  rw [abs_of_nonneg hh,max_eq_left (by linarith : -L/2-h ≤ -L/2),
    min_eq_right (by linarith : L/2-h ≤ L/2)]
  rcases le_total L h with h'|h'
  · rw [min_eq_left h']; linarith [le_max_right (L/2-h-(-L/2)) (0:ℝ)]
  rw [min_eq_right h']; linarith [le_max_left (L/2-h-(-L/2)) (0:ℝ)]

theorem reverse_cost (hl : 0 < L) (B : Set X) (he : MeasurableSet E) (hf : MeasurableSet F)
    (p : X × X) (h : ℝ) :
    spent B L (trial L E F) p h ≤
      L * jump B F p + 2 * min L |h| * bit {q | touches B q} p := by
  have h₁ := (bit_int L).mul_const (jump B F p)
  have hi : Integrable (fun t => |bit (span L) t - bit (span L) (t+h)|) :=
    ((bit_int L).sub (move_int L h)).abs
  have h₂ := hi.mul_const (bit {q | touches B q} p)
  have hj : Integrable (fun t => bit (span L) t * jump B F p +
      |bit (span L) t - bit (span L) (t+h)| * bit {q | touches B q} p) := h₁.add h₂
  refine (integral_mono (pay_int (trial_meas L he hf) B L p h) hj (trial_pay B E F L p h)).trans ?_
  rw [integral_add h₁ h₂,integral_mul_const,integral_mul_const,bit_sum hl]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (overlap_mass hl h) (bit_nn _ _))

end NonLocalLib.Application.F5Vertical
