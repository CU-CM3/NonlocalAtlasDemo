module

public import NonLocalLib.Application.H5NoiseJumpTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5, time shifts, accrued errors and convolution
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {L : Family X} {P : Measure (Path X)}
    {C B R δ ε c t s : ℝ} {g f : Phase X}
    {r u h : ℝ≥0} {m n i : ℕ} {z x : X × ℝ}
    {K : X → Measure (X × ℝ)} {du : Measure ℝ≥0}

def leftSlot (u : ℝ≥0) (p : Path X) := sample true u p

omit [NormedSpace ℝ X] in
theorem prior_meas (u : ℝ≥0) : Measurable (leftSlot (X:=X) u) :=
  (sample_meas true).comp (measurable_const.prodMk measurable_id)

omit [NormedSpace ℝ X] in
theorem Canonical.prior_law (hc : Canonical A L) (hu : 0 < u) (z : X × ℝ) :
    (L z).map (leftSlot u) = (L z).map (obs u) := by
  have := (hc.laws z).prob
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let g : Phase X := ZeroAtInftyContinuousMap.ofClass f
  change (∫ x, g x ∂(L z).map (leftSlot u)) = ∫ x, g x ∂(L z).map (obs u)
  rw [integral_map (prior_meas _).aemeasurable (map_continuous g).measurable.aestronglyMeasurable,
    integral_map (obs_meas _).aemeasurable (map_continuous g).measurable.aestronglyMeasurable]
  let τ := fun n => timeAt true n u
  have h₁ : Tendsto (fun n => ∫ p, g (p (τ n)) ∂L z) atTop
      (𝓝 (∫ p, g (leftSlot u p) ∂L z)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
      (fun n => (phase_slot (P:=L z) g (τ n)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun p => ?_) ?_
    · exact (Real.norm_eq_abs _).trans_le (phase_le g _)
    · exact Eventually.of_forall fun p =>
        ((map_continuous g).tendsto _).comp ((path_left p _).comp (from_left hu))
  have ht : Tendsto (fun n => (τ n:ℝ)) atTop (𝓝[Ici 0] (u:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (τ n).coe_nonneg⟩
    exact NNReal.tendsto_coe.mpr (tendsto_nhdsWithin_iff.mp (from_left hu)).1
  change _ = ∫ p, g (p u) ∂L z
  rw [hc.at_time]
  simp_rw [hc.at_time] at h₁
  exact tendsto_nhds_unique h₁ ((eval_cont z).tendsto _ |>.comp
    (((A.cont g) u u.coe_nonneg).tendsto.comp ht))

omit [NormedSpace ℝ X] in
theorem Canonical.prior_mean (hc : Canonical A L) (hu : 0 < u) (z : X × ℝ)
    {f : X × ℝ → ℝ} (hf : Measurable f) :
    (∫ p, f (sample true u p) ∂L z) = expect (L z) f u := by
  change (∫ p, f (leftSlot u p) ∂L z) = ∫ p, f (p (u:ℝ).toNNReal) ∂L z
  rw [← integral_map (prior_meas _).aemeasurable hf.aestronglyMeasurable,
    hc.prior_law hu,integral_map (obs_meas _).aemeasurable hf.aestronglyMeasurable,
    Real.toNNReal_coe]
  rfl

#print axioms prior_meas
#print axioms Canonical.prior_law
#print axioms Canonical.prior_mean

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {L : Family X} {P : Measure (Path X)}
    {C B R δ ε c t s : ℝ} {g f : Phase X}
    {r u h : ℝ≥0} {m n i : ℕ} {z x : X × ℝ}
    {K : X → Measure (X × ℝ)} {du : Measure ℝ≥0}

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem move_displacement (x w : X × ℝ) (c : ℝ) : move c (x+w) = move c x+w := by
  ext <;> simp [move,add_right_comm]

omit [NormedSpace ℝ X] [BorelSpace X] [ProperSpace X] in
theorem rate_shift (K : X → Measure (X × ℝ)) (g : Phase X) (δ c : ℝ) :
    changeRate K (translate c g) δ = changeRate K g δ ∘ move c := by
  funext z
  simp only [changeRate,Function.comp_apply,jumpExcess,excess,translate_eval,move_displacement]
  rfl

#print axioms move_displacement
#print axioms rate_shift

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {L : Family X} {P : Measure (Path X)}
    {C B R δ ε c t s : ℝ} {g f : Phase X}
    {r u h : ℝ≥0} {m n i : ℕ} {z x : X × ℝ}
    {K : X → Measure (X × ℝ)} {du : Measure ℝ≥0}

/-- Subtract the signed excess of the observed changes. This retains at
most δ from the current step, irrespective of the full jump size. -/
def meshRemainder (A : Action (Phase X)) (L : Family X) (g : Phase X)
    (δ : ℝ) (h : ℝ≥0) (m : ℕ) (z : X × ℝ) :=
  A.T (tick h m) g z - crossingMean L g δ h m z + crossingMean L (-g) δ h m z

def oneReward (A : Action (Phase X)) (L : Family X) (g : Phase X)
    (δ : ℝ) (h : ℝ≥0) (m : ℕ) (x y : X × ℝ) :=
  meshRemainder A L g δ h m y - g x - excess g δ x y + excess (-g) δ x y

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem increment_clamped (g : Phase X) (hd : 0 < δ) (x y : X × ℝ) :
    |g y-g x - excess g δ x y + excess (-g) δ x y| ≤ δ := by
  have hn (z : X × ℝ) : (-g) z = -(g z) := rfl
  rw [excess,excess,hn,hn,abs_le]
  rcases le_total (g y-g x) δ with h|h
  · rw [max_eq_right (by linarith : g y-g x-δ ≤ 0)]
    rcases le_total (-g y - -g x-δ) 0 with h'|h'
    · rw [max_eq_right h']
      constructor <;> linarith
    rw [max_eq_left h']
    constructor <;> linarith
  rw [max_eq_left (by linarith : 0 ≤ g y-g x-δ),max_eq_right (by linarith : -g y - -g x-δ ≤ 0)]
  constructor <;> linarith

omit [NormedSpace ℝ X] in
theorem Canonical.reward_cap (hc : Canonical A L) (hl : Measurable L)
    (hd : 0 < δ) (hw : ShortWindow A g δ r) (hn : ShortWindow A (-g) δ r)
    (ht : tick h m ≤ r) (x y : X × ℝ) :
    |oneReward A L g δ h m x y| ≤ 4*δ := by
  have h₀ := hw.close _ ht y
  have h₁ := hc.crossing_cap hl hd hw ht y
  have h₂ := hc.crossing_cap hl hd hn ht y
  have h₃ := increment_clamped g hd x y
  unfold oneReward meshRemainder
  rw [abs_le] at h₀ h₁ h₂ h₃ ⊢
  constructor <;> linarith

omit [NormedSpace ℝ X] [ProperSpace X] in
theorem Canonical.reward_meas (hc : Canonical A L) (hl : Measurable L)
    (g : Phase X) (δ : ℝ) (h : ℝ≥0) (m : ℕ) (z : X × ℝ) :
    Measurable (oneReward A L g δ h m z) := by
  have he (f : Phase X) : Measurable (excess f δ z) :=
    (((map_continuous f).measurable.sub_const _).sub_const _).max measurable_const
  have hm (f : Phase X) : Measurable (crossingMean L f δ h m) :=
    hc.avg_meas hl (crossings_meas _ _ _ _)
  have hu : Measurable (meshRemainder A L g δ h m) :=
    (((map_continuous _).measurable.sub (hm g)).add (hm (-g)))
  exact ((hu.sub_const _).sub (he _)).add (he _)

omit [NormedSpace ℝ X] in
theorem Canonical.reward_step (hc : Canonical A L) (hl : Measurable L)
    (g : Phase X) (hd : 0 < δ) (h : ℝ≥0) (m : ℕ) (z : X × ℝ) :
    meshRemainder A L g δ h (m+1) z - g z =
      ∫ p, oneReward A L g δ h m z (p h) ∂L z := by
  have := (hc.laws z).prob
  have hi (f : Phase X) : Integrable (fun p => excess f δ z (p h) +
      crossingMean L f δ h m (p h)) (L z) :=
    (first_excess_int f hd.le z h).add (hc.mean_int hl f hd.le h m)
  have hj := phase_slot (P:=L z) (A.T (tick h m) g) h
  rw [meshRemainder, hc.crossing_mean hl g hd.le,hc.crossing_mean hl (-g) hd.le,
    tick_succ,← hc.phase_next,← integral_sub hj (hi g)]
  have hk : Integrable (fun p => A.T (tick h m) g (p h) -
      (excess g δ z (p h) + crossingMean L g δ h m (p h))) (L z) := hj.sub (hi g)
  rw [← integral_add hk (hi (-g))]
  have hq := integral_sub (hk.add (hi (-g))) (integrable_const (g z))
  rw [integral_const,probReal_univ,one_smul] at hq
  refine hq.symm.trans (integral_congr_ae (Eventually.of_forall fun p => ?_))
  simp only [Pi.add_apply,oneReward,meshRemainder]
  ring

#print axioms increment_clamped
#print axioms Canonical.reward_cap
#print axioms Canonical.reward_meas
#print axioms Canonical.reward_step

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {L : Family X} {P : Measure (Path X)}
    {C B R δ ε c t s : ℝ} {g f : Phase X}
    {r u h : ℝ≥0} {m n i : ℕ} {z x : X × ℝ}
    {K : X → Measure (X × ℝ)} {du : Measure ℝ≥0}

omit [NormedSpace ℝ X] [BorelSpace X] [ProperSpace X] in
theorem reward_cancel (A : Action (Phase X)) (L : Family X) (g : Phase X)
    (c δ : ℝ) (h : ℝ≥0) (m : ℕ) (x y : X × ℝ) :
    oneReward A L (translate c g) δ h m x y -
      oneReward A L g δ h m (move c x) (move c y) =
    meshRemainder A L (translate c g) δ h m y -
      meshRemainder A L g δ h m (move c y) := by
  have hn (g : Phase X) (z) : (-g) z = -(g z) := rfl
  simp only [oneReward,excess,hn,translate_eval]
  ring

omit [NormedSpace ℝ X] in
theorem LinearCost.mesh_shift (ha : LinearCost A c C) (hC : 0 ≤ C)
    (hc : Canonical A L) (hl : Measurable L) (hd : 0 < δ)
    (hw : ShortWindow A g δ r) (hn : ShortWindow A (-g) δ r)
    (hw' : ShortWindow A (translate c g) δ r) (hn' : ShortWindow A (-(translate c g)) δ r)
    (hh : 0 < h) (m : ℕ) (ht : tick h m ≤ r) (z : X × ℝ) :
    |meshRemainder A L (translate c g) δ h m z -
      meshRemainder A L g δ h m (move c z)| ≤ C * tick h m * (4*δ) := by
  induction m generalizing z with
  | zero =>
    simp [meshRemainder, crossingMean,meshAvg,crossings,tick,A.unit,translate_eval]
  | succ m ih =>
    have := (hc.laws z).prob
    have hm := (tick_monotone h (Nat.le_succ m)).trans ht
    let f := oneReward A L g δ h m (move c z)
    let u := oneReward A L (translate c g) δ h m z
    have hf : Measurable f := hc.reward_meas hl _ _ _ _ _
    have hu : Measurable u := hc.reward_meas hl _ _ _ _ _
    have hb : ∀ y, |f y| ≤ 4*δ := hc.reward_cap hl hd hw hn hm _
    have he : ∀ y, |u y| ≤ 4*δ := hc.reward_cap hl hd hw' hn' hm _
    have hs := ha.borel hC hc.laws hf (by positivity) hb (NNReal.coe_pos.mpr hh) z
    simp only [expect,pathTest,Function.comp_apply,Real.toNNReal_coe] at hs
    have hdif : |(∫ p, u (p h) ∂L z) - ∫ p, f (move c (p h)) ∂L z| ≤
        C * tick h m * (4*δ) := by
      have hu' : Integrable (fun p => u (p h)) (L z) :=
        int_bounded (hu.comp (slot_meas h)) (fun _ => he _)
      have hf' : Integrable (fun p => f (move c (p h))) (L z) :=
        int_bounded (hf.comp ((move_meas c).comp (slot_meas h))) (fun _ => hb _)
      rw [← integral_sub hu' hf']
      refine int_cap fun p => ?_
      dsimp only [u,f]
      rw [reward_cancel]
      exact ih hm _
    have hstep := hc.reward_step hl (translate c g) hd h m z
    rw [translate_eval] at hstep
    rw [← sub_sub_sub_cancel_right _ _ (g (move c z)),hstep,
      hc.reward_step hl g hd h m (move c z)]
    refine (abs_sub_le _ (∫ p, f (move c (p h)) ∂L z) _).trans
      ((add_le_add hdif hs).trans_eq ?_)
    rw [tick_succ,NNReal.coe_add]
    ring

#print axioms reward_cancel
#print axioms LinearCost.mesh_shift

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {du : Measure ℝ≥0} {a b h r : ℝ≥0}

/-- The time measure is only used on intervals strictly to the right
of their left endpoint. Its value on the singleton {0} is immaterial. -/
def Elapsed (du : Measure ℝ≥0) : Prop :=
  ∀ u, du (Ioc 0 u) = (u:ℝ≥0∞)

theorem Elapsed.finite (ht : Elapsed du) (a b : ℝ≥0) :
    du (Ioc a b) ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [ht b]; simp : du (Ioc 0 b) ≠ ∞)
    (measure_mono (Ioc_subset_Ioc_left (by positivity)))

theorem Elapsed.translate (ht : Elapsed du) (h r : ℝ≥0) :
    (du.restrict (Ioc 0 r)).map (h + ·) = du.restrict (Ioc h (h+r)) := by
  have := isFiniteMeasure_restrict.mpr (ht.finite 0 r)
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage (by fun_prop)),
    Measure.restrict_apply measurableSet_Iic,inter_comm (Iic t),Ioc_inter_Iic]
  rcases le_total h t with hh|hh
  · obtain ⟨s,rfl⟩ := exists_add_of_le hh
    have hv : (h + ·) ⁻¹' Iic (h+s) = Iic s := by
      ext x
      simp
    rw [hv,inter_comm,Ioc_inter_Iic,min_add_add_left]
    have he : du (Ioc 0 (h+(min r s))) =
        du (Ioc 0 h) + du (Ioc h (h+(min r s))) := by
      rw [← measure_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
        Ioc_union_Ioc_eq_Ioc (by positivity) (le_add_of_nonneg_right (by positivity))]
    rw [ht _,ht _,ENNReal.coe_add] at he
    rw [ht _]
    exact (ENNReal.add_right_inj ENNReal.coe_ne_top).mp he
  · have hv : ((h + ·) ⁻¹' Iic t ∩ Ioc 0 r) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro x ⟨hx,hx',_⟩
      exact (not_lt_of_ge (show h+x ≤ t from hx))
        (hh.trans_lt (lt_add_of_pos_right h hx'))
    rw [hv,Ioc_eq_empty_of_le (inf_le_right.trans hh)]

#print axioms Elapsed.finite
#print axioms Elapsed.translate

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {L : Family X} {P : Measure (Path X)}
    {C B R δ ε c t s : ℝ} {g f : Phase X}
    {r u h : ℝ≥0} {m n i : ℕ} {z x : X × ℝ}
    {K : X → Measure (X × ℝ)} {du : Measure ℝ≥0}

variable {φ : X × ℝ → ℝ} {p : Path X} [SFinite du]

structure CappedPayoff (φ : X × ℝ → ℝ) (B : ℝ) : Prop where
  meas : Measurable φ
  bound : ∀ z, |φ z| ≤ B

def accrue (du : Measure ℝ≥0) (φ : X × ℝ → ℝ) (r : ℝ≥0) (p : Path X) : ℝ :=
  ∫ u in Ioc 0 r, φ (sample true u p) ∂du

def account (L : Family X) (du : Measure ℝ≥0) (φ : X × ℝ → ℝ) (r : ℝ≥0) :=
  meshAvg L (accrue du φ r)

omit [NormedSpace ℝ X] [ProperSpace X] [SFinite du] [NormedAddCommGroup X] [BorelSpace X] in
theorem CappedPayoff.move (hb : CappedPayoff φ B) (c : ℝ) :
    CappedPayoff (φ ∘ move c) B :=
  ⟨hb.meas.comp (move_meas _),fun _ => hb.bound _⟩

omit [NormedSpace ℝ X] in
theorem CappedPayoff.accrue_meas (hb : CappedPayoff φ B) (du : Measure ℝ≥0) [SFinite du]
    (r : ℝ≥0) : Measurable (accrue du φ r) := by
  have hm : Measurable (fun z : Path X × ℝ≥0 => φ (sample true z.2 z.1)) :=
    hb.meas.comp ((sample_meas true).comp measurable_swap)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=du.restrict (Ioc 0 r))).measurable

omit [NormedSpace ℝ X] [SFinite du] in
theorem CappedPayoff.interval_int (hb : CappedPayoff φ B) (ht : Elapsed du)
    (a b : ℝ≥0) (p : Path X) :
    IntegrableOn (fun u => φ (sample true u p)) (Ioc a b) du := by
  have := isFiniteMeasure_restrict.mpr (ht.finite a b)
  have hm := (sample_meas (X:=X) true).comp
    (measurable_id.prodMk (measurable_const (a:=p)))
  exact int_bounded (hb.meas.comp hm) (fun _ => hb.bound _)

omit [NormedSpace ℝ X] [SFinite du] [BorelSpace X] [ProperSpace X] in
theorem CappedPayoff.accrue_bound (hb : CappedPayoff φ B) (ht : Elapsed du)
    (r : ℝ≥0) (p : Path X) : |accrue du φ r p| ≤ (r:ℝ)*B := by
  have := isFiniteMeasure_restrict.mpr (ht.finite 0 r)
  rw [accrue,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const B)
    (Eventually.of_forall fun u => (Real.norm_eq_abs _).trans_le (hb.bound _))).trans_eq ?_
  rw [setIntegral_const,measureReal_def,ht _,ENNReal.coe_toReal,smul_eq_mul]

omit [NormedSpace ℝ X] [SFinite du] in
theorem CappedPayoff.time_split (hb : CappedPayoff φ B) (ht : Elapsed du) (hp : Regular p)
    (h r : ℝ≥0) :
    accrue du φ (h+r) p = accrue du φ h p + accrue du φ r (future h p) := by
  rw [accrue,← Ioc_union_Ioc_eq_Ioc (a:=0) (b:=h) (by positivity)
    (le_add_of_nonneg_right (by positivity)),
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hb.interval_int ht _ _ _) (hb.interval_int ht _ _ _),← ht.translate]
  have hm : Measurable (fun u => φ (sample true u p)) :=
    hb.meas.comp ((sample_meas true).comp (measurable_id.prodMk measurable_const))
  rw [integral_map (by fun_prop) hm.aestronglyMeasurable]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  exact fun u hu => congrArg φ (hp.future_before h u hu.1).symm

#print axioms CappedPayoff.move
#print axioms CappedPayoff.accrue_meas
#print axioms CappedPayoff.interval_int
#print axioms CappedPayoff.accrue_bound
#print axioms CappedPayoff.time_split

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {L : Family X} {P : Measure (Path X)}
    {C B R δ ε c t s : ℝ} {g f : Phase X}
    {r u h : ℝ≥0} {m n i : ℕ} {z x : X × ℝ}
    {K : X → Measure (X × ℝ)} {du : Measure ℝ≥0}

variable {φ : X × ℝ → ℝ} {p : Path X} [SFinite du]

omit [NormedSpace ℝ X] in
theorem CappedPayoff.future (hb : CappedPayoff φ B) (ht : Elapsed du)
    (hc : Canonical A L) (hl : Measurable L) (z : X × ℝ) (h r : ℝ≥0) :
    account L du φ (h+r) z = account L du φ h z +
      ∫ p, account L du φ r (p h) ∂L z := by
  have := (hc.laws z).prob
  have hv : Measurable (fun p : Path X => H5Path.future h p) :=
    future_meas.comp (measurable_const.prodMk measurable_id)
  have hg := hb.accrue_meas du r
  have hs := hc.restart hl z h (G:=fun w => accrue du φ r w.2)
    (hg.comp measurable_snd) (fun _ => hb.accrue_bound ht r _)
  unfold account meshAvg
  rw [show (∫ p, ∫ q, accrue du φ r q ∂L (p h) ∂L z) =
    ∫ p, accrue du φ r (H5Path.future h p) ∂L z from hs.symm]
  have hi : Integrable (accrue du φ h) (L z) :=
    int_bounded (hb.accrue_meas _ _) (hb.accrue_bound ht h)
  have hj : Integrable (fun p => accrue du φ r (H5Path.future h p)) (L z) :=
    int_bounded (hg.comp hv) (fun _ => hb.accrue_bound ht r _)
  rw [← integral_add hi hj]
  apply integral_congr_ae
  filter_upwards [hc.regular z] with p hp using hb.time_split ht hp h r

omit [NormedSpace ℝ X] [SFinite du] in
theorem CappedPayoff.path_int (hb : CappedPayoff φ B) (ht : Elapsed du)
    [IsProbabilityMeasure P] (r : ℝ≥0) :
    Integrable (fun z : Path X × ℝ≥0 => φ (sample true z.2 z.1))
      (P.prod (du.restrict (Ioc 0 r))) := by
  have := isFiniteMeasure_restrict.mpr (ht.finite 0 r)
  exact int_bounded (hb.meas.comp ((sample_meas true).comp measurable_swap))
    (fun _ => hb.bound _)

omit [NormedSpace ℝ X] in
theorem CappedPayoff.balance (hb : CappedPayoff φ B) (ht : Elapsed du)
    [IsProbabilityMeasure (L z)] (r : ℝ≥0) :
    account L du φ r z = ∫ u in Ioc 0 r, ∫ p, φ (sample true u p) ∂L z ∂du := by
  exact integral_integral_swap (hb.path_int (P:=L z) ht r)

#print axioms CappedPayoff.future
#print axioms CappedPayoff.path_int
#print axioms CappedPayoff.balance

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {L : Family X} {P : Measure (Path X)}
    {C B R δ ε c t s : ℝ} {g f : Phase X}
    {r u h : ℝ≥0} {m n i : ℕ} {z x : X × ℝ}
    {K : X → Measure (X × ℝ)} {du : Measure ℝ≥0}

variable {φ : X × ℝ → ℝ} {p : Path X} [SFinite du]

omit [NormedSpace ℝ X] [SFinite du] in
theorem CappedPayoff.budget_int (hb : CappedPayoff φ B) (ht : Elapsed du)
    [IsProbabilityMeasure P] (r : ℝ≥0) :
    IntegrableOn (fun u => ∫ p, φ (sample true u p) ∂P) (Ioc 0 r) du := by
  have := isFiniteMeasure_restrict.mpr (ht.finite 0 r)
  have hm := ((hb.meas.comp (sample_meas true)).stronglyMeasurable.integral_prod_right'
    (ν:=P)).measurable
  exact int_bounded (M:=du.restrict (Ioc 0 r)) hm
    (B:=B) (fun u => int_cap (M:=P) fun p => hb.bound _)

omit [NormedSpace ℝ X] in
theorem LinearCost.accrual (h : LinearCost A c C) (hC : 0 ≤ C)
    (hc : Canonical A L) (hb : CappedPayoff φ B)
    (ht : Elapsed du) (r : ℝ≥0) (z : X × ℝ) :
    |account L du (φ ∘ move c) r z - account L du φ r (move c z)| ≤
      C*r*B*r := by
  have := (hc.laws z).prob
  have := (hc.laws (move c z)).prob
  have := isFiniteMeasure_restrict.mpr (ht.finite 0 r)
  have hl := (hb.move c).budget_int (P:=L z) ht r
  have hr := hb.budget_int (P:=L (move c z)) ht r
  have hp := (abs_nonneg _).trans (hb.bound z)
  rw [(hb.move c).balance ht,hb.balance ht,← integral_sub hl hr,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (C*r*B)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (μ:=du) (measurableSet_Ioc (a:=0) (b:=r))] with u hu
    rw [Real.norm_eq_abs,hc.prior_mean hu.1 z (hb.meas.comp (move_meas _)),
      hc.prior_mean hu.1 _ hb.meas]
    exact (h.borel hC hc.laws hb.meas hp hb.bound
      (NNReal.coe_pos.mpr hu.1) z).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hu.2) hC) hp)
  rw [setIntegral_const,measureReal_def,ht _,ENNReal.coe_toReal,smul_eq_mul,mul_comm]

omit [NormedSpace ℝ X] in
theorem CappedPayoff.slot_int (hb : CappedPayoff φ B) (ht : Elapsed du)
    (hc : Canonical A L) (hl : Measurable L) [IsProbabilityMeasure P]
    {u : Path X → X × ℝ} (hu : Measurable u) (r : ℝ≥0) :
    Integrable (fun p => account L du φ r (u p)) P := by
  refine int_bounded ((hc.avg_meas hl (hb.accrue_meas du r)).comp hu) (B:=r*B) ?_
  intro p
  have := (hc.laws (u p)).prob
  exact int_cap (hb.accrue_bound ht r)

#print axioms CappedPayoff.budget_int
#print axioms LinearCost.accrual
#print axioms CappedPayoff.slot_int

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {L : Family X} {P : Measure (Path X)}
    {C B R δ ε c t s : ℝ} {g f : Phase X}
    {r u h : ℝ≥0} {m n i : ℕ} {z x : X × ℝ}
    {K : X → Measure (X × ℝ)} {du : Measure ℝ≥0}

variable {φ : X × ℝ → ℝ} {p : Path X} [SFinite du]

omit [NormedSpace ℝ X] in
theorem LinearCost.account_mesh (ha : LinearCost A c C) (hC : 0 ≤ C)
    (hc : Canonical A L) (hl : Measurable L)
    (hb : CappedPayoff φ B) (ht : Elapsed du) (hd : 0 ≤ δ)
    (hp : ∀ u ≤ r, ∀ z, |account L du φ u z| ≤ δ)
    (hh : 0 < h) (m : ℕ) (hm : tick h m ≤ r) (z : X × ℝ) :
    |account L du (φ ∘ move c) (tick h m) z - account L du φ (tick h m) (move c z)| ≤
      C * tick h m * (B*h+δ) := by
  induction m generalizing z with
  | zero => simp [tick,account,meshAvg,accrue]
  | succ m ih =>
    have hn := (tick_monotone h (Nat.le_succ m)).trans hm
    have := (hc.laws z).prob
    have hf : Measurable (account L du φ (tick h m)) :=
      hc.avg_meas hl (hb.accrue_meas du _)
    have hs := ha.borel hC hc.laws hf hd (hp _ hn) (NNReal.coe_pos.mpr hh) z
    simp only [expect,pathTest,Function.comp_apply,Real.toNNReal_coe] at hs
    have hdif : |(∫ p, account L du (φ ∘ move c) (tick h m) (p h) ∂L z) -
        ∫ p, account L du φ (tick h m) (move c (p h)) ∂L z| ≤
        C * tick h m * (B*h+δ) := by
      have hi := (hb.move c).slot_int (P:=L z) ht hc hl (slot_meas h) (tick h m)
      have hj := hb.slot_int (P:=L z) ht hc hl ((move_meas c).comp (slot_meas h)) (tick h m)
      simp only [Function.comp_apply] at hj
      rw [← integral_sub hi hj]
      exact int_cap fun _ => ih hn _
    rw [tick_succ,(hb.move c).future ht hc hl,hb.future ht hc hl,
      add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add (ha.accrual hC hc hb ht h z)
      ((abs_sub_le _ (∫ p, account L du φ (tick h m) (move c (p h)) ∂L z) _).trans
        (add_le_add hdif hs))).trans_eq ?_)
    rw [NNReal.coe_add]
    ring

omit [NormedSpace ℝ X] in
theorem LinearCost.account_shift (ha : LinearCost A c C) (hC : 0 ≤ C)
    (hc : Canonical A L) (hl : Measurable L)
    (hb : CappedPayoff φ B) (ht : Elapsed du) (hd : 0 ≤ δ)
    (hp : ∀ u ≤ r, ∀ z, |account L du φ u z| ≤ δ)
    (hr : 0 < r) (z : X × ℝ) :
    |account L du (φ ∘ move c) r z - account L du φ r (move c z)| ≤ C*r*δ := by
  have he : Tendsto (fun n => (meshWidth r n:ℝ)) atTop (𝓝 0) := by
    exact meshWidth_tendsto r
  have hlim := ((he.const_mul B).add_const δ).const_mul (C*r)
  rw [mul_zero,zero_add] at hlim
  apply ge_of_tendsto' hlim
  intro n
  have hh : 0 < meshWidth r n := by unfold meshWidth; positivity
  simpa only [tick_end] using ha.account_mesh hC hc hl hb ht hd hp hh _ (tick_end r n).le z

#print axioms LinearCost.account_mesh
#print axioms LinearCost.account_shift

end NonLocalLib.Application.H5Path
