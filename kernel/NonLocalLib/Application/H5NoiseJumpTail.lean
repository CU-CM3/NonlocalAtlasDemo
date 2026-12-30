module

public import NonLocalLib.Application.H5NoiseSmoothCore
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5, smooth truncation and finite-rate crossing estimates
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
variable {m₁ m₂ : Measure (X × ℝ)} [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂]
    {u : X × ℝ → ℝ} {φ ψ : Phase X}
open Metric

open scoped ContDiff

def SmoothTest (φ : Phase X) := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem SmoothTest.twice (h : SmoothTest φ) : Test2 φ :=
  ⟨h.1.of_le (by norm_num),h.2⟩

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem SmoothTest.move (h : SmoothTest φ) (c : ℝ) : SmoothTest (translate c φ) := by
  refine ⟨h.1.comp (f:=H5Path.move c)
    (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)),?_⟩
  exact h.2.comp_homeomorph
    ((Homeomorph.refl X).prodCongr (Homeomorph.addRight c))

theorem smooth_dense (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [ProperSpace X] :
    Dense {g : Phase X | SmoothTest g} := by
  let : FiniteDimensional ℝ X := FiniteDimensional.of_locallyCompactSpace ℝ
  apply Metric.dense_iff.mpr
  intro f ε hε
  let d := ε/3
  have hd : 0 < d := by unfold d; positivity
  have hzero : Tendsto (⇑f) (cocompact (X × ℝ)) (𝓝 0) := zero_at_infty f
  obtain ⟨K,hK,hout⟩ := mem_cocompact.mp (hzero.eventually (Metric.ball_mem_nhds _ hd))
  let u := fun z => f z - min (max (f z) (-d)) d
  have hu : Continuous u := by unfold u; fun_prop
  have hsmall (z) : dist (u z) (f z) ≤ d := by
    rw [Real.dist_eq,show u z-f z = -min (max (f z) (-d)) d by unfold u; ring,abs_neg,abs_le]
    exact ⟨le_min (le_max_right _ _) (by linarith),min_le_right ..⟩
  obtain ⟨g,hg,hnear,hs⟩ := hu.exists_contDiff_approx ⊤ (ε:=fun _ => d)
    continuous_const (fun _ => hd)
  have hout' : ∀ z ∉ K, g z = 0 := by
    intro z hz
    by_contra hn
    apply hs hn
    have h : f z ∈ Metric.ball (0:ℝ) d := hout hz
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt] at h
    exact sub_eq_zero.mpr (by rw [max_eq_left h.1.le,min_eq_left h.2.le])
  have hlim : Tendsto g (cocompact _) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [hK.compl_mem_cocompact] with z hz
      exact (hout' z hz).symm)
  let v : Phase X := ⟨⟨g,hg.continuous⟩,hlim⟩
  refine ⟨v,?_,hg,HasCompactSupport.intro hK hout'⟩
  rw [Metric.mem_ball,dist_eq_norm]
  apply lt_of_le_of_lt _ (show 2*d < ε by unfold d; linarith)
  apply phase_size _ (by positivity)
  intro z
  change |g z-f z| ≤ _
  rw [← Real.dist_eq]
  exact (dist_triangle _ (u z) _).trans ((add_le_add (hnear z).le (hsmall z)).trans_eq
    (two_mul d).symm)

#print axioms SmoothTest.twice
#print axioms SmoothTest.move
#print axioms smooth_dense

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ} {B : ℝ}

theorem cap_integrable {f : Ω → ℝ} (hf : Integrable f μ) (R : ℝ) :
    Integrable (fun x => min (f x) R) μ :=
  hf.inf (integrable_const R)

theorem cut_error (hy : ∀ n, Integrable (Y n) μ)
    (hi : ∀ n, Integrable (fun ω => (Y n ω)^2) μ)
    (hb : ∀ n, (∫ ω, (Y n ω)^2 ∂μ) ≤ B) (n : ℕ) {K : ℝ} (hK : 0 < K) :
    |(∫ ω, Y n ω ∂μ) - ∫ ω, min (Y n ω) K ∂μ| ≤ B/K := by
  rw [← integral_sub (hy n) (cap_integrable (hy n) K),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hi n).div_const K)
    (Eventually.of_forall fun ω => ?_)).trans ?_
  · rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _)),le_div_iff₀ hK]
    rcases le_total (Y n ω) K with h|h
    · rw [min_eq_left h,sub_self,zero_mul]; exact sq_nonneg _
    rw [min_eq_right h]
    nlinarith only [sq_nonneg (Y n ω-K),sq_nonneg (Y n ω)]
  · rw [integral_div]
    exact div_le_div_of_nonneg_right (hb n) hK.le

theorem passage_of_squares (hy : ∀ n, Integrable (Y n) μ)
    (hp : ∀ n ω, 0 ≤ Y n ω) (hi : ∀ n, Integrable (fun ω => (Y n ω)^2) μ)
    (hb : ∀ n, (∫ ω, (Y n ω)^2 ∂μ) ≤ B)
    (hz : Integrable Z μ) (he : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω))) :
    Tendsto (fun n => ∫ ω, Y n ω ∂μ) atTop (𝓝 (∫ ω, Z ω ∂μ)) := by
  have ht : Tendsto (fun R : ℝ => ∫ ω, min (Z ω) R ∂μ) atTop (𝓝 (∫ ω, Z ω ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun ω => ‖Z ω‖)
    · exact Eventually.of_forall fun R => (cap_integrable hz R).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
      refine Eventually.of_forall fun ω => ?_
      simp only [Real.norm_eq_abs]
      exact abs_le.mpr ⟨le_min (neg_abs_le _) (le_trans (neg_nonpos.mpr (abs_nonneg _)) hR),
        (min_le_left _ _).trans (le_abs_self _)⟩
    · exact hz.norm
    · exact Eventually.of_forall fun ω => tendsto_const_nhds.congr'
        ((eventually_ge_atTop (Z ω)).mono fun R hR => (min_eq_left hR).symm)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK,hbK,ha⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (((tendsto_const_nhds.div_atTop (a:=B) tendsto_id).eventually
      (gt_mem_nhds (by positivity : ε/3 > 0))).and
    (Metric.tendsto_nhds.mp ht (ε/3) (by positivity)))).exists
  have hu : Tendsto (fun n => ∫ ω, min (Y n ω) K ∂μ) atTop
      (𝓝 (∫ ω, min (Z ω) K ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => K)
      (fun n => (cap_integrable (hy n) K).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun ω => ?_) ?_
    · rw [Real.norm_of_nonneg (le_min (hp n ω) hK.le)]
      exact min_le_right _ _
    · filter_upwards [he] with ω hω
      exact hω.min tendsto_const_nhds
  filter_upwards [Metric.tendsto_nhds.mp hu (ε/3) (by positivity)] with n hn
  have h := (cut_error hy hi hb n hK).trans_lt hbK
  rw [← Real.dist_eq] at h
  refine (dist_triangle _ (∫ ω, min (Y n ω) K ∂μ) _).trans_lt ?_
  exact (add_lt_add h ((dist_triangle _ (∫ ω, min (Z ω) K ∂μ) _).trans_lt (add_lt_add hn ha))).trans_eq (by ring)

#print axioms cap_integrable
#print axioms cut_error
#print axioms passage_of_squares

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

variable {p : Path X} {S : Finset ℝ≥0}
open Metric

def meshWidth (r : ℝ≥0) (n : ℕ) := r / (n+1:ℕ)
def timeCell (r : ℝ≥0) (n i : ℕ) :=
  Ioc (tick (meshWidth r n) i) (tick (meshWidth r n) (i+1))

theorem meshWidth_tendsto (r : ℝ≥0) :
    Tendsto (fun n => (meshWidth r n:ℝ)) atTop (𝓝 0) := by
  simpa only [meshWidth,NNReal.coe_div,NNReal.coe_natCast,Function.comp_def] using
    (tendsto_const_div_atTop_nhds_zero_nat (r:ℝ)).comp (tendsto_add_atTop_nat 1)

theorem tick_end (r : ℝ≥0) (n : ℕ) : tick (meshWidth r n) (n+1) = r := by
  unfold tick meshWidth
  rw [mul_div_cancel₀ _ (by positivity)]

theorem timeCell_inside (hi : i ∈ Finset.range (n+1)) :
    timeCell r n i ⊆ Ioc 0 r := by
  intro u hu
  exact ⟨lt_of_le_of_lt zero_le hu.1,hu.2.trans ((tick_monotone _
    (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).trans_eq (tick_end r n))⟩

theorem timeCell_exists (hu : u ∈ Ioc 0 r) (n : ℕ) :
    ∃ i ∈ Finset.range (n+1), u ∈ timeCell r n i := by
  have he : ∃ i, u ≤ tick (meshWidth r n) (i+1) := ⟨n,by rw [tick_end]; exact hu.2⟩
  have hn : Nat.find he ≤ n := Nat.find_min' he (by rw [tick_end]; exact hu.2)
  refine ⟨Nat.find he,Finset.mem_range.mpr (Nat.lt_succ_of_le hn),?_,Nat.find_spec he⟩
  cases h : Nat.find he with
  | zero => simpa [tick] using hu.1
  | succ i => exact lt_of_not_ge (Nat.find_min he (by omega : i < Nat.find he))

theorem timeCell_unique {j : ℕ} (hi : u ∈ timeCell r n i) (hj : u ∈ timeCell r n j) :
    i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (not_lt_of_ge (hi.2.trans (tick_monotone _ (Nat.succ_le_of_lt h))) hj.1).elim
  · exact h
  exact (not_lt_of_ge (hj.2.trans (tick_monotone _ (Nat.succ_le_of_lt h))) hi.1).elim

theorem tick_dist {a b : ℝ≥0} (ha : a ∈ Icc (tick h i) (tick h (i+1)))
    (hb : b ∈ Icc (tick h i) (tick h (i+1))) : dist a b ≤ (h:ℝ) := by
  rw [NNReal.dist_eq,abs_le]
  have ha₀ := NNReal.coe_le_coe.mpr ha.1
  have hb₀ := NNReal.coe_le_coe.mpr hb.1
  have ha₁ := NNReal.coe_le_coe.mpr ha.2
  have hb₁ := NNReal.coe_le_coe.mpr hb.2
  rw [tick_succ,NNReal.coe_add] at ha₁ hb₁
  constructor <;> linarith

theorem cell_separates (r : ℝ≥0) (S : Finset ℝ≥0) :
    ∀ᶠ n in atTop, ∀ a ∈ S, ∀ b ∈ S, ∀ i, a ∈ timeCell r n i → b ∈ timeCell r n i → a=b := by
  refine (S.eventually_all).mpr fun a _ => (S.eventually_all).mpr fun b _ => ?_
  by_cases he : a = b
  · exact Eventually.of_forall fun _ _ _ _ => he
  filter_upwards [(meshWidth_tendsto r).eventually (gt_mem_nhds (dist_pos.mpr he))] with n hn
  intro i ha hb
  exact (not_lt_of_ge (tick_dist (Ioc_subset_Icc_self ha) (Ioc_subset_Icc_self hb)) hn).elim

#print axioms meshWidth_tendsto
#print axioms tick_end
#print axioms timeCell_inside
#print axioms timeCell_exists
#print axioms timeCell_unique
#print axioms tick_dist
#print axioms cell_separates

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

variable {p : Path X} {S : Finset ℝ≥0}
open Metric

def slab (X : Type*) [TopologicalSpace X] (r : ℝ≥0) : Indicator X :=
  univ ×ˢ Ioc 0 r

def jumpExcess (g : Phase X) (δ : ℝ) : Probe X := fun z => excess g δ z.1 (z.1+z.2)

def cellExcess (p : Path X) (g : Phase X) (δ : ℝ) (r : ℝ≥0) (n i : ℕ) :=
  excess g δ (p (tick (meshWidth r n) i)) (p (tick (meshWidth r n) (i+1)))

open scoped Classical in
def picked (p : Path X) (g : Phase X) (δ : ℝ) (r : ℝ≥0) (u : ℝ≥0) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), if u ∈ timeCell r n i then cellExcess p g δ r n i else 0

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem jump_charge (hd : 0 ≤ δ) (p : Path X) (g : Phase X) (r u : ℝ≥0) :
    charge (slab X r) (jumpExcess g δ) p u =
      if u ∈ Ioc 0 r then excess g δ (sample true u p) (p u) else 0 := by
  classical
  by_cases hu : u ∈ Ioc 0 r
  · rw [ite_eq_left hu]
    by_cases he : increment u p = 0
    · have ht := sub_eq_zero.mp he
      rw [charge,ite_eq_right (by simp [he]),ht,excess,sub_self,zero_sub,
        max_eq_right (neg_nonpos.mpr hd)]
    rw [charge,ite_eq_left ⟨hu.1,⟨mem_univ _,hu⟩,he⟩]
    simp [jumpExcess,increment]
  rw [ite_eq_right hu,charge,ite_eq_right]
  exact fun h => hu h.2.1.2

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem picked_at (hi : i ∈ Finset.range (n+1)) (hu : u ∈ timeCell r n i) :
    picked p g δ r u n = cellExcess p g δ r n i := by
  classical
  unfold picked
  rw [Finset.sum_eq_single_of_mem i hi,ite_eq_left hu]
  exact fun j _ hj => ite_eq_right (fun h => hj (timeCell_unique h hu))

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem picked_limit (hd : 0 < δ) (p : Path X) (g : Phase X) (r u : ℝ≥0) :
    Tendsto (picked p g δ r u) atTop (𝓝 (charge (slab X r) (jumpExcess g δ) p u)) := by
  classical
  rw [jump_charge hd.le]
  by_cases hu : u ∈ Ioc 0 r
  · rw [ite_eq_left hu]
    choose i hi hU using timeCell_exists hu
    let l := fun n => tick (meshWidth r n) (i n)
    let b := fun n => tick (meshWidth r n) (i n+1)
    have hl : Tendsto l atTop (𝓝[<] u) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr fun ε he => ?_,
        Eventually.of_forall fun n => (hU n).1⟩
      filter_upwards [(meshWidth_tendsto r).eventually (gt_mem_nhds he)] with n hn
      exact (tick_dist (left_mem_Icc.mpr (tick_monotone _ (Nat.le_succ _)))
        (Ioc_subset_Icc_self (hU n))).trans_lt hn
    have hb : Tendsto b atTop (𝓝[≥] u) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr fun ε he => ?_,
        Eventually.of_forall fun n => (hU n).2⟩
      filter_upwards [(meshWidth_tendsto r).eventually (gt_mem_nhds he)] with n hn
      exact (tick_dist (right_mem_Icc.mpr (tick_monotone _ (Nat.le_succ _)))
        (Ioc_subset_Icc_self (hU n))).trans_lt hn
    have h₁ := ((map_continuous g).tendsto _).comp ((path_right p u).comp hb)
    have h₂ := ((map_continuous g).tendsto _).comp ((path_left p u).comp hl)
    exact (((h₁.sub h₂).sub_const δ).max tendsto_const_nhds).congr'
      (Eventually.of_forall fun n => (picked_at (p:=p) (g:=g) (δ:=δ) (hi n) (hU n)).symm)
  rw [ite_eq_right hu]
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  exact (Finset.sum_eq_zero fun i hi => ite_eq_right
    (fun h => hu (timeCell_inside hi h))).symm

#print axioms jump_charge
#print axioms picked_at
#print axioms picked_limit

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

variable {p : Path X} {S : Finset ℝ≥0}
open Metric

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem Captures.locate (hs : Captures p g δ r S) :
    ∀ᶠ n in atTop, ∀ i ∈ Finset.range (n+1), cellExcess p g δ r n i ≠ 0 →
      ∃ u ∈ S, u ∈ timeCell r n i := by
  obtain ⟨ε,hε,he⟩ := hs
  filter_upwards [(meshWidth_tendsto r).eventually (gt_mem_nhds hε)] with n hn
  intro i hi h
  have hm := tick_monotone (meshWidth r n) (Nat.le_succ i)
  exact he _ _ hm ((tick_monotone _ (Nat.succ_le_of_lt
    (Finset.mem_range.mp hi))).trans_eq (tick_end r n))
    ((tick_dist (left_mem_Icc.mpr hm) (right_mem_Icc.mpr hm)).trans_lt hn) h

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem Captures.support (hs : Captures p g δ r S) (hd : 0 < δ)
    {u : ℝ≥0} (hu : u ∉ S) : charge (slab X r) (jumpExcess g δ) p u = 0 := by
  classical
  refine tendsto_nhds_unique (picked_limit hd p g r u) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hs.locate,cell_separates r (insert u S)] with n hi he
  symm
  unfold picked
  apply Finset.sum_eq_zero
  intro i hm
  split
  · rename_i ha
    by_contra hb
    obtain ⟨v,hv,hv'⟩ := hi i hm hb
    exact hu ((he u (Finset.mem_insert_self u S) v (Finset.mem_insert_of_mem hv) i ha hv').symm ▸ hv)
  · rfl

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem Captures.collect (hs : Captures p g δ r S) :
    ∀ᶠ n in atTop, ∑ u ∈ S, picked p g δ r u n =
      crossings g δ (meshWidth r n) (n+1) p := by
  classical
  filter_upwards [hs.locate,cell_separates r S] with n hi he
  unfold picked
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hm => ?_
  change _ = cellExcess p g δ r n i
  by_cases h : cellExcess p g δ r n i = 0
  · simp [h]
  obtain ⟨u,hu,ht⟩ := hi i hm h
  rw [Finset.sum_eq_single_of_mem u hu,ite_eq_left ht]
  exact fun w hw hn => ite_eq_right fun hh => hn (he _ hw _ hu i hh ht)

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem grid_to_jumps (hd : 0 < δ) (p : Path X) (g : Phase X) (r : ℝ≥0) :
    Tendsto (fun n => crossings g δ (meshWidth r n) (n+1) p) atTop
      (𝓝 (total (slab X r) (jumpExcess g δ) p)) := by
  obtain ⟨S,hs⟩ := enough_anchors p g hd r
  unfold total
  rw [tsum_eq_sum (s:=S) (fun _ hu => hs.support hd hu)]
  exact (tendsto_finsetSum S (fun u _ => picked_limit hd p g r u)).congr' hs.collect

#print axioms Captures.locate
#print axioms Captures.support
#print axioms Captures.collect
#print axioms grid_to_jumps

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

variable {p : Path X} {S : Finset ℝ≥0}
open Metric

omit [NormedSpace ℝ X] in
theorem jumpExcess_meas (g : Phase X) (δ : ℝ) :
    Measurable (jumpExcess g δ) := by
  have hm := (map_continuous g).measurable
  exact (((hm.comp (measurable_fst.add measurable_snd)).sub
    (hm.comp measurable_fst)).sub_const δ).max measurable_const

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem excess_support (g : Phase X) (hd : 0 < δ) :
    ∃ R ≥ (0:ℝ), ∀ x, R < ‖x‖ → |g x| < δ/2 := by
  have h : ∀ᶠ x in cocompact (X × ℝ), |g x| < δ/2 := by
    simpa only [Real.dist_eq,sub_zero] using
      (Metric.tendsto_nhds.mp (zero_at_infty g) _ (half_pos hd))
  obtain ⟨s,hs,ht⟩ := mem_cocompact.mp h
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hs.isBounded
  refine ⟨max R 0, le_max_right _ _,fun x hx => ht ?_⟩
  intro he
  have hb := mem_closedBall.mp (hR he)
  rw [dist_zero_right] at hb
  exact not_lt_of_ge (hb.trans (le_max_left _ _)) hx

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem excess_decay (g : Phase X) (hd : 0 < δ) :
    ∃ B ≥ (0:ℝ), ∀ x w, (1+‖x‖^2)*|jumpExcess g δ (x,w)| ≤ B*‖w‖^2 := by
  obtain ⟨R,hR,hs⟩ := excess_support g hd
  obtain ⟨η,hη,hu⟩ := Metric.uniformContinuous_iff.mp
    (ZeroAtInftyContinuousMap.uniformContinuous g) _ hd
  let B := (1+2*R^2)/η^2+2
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B*(2*‖g‖),by positivity,fun x w => ?_⟩
  by_cases h : jumpExcess g δ (x,w) = 0
  · rw [h,abs_zero,mul_zero]; positivity
  have he : δ < g (x+w) - g x :=
    lt_of_not_ge fun he => h (max_eq_right (sub_nonpos.mpr he))
  have hw : η ≤ ‖w‖ := by
    by_contra! hn
    have hh := hu (a:=x+w) (b:=x) (by simpa [dist_eq_norm] using hn)
    rw [Real.dist_eq] at hh
    exact (not_lt_of_ge (he.le.trans (le_abs_self _))) hh
  have hx : ‖x‖ ≤ R+‖w‖ := by
    by_cases h' : R < ‖x‖
    · have ht : ‖x+w‖ ≤ R := by
        by_contra! hh
        linarith [(abs_lt.mp (hs _ hh)).2,(abs_lt.mp (hs _ h')).1]
      have ht' : ‖x‖ ≤ ‖x+w‖+‖w‖ := by simpa using norm_sub_le (x+w) w
      linarith
    exact le_trans (le_of_not_gt h') (le_add_of_nonneg_right (norm_nonneg _))
  have hb : 1+‖x‖^2 ≤ B*‖w‖^2 := by
    have hj := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le hw 2)
      (show 0 ≤ (1+2*R^2)/η^2 by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at hj
    unfold B
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hx 2,sq_nonneg (R-‖w‖)]
  exact (mul_le_mul hb (excess_bound hd.le g x (x+w)) (abs_nonneg _) (by positivity)).trans_eq
    (by ring)

#print axioms jumpExcess_meas
#print axioms excess_support
#print axioms excess_decay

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

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {π : (X × ℝ) →L[ℝ] H} {a : ℝ≥0}
    {V : Type*} [MeasurableSpace V] {ν : Measure V} {p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ} {J : X × ℝ → Measure (X × ℝ)}

def changeRate (K : X → Measure (X × ℝ)) (g : Phase X) (δ : ℝ) (x : X × ℝ) :=
  ∫ w, jumpExcess g δ (x,w) ∂K x.1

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

variable {p : Path X} {S : Finset ℝ≥0}
open Metric

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem slab_predictable (F : Flow X) (r : ℝ≥0) :
    MeasurableSet[predictable F] (slab X r) := by
  have h (u : ℝ≥0) : MeasurableSet[predictable F] (univ ×ˢ Ioi u) :=
    MeasurableSpace.GenerateMeasurable.basic _ (Or.inr ⟨u,univ,MeasurableSet.univ,rfl⟩)
  have he : slab X r = (univ ×ˢ Ioi (0:ℝ≥0)) \ (univ ×ˢ Ioi r) := by
    ext z
    simp [slab]
  rw [he]
  exact (h 0).diff (h r)

theorem slab_meas (X : Type*) [NormedAddCommGroup X] [MeasurableSpace X] (r : ℝ≥0) :
    MeasurableSet (slab X r) := MeasurableSet.univ.prod measurableSet_Ioc

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem jumps_real (hd : 0 < δ) (p : Path X) (g : Phase X) (r : ℝ≥0) :
    positiveJumps (slab X r) (jumpExcess g δ) p =
      ENNReal.ofReal (total (slab X r) (jumpExcess g δ) p) := by
  obtain ⟨S,hs⟩ := enough_anchors p g hd r
  unfold positiveJumps total
  rw [tsum_eq_sum (s:=S) (fun _ h => by rw [hs.support hd h, ENNReal.ofReal_zero]),
    tsum_eq_sum (s:=S) (fun _ h => hs.support hd h), ENNReal.ofReal_sum_of_nonneg]
  intro u _
  rw [jump_charge hd.le]
  split
  · exact le_max_right _ _
  · exact le_rfl

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem total_nonnegative (g : Phase X) (hd : 0 < δ) (p : Path X) (r : ℝ≥0) :
    0 ≤ total (slab X r) (jumpExcess g δ) p :=
  ge_of_tendsto' (grid_to_jumps hd p g r) (fun _ => crossings_nonneg _ _ _ _ _)

#print axioms slab_predictable
#print axioms slab_meas
#print axioms jumps_real
#print axioms total_nonnegative

end NonLocalLib.Application.H5Path
