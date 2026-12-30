module

public import NonLocalLib.Application.H5NoiseShortLaws
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5, from a transition discrepancy bound to an exact shift identity
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ} {B : ℝ}

theorem integrable_reward (hy : ∀ n, Measurable (Y n))
    (hi : ∀ n, Integrable (Y n) μ) (hp : ∀ n ω, 0 ≤ Y n ω)
    (hb : ∀ n, (∫ ω, Y n ω ∂μ) ≤ B)
    (ht : ∀ ω, Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω))) :
    Integrable Z μ := by
  have hz : Measurable Z := measurable_of_tendsto_metrizable' atTop hy (tendsto_pi_nhds.mpr ht)
  have he (ω) : liminf (fun n => ENNReal.ofReal (Y n ω)) atTop = ‖Z ω‖ₑ := by
    rw [(ENNReal.tendsto_ofReal (ht ω)).liminf_eq,Real.eNorm_eq_ofReal (ge_of_tendsto' (ht ω) (fun n => hp n _))]
  refine ⟨hz.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp_rw [← he]
  refine (lintegral_liminf_le (f:=fun i ω => ENNReal.ofReal (Y i ω)) (u:=atTop) (μ:=μ) (fun i => (hy i).ennreal_ofReal)).trans_lt ?_
  refine lt_of_le_of_lt (liminf_le_of_le (by isBoundedDefault) ?_) (ENNReal.ofReal_lt_top (r:=B))
  intro b h
  obtain ⟨i,hi'⟩ := h.exists
  apply hi'.trans
  rw [← ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (hp i))]
  exact ENNReal.ofReal_le_ofReal (hb i)

#print axioms integrable_reward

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

def jumpBill (L : Family X) (g : Phase X) (δ : ℝ) (r : ℝ≥0) : X × ℝ → ℝ :=
  meshAvg L (total (slab X r) (jumpExcess g δ))

omit [NormedSpace ℝ X] in
theorem Canonical.bill_int (hc : Canonical A L) (hl : Measurable L) (z : X × ℝ)
    (hd : 0 < δ) (hw : ShortWindow A g δ r) :
    Integrable (total (slab X r) (jumpExcess g δ)) (L z) := by
  have := (hc.laws z).prob
  apply integrable_reward (B:=δ) _ _ _ _ (fun p => grid_to_jumps hd p g r)
  · exact fun n => crossings_meas _ _ _ _
  · exact fun n => int_bounded (crossings_meas _ _ _ _) (crossings_bound g hd.le _ _)
  · exact fun _ => crossings_nonneg _ _ _ _
  exact fun n => le_of_abs_le (hc.crossing_cap hl hd hw (tick_end r n).le z)

omit [NormedSpace ℝ X] in
theorem Canonical.bill_limit (hc : Canonical A L) (hl : Measurable L) (z : X × ℝ)
    (hd : 0 < δ) (hw : ShortWindow A g δ r) :
    Tendsto (fun n => crossingMean L g δ (meshWidth r n) (n+1) z) atTop
      (𝓝 (jumpBill L g δ r z)) := by
  have := (hc.laws z).prob
  have hi := hc.bill_int hl z hd hw
  refine passage_of_squares (Y:=fun n => crossings g δ (meshWidth r n) (n+1))
    (fun n => int_bounded (crossings_meas _ _ _ _) (crossings_bound g hd.le _ _))
    (fun _ => crossings_nonneg _ _ _ _) (fun _ => crossings_int g hd.le _ _ _)
    (B:=(2*‖g‖+2*δ)*δ) (fun n => ?_) hi
    (Eventually.of_forall fun p => grid_to_jumps hd p g r)
  exact (hc.crossing_second hl hd hw _ _ (tick_end r n).le z).trans
    (mul_le_mul_of_nonneg_left (le_of_abs_le (hc.crossing_cap hl hd hw (tick_end r n).le z))
      (by positivity))

omit [NormedSpace ℝ X] in
theorem Canonical.bill_cap (hc : Canonical A L) (hl : Measurable L) (z : X × ℝ)
    (hd : 0 < δ) (hw : ShortWindow A g δ r) : jumpBill L g δ r z ≤ δ :=
  le_of_tendsto' (hc.bill_limit hl z hd hw)
    fun n => le_of_abs_le (hc.crossing_cap hl hd hw (tick_end r n).le z)

#print axioms Canonical.bill_int
#print axioms Canonical.bill_limit
#print axioms Canonical.bill_cap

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

def MomentAt (K : X → Measure (X × ℝ)) : Prop :=
  ∀ x, Integrable (fun w => min 1 (‖w.1‖^2 + |w.2|)) (K x)

omit [NormedSpace ℝ X] [MeasurableSpace X] [ProperSpace X] [BorelSpace X] in
theorem jump_small_size (w : X × ℝ) (h : ‖w.1‖^2 + |w.2| ≤ 1) :
    ‖w‖^2 ≤ ‖w.1‖^2 + |w.2| := by
  rw [Prod.norm_def,Real.norm_eq_abs]
  rcases le_total ‖w.1‖ |w.2| with he|he
  · rw [max_eq_right he]
    have hs : |w.2| ≤ 1 := by linarith [sq_nonneg ‖w.1‖]
    nlinarith only [sq_nonneg ‖w.1‖, mul_nonneg (abs_nonneg w.2) (sub_nonneg.mpr hs)]
  rw [max_eq_left he]
  exact le_add_of_nonneg_right (abs_nonneg _)

omit [NormedSpace ℝ X] in
theorem MomentAt.integrable (hi : MomentAt K) (g : Phase X) (hd : 0 < δ) (x : X × ℝ) :
    Integrable (fun w => jumpExcess g δ (x,w)) (K x.1) := by
  obtain ⟨B,hB,hb⟩ := excess_decay g hd
  have hm : Measurable (fun w => jumpExcess g δ (x,w)) :=
    (jumpExcess_meas g δ).comp (measurable_const.prodMk measurable_id)
  refine ((hi x.1).const_mul (B+2*‖g‖)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_eq_abs]
  rcases le_total 1 (‖w.1‖^2+|w.2|) with hw|hw
  · rw [min_eq_left hw,mul_one]
    exact (excess_bound hd.le g x (x+w)).trans (le_add_of_nonneg_left hB)
  rw [min_eq_right hw]
  refine le_trans (le_mul_of_one_le_left (abs_nonneg _)
    (le_add_of_nonneg_right (sq_nonneg ‖x‖))) ?_
  exact (hb x w).trans (mul_le_mul (le_add_of_nonneg_right (by positivity))
    (jump_small_size w hw) (sq_nonneg _) (by positivity))

omit [BorelSpace X] [NormedSpace ℝ X] [ProperSpace X] in
theorem rate_nonnegative (K : X → Measure (X × ℝ)) (g : Phase X) (δ : ℝ) (z : X × ℝ) :
    0 ≤ changeRate K g δ z := integral_nonneg fun _ => le_max_right _ _

#print axioms jump_small_size
#print axioms MomentAt.integrable
#print axioms rate_nonnegative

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

def onPath (φ : X × ℝ → ℝ) (w : Path X × ℝ≥0) : ℝ :=
  φ (sample true w.2 w.1)

omit [NormedSpace ℝ X] in
theorem MomentAt.mass (hi : MomentAt K) (hd : 0 < δ)
    (hc : Canonical A L) (hl : Measurable L) (hw : ShortWindow A g δ r)
    (hj : LevySystem (L z) du (clockK K) (slab X r)) :
    (∫⁻ w, ENNReal.ofReal (onPath (changeRate K g δ) w)
      ∂(L z).prod (du.restrict (Ioc 0 r))) = ENNReal.ofReal (jumpBill L g δ r z) := by
  have := (hc.laws z).prob
  have hg := jumpExcess_meas g δ
  have hn : ∀ y, 0 ≤ jumpExcess g δ y := fun _ => le_max_right _ _
  obtain ⟨_,_,he⟩ := hj _ hg hn ⟨_,fun y => excess_bound hd.le g y.1 (y.1+y.2)⟩
  have hv : positiveIntensity (slab X r) (clockK K) (jumpExcess g δ) =
      (slab X r).indicator (fun w => ENNReal.ofReal (onPath (changeRate K g δ) w)) := by
    funext w
    unfold positiveIntensity
    rw [indicator]
    split
    · exact (ofReal_integral_eq_lintegral_ofReal (hi.integrable g hd (sample true w.2 w.1))
        (Eventually.of_forall fun _ => le_max_right _ _)).symm
    · rfl
  rw [hv,lintegral_indicator (slab_meas _ _),slab,← Measure.prod_restrict,
    Measure.restrict_univ] at he
  rw [← he,jumpBill,meshAvg,ofReal_integral_eq_lintegral_ofReal
    (hc.bill_int hl z hd hw) (Eventually.of_forall fun p => total_nonnegative g hd p r)]
  exact lintegral_congr (fun p => jumps_real hd p _ _)

omit [NormedSpace ℝ X] in
theorem MomentAt.budget (hi : MomentAt K) (hd : 0 < δ) (hm : Marks (clockK K))
    (hc : Canonical A L) (hl : Measurable L) (hw : ShortWindow A g δ r)
    (hj : LevySystem (L z) du (clockK K) (slab X r)) :
    Integrable (onPath (changeRate K g δ)) ((L z).prod (du.restrict (Ioc 0 r))) ∧
    (∫ w, onPath (changeRate K g δ) w ∂(L z).prod (du.restrict (Ioc 0 r))) =
      jumpBill L g δ r z := by
  have he := hi.mass hd hc hl hw hj
  have hv : Measurable (onPath (changeRate K g δ)) :=
    (hm.borel _ (jumpExcess_meas g δ)).comp pre_meas
  have hp (w) : 0 ≤ onPath (changeRate K g δ) w := rate_nonnegative _ _ _ _
  have hn : 0 ≤ jumpBill L g δ r z := integral_nonneg fun p => total_nonnegative g hd p r
  refine ⟨?_,?_⟩
  · have hf := integrable_toReal_of_lintegral_ne_top hv.ennreal_ofReal.aemeasurable
      (he.trans_ne ENNReal.ofReal_ne_top)
    exact hf.congr (Eventually.of_forall fun w => ENNReal.toReal_ofReal (hp w))
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hp)
    hv.aestronglyMeasurable,he,ENNReal.toReal_ofReal hn]

#print axioms MomentAt.mass
#print axioms MomentAt.budget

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

def clipped (K : X → Measure (X × ℝ)) (g : Phase X) (δ : ℝ) (n : ℕ) (x : X × ℝ) :=
  min (changeRate K g δ x) (n:ℝ)

omit [NormedSpace ℝ X] in
theorem clipped_bounded (hm : Marks (clockK K)) (g : Phase X) (δ : ℝ) (n : ℕ) :
    CappedPayoff (clipped K g δ n) n := by
  have hv : Measurable (changeRate K g δ) := hm.borel _ (jumpExcess_meas _ _)
  refine ⟨hv.min measurable_const,fun x => ?_⟩
  rw [clipped,abs_of_nonneg (le_min (rate_nonnegative _ _ _ _) (by positivity))]
  exact min_le_right _ _

omit [NormedSpace ℝ X] [BorelSpace X] [ProperSpace X] in
theorem clipped_shift (K : X → Measure (X × ℝ)) (g : Phase X) (δ c : ℝ) (n : ℕ) :
    clipped K (translate c g) δ n = clipped K g δ n ∘ move c := by
  funext z
  rw [clipped,rate_shift]
  rfl

omit [NormedSpace ℝ X] in
theorem account_prod (hm : Marks (clockK K)) (ht : Elapsed du)
    [IsProbabilityMeasure (L z)] (g : Phase X) (δ : ℝ) (n : ℕ) (r : ℝ≥0) :
    account L du (clipped K g δ n) r z =
      ∫ w, onPath (clipped K g δ n) w ∂(L z).prod (du.restrict (Ioc 0 r)) := by
  exact (integral_prod _ ((clipped_bounded hm g δ n).path_int (P:=L z) ht r)).symm

omit [NormedSpace ℝ X] in
theorem MomentAt.cap_limit (hi : MomentAt K) (hd : 0 < δ) (hm : Marks (clockK K))
    (hc : Canonical A L) (hl : Measurable L) (hw : ShortWindow A g δ r)
    (ht : Elapsed du) (hj : LevySystem (L z) du (clockK K) (slab X r)) :
    Tendsto (fun n => account L du (clipped K g δ n) r z) atTop
      (𝓝 (jumpBill L g δ r z)) := by
  have := (hc.laws z).prob
  obtain ⟨hf,he⟩ := hi.budget hd hm hc hl hw hj
  simp_rw [account_prod hm ht]
  rw [← he]
  refine tendsto_integral_of_dominated_convergence (onPath (changeRate K g δ))
    (fun n => ((clipped_bounded hm g δ n).path_int (P:=L z) ht r).aestronglyMeasurable)
    hf (fun n => Eventually.of_forall fun w => ?_) (Eventually.of_forall fun w => ?_)
  · rw [onPath,clipped,Real.norm_of_nonneg
      (le_min (rate_nonnegative _ _ _ _) (by positivity))]
    exact min_le_left _ _
  apply tendsto_const_nhds.congr'
  refine (tendsto_natCast_atTop_atTop (R:=ℝ) |>.eventually
    (eventually_ge_atTop (onPath (changeRate K g δ) w))).mono ?_
  exact fun _ hv => (min_eq_left hv).symm

omit [NormedSpace ℝ X] in
theorem MomentAt.cap_le (hi : MomentAt K) (hd : 0 < δ) (hm : Marks (clockK K))
    (hc : Canonical A L) (hl : Measurable L) (hw : ShortWindow A g δ r)
    (ht : Elapsed du) (hj : LevySystem (L z) du (clockK K) (slab X r)) (n : ℕ) :
    |account L du (clipped K g δ n) r z| ≤ δ := by
  have := (hc.laws z).prob
  obtain ⟨hf,he⟩ := hi.budget hd hm hc hl hw hj
  rw [account_prod hm ht,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hf (Eventually.of_forall fun w => ?_)).trans
    (he.trans_le (hc.bill_cap hl z hd hw))
  rw [onPath,clipped,Real.norm_of_nonneg (le_min (rate_nonnegative _ _ _ _) (by positivity))]
  exact min_le_left _ _

#print axioms clipped_bounded
#print axioms clipped_shift
#print axioms account_prod
#print axioms MomentAt.cap_limit
#print axioms MomentAt.cap_le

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

variable [SFinite du] (hc : Canonical A L) (hl : Measurable L)
    (hi : MomentAt K) (hm : Marks (clockK K)) (ht : Elapsed du)
    (hj : ∀ z r, LevySystem (L z) du (clockK K) (slab X r))

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem ShortWindow.less (hw : ShortWindow A g δ r) (hu : u ≤ r) :
    ShortWindow A g δ u :=
  ⟨fun _ hv => hw.close _ (hv.trans hu),fun _ hv => hw.price _ (hv.trans hu)⟩

include hc hl hi hm ht hj

omit [NormedSpace ℝ X] in
theorem bill_shift (ha : LinearCost A c C) (hC : 0 ≤ C)
    (hd : 0 < δ) (hw : ShortWindow A g δ r) (hw' : ShortWindow A (translate c g) δ r)
    (hr : 0 < r) (z : X × ℝ) :
    |jumpBill L (translate c g) δ r z - jumpBill L g δ r (move c z)| ≤ C*r*δ := by
  apply le_of_tendsto' (((hi.cap_limit hd hm hc hl hw' ht (hj z r)).sub
    (hi.cap_limit hd hm hc hl hw ht (hj (move c z) r))).abs)
  intro n
  simp only [clipped_shift]
  exact ha.account_shift hC hc hl (clipped_bounded hm g δ n) ht hd.le
    (fun u hu w => hi.cap_le hd hm hc hl (hw.less hu) ht (hj w u) n) hr z

omit [NormedSpace ℝ X] in
theorem distribution_shift (ha : LinearCost A c C) (hC : 0 ≤ C)
    (hd : 0 < δ) (hw : ShortWindow A g δ r) (hn : ShortWindow A (-g) δ r)
    (hw' : ShortWindow A (translate c g) δ r) (hn' : ShortWindow A (-(translate c g)) δ r)
    (hr : 0 < r) :
    ‖A.T r (translate c g) - translate c (A.T r g)‖ ≤ C*r*(6*δ) := by
  apply phase_size _ (by positivity)
  intro z
  have he := (hc.bill_limit hl z hd hw').sub (hc.bill_limit hl (move c z) hd hw)
  have hf := (hc.bill_limit hl z hd hn').sub (hc.bill_limit hl (move c z) hd hn)
  let d := A.T r (translate c g) z - A.T r g (move c z)
  have hu := (((he.const_sub d).add hf).abs)
  have hb := bill_shift hc hl hi hm ht hj ha hC hd hw hw' hr z
  have hb' := bill_shift hc hl hi hm ht hj ha hC hd hn (by rw [map_neg]; exact hn') hr z
  rw [map_neg] at hb'
  change |d| ≤ _
  have hs : |d - (jumpBill L (translate c g) δ r z - jumpBill L g δ r (move c z)) +
      (jumpBill L (-(translate c g)) δ r z - jumpBill L (-g) δ r (move c z))| ≤
      C*r*(4*δ) := by
    apply le_of_tendsto' hu
    intro n
    have hh : 0 < meshWidth r n := by unfold meshWidth; positivity
    have hv := ha.mesh_shift hC hc hl hd hw hn hw' hn' hh _ (tick_end r n).le z
    simp only [meshRemainder,tick_end] at hv
    dsimp only [d]
    convert hv using 2
    ring
  rw [abs_le] at hb hb' hs ⊢
  constructor <;> linarith only [hs,hb,hb']

#print axioms ShortWindow.less
#print axioms bill_shift
#print axioms distribution_shift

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

variable [SFinite du] (hc : Canonical A L) (hl : Measurable L)
    (hi : MomentAt K) (hm : Marks (clockK K)) (ht : Elapsed du)
    (hj : ∀ z r, LevySystem (L z) du (clockK K) (slab X r))
include hc hl hi hm ht hj

omit [NormedSpace ℝ X] in
theorem small_shift (ha : LinearCost A c C) (hC : 0 ≤ C) (g : Phase X) :
    Tendsto (A.deviation (translate c) g) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let δ := ε/(8*(C+1))
  have hd : 0 < δ := by unfold δ; positivity
  have heq : δ*(8*(C+1)) = ε := div_mul_cancel₀ _ (by positivity)
  have hh : C*(6*δ) < ε := by linarith [mul_nonneg hC hd.le]
  have hu : Tendsto Real.toNNReal (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (continuous_real_toNNReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  filter_upwards [hu.eventually (short_windows A g hd),
    hu.eventually (short_windows A (-g) hd),
    hu.eventually (short_windows A (translate c g) hd),
    hu.eventually (short_windows A (-(translate c g)) hd),
    self_mem_nhdsWithin] with t hw hn hw' hn' ht'
  have hp : 0 < t := ht'
  have h := distribution_shift hc hl hi hm ht hj ha hC hd hw hn hw' hn'
    (Real.toNNReal_pos.mpr hp)
  rw [Real.coe_toNNReal _ hp.le] at h
  rw [dist_zero_right,Action.deviation,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_lt_iff₀ hp]
  apply h.trans_lt
  convert (mul_lt_mul_of_pos_left hh hp) using 1
  ring

omit [NormedSpace ℝ X] in
theorem linear_intertwines (ha : LinearCost A c C) (hC : 0 ≤ C) :
    A.Intertwines (translate c) := by
  intro x y hxy
  have h := (small_shift hc hl hi hm ht hj ha hC x).add
    (((translate c).continuous.tendsto y).comp hxy)
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  simp only [Action.deviation,Function.comp_apply,map_smul,map_sub,smul_sub]
  abel

omit [NormedSpace ℝ X] in
theorem additive_of_law (ha : ∀ c, ∃ C ≥ 0, LinearCost A c C) : Additive A := by
  intro c
  obtain ⟨C,hC,h⟩ := ha c
  exact linear_intertwines hc hl hi hm ht hj h hC

#print axioms small_shift
#print axioms linear_intertwines
#print axioms additive_of_law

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

omit [NormedSpace ℝ X] in
theorem shift_criterion [SFinite du]
    (hc : Canonical A L) (hl : Measurable L)
    (hm : ∀ s, MeasurableSet s → Measurable fun y => K y s)
    (hi : MomentAt K) (ht : Elapsed du)
    (hj : ∀ z r, LevySystem (L z) du (clockK K) (slab X r)) :
    Additive A ↔ ∀ c, ∃ C ≥ 0, LinearCost A c C := by
  refine ⟨fun ha c => ⟨0,by norm_num,?_⟩,
    additive_of_law hc hl hi (clock_marks hm hi) ht hj⟩
  intro t hp g
  rw [A.commute (ha c) hp.le,sub_self,norm_zero,zero_mul,zero_mul]

omit [NormedSpace ℝ X] in
/-- A distributional sufficient condition under (2.6) and (2.11).
The linear-in-time comparison is on the two laws in sup-norm duality.
Its constant may depend on the shift. Neither a bound on the spatial
drift correction nor a condition on smooth test functions is used. -/
theorem predictions_of_law [SFinite du]
    (hc : Canonical A L) (hl : Measurable L)
    (ha : ∀ c, ∃ C ≥ 0, LinearCost A c C)
    (hm : ∀ s, MeasurableSet s → Measurable fun y => K y s)
    (hi : MomentAt K) (ht : Elapsed du)
    (hj : ∀ z Z, MeasurableSet[predictable (filtration L z)] Z →
      LevySystem (L z) du (clockK K) Z) : Predictions L K :=
  predictions_of_additive hc
    ((shift_criterion hc hl hm hi ht (fun z r => hj z _ (slab_predictable _ r))).mpr ha)
    (clock_jumps hc hl hm hi hj)

#print axioms shift_criterion
#print axioms predictions_of_law

end NonLocalLib.Application.H5Path
