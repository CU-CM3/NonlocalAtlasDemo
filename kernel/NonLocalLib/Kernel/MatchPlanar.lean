module

public import NonLocalLib.Kernel.MatchPerimeter
public import NonLocalLib.Kernel.MatchPyramid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized weights and simultaneous planar charts
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {s g t : Finset Arc} {a b c : Vertex} {u v : ℕ → Vertex} {n m j : ℕ}
variable {S T : Finset Vertex} {e : Arc} {z : Vertex} {d : Fin 4}

def anchor (m : ℕ) (z : Vertex) : Grid 2 :=
  fun i => if i = 0 then z.1/(m:ℝ) else z.2/(m:ℝ)

def square (m : ℕ) (z : Vertex) := block (anchor m z) (1/m)

def locate (m : ℕ) (x : Grid 2) : Vertex := (⌊x 0*m⌋,⌊x 1*m⌋)

theorem in_square (hm : 0 < m) (x : Grid 2) (z : Vertex) :
    x ∈ square m z ↔ z = locate m x := by
  have hp : 0 < (m:ℝ) := by positivity
  have he (x : ℝ) (i : ℤ) :
      (i/(m:ℝ) ≤ x ∧ x < i/(m:ℝ) + 1/m) ↔ i = ⌊x*m⌋ := by
    rw [← add_div,div_le_iff₀ hp,lt_div_iff₀ hp]
    exact (Int.floor_eq_iff).symm.trans eq_comm
  rw [square,mem_block]
  constructor
  · intro h
    refine Prod.ext ((he _ _).mp ?_) ((he _ _).mp ?_)
    · simpa [anchor,locate] using h 0
    · simpa [anchor,locate] using h 1
  rintro rfl i
  fin_cases i
  · simpa [anchor,locate] using (he (x 0) ⌊x 0*m⌋).mpr rfl
  · simpa [anchor,locate] using (he (x 1) ⌊x 1*m⌋).mpr rfl

theorem locate_in (hm : 0 < m) {x : Grid 2} (hx : x ∈ core 2) :
    locate m x ∈ board m := by
  have hp : 0 < (m:ℝ) := by positivity
  have hh (i : Fin 2) : ⌊x i * m⌋ ∈ columns m := Finset.mem_Ico.mpr
    ⟨Int.floor_nonneg.mpr (mul_nonneg (in_core.mp hx i).1.le hp.le),
      Int.floor_lt.mpr (mul_lt_of_lt_one_left hp (in_core.mp hx i).2)⟩
  exact mem_product.mpr ⟨hh 0,hh 1⟩

theorem square_inside (hm : 0 < m) (hz : z ∈ board m) :
    square m z ⊆ block 0 1 := by
  have hp : 0 < (m:ℝ) := by positivity
  have hq (i : ℤ) (hi : i ∈ columns m) :
      0 ≤ i/(m:ℝ) ∧ i/(m:ℝ)+1/m ≤ 1 := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
    rw [← add_div,div_le_one hp]
    exact ⟨div_nonneg (by exact_mod_cast hl) hp.le,by exact_mod_cast hu⟩
  have ha (i : Fin 2) : 0 ≤ anchor m z i ∧ anchor m z i + 1/m ≤ 1 := by
    unfold anchor;split
    · exact hq _ (mem_product.mp hz).1
    exact hq _ (mem_product.mp hz).2
  intro x hx
  refine mem_block.mpr fun i => ?_
  obtain ⟨hl,hu⟩ := mem_block.mp hx i
  exact ⟨(ha i).1.trans hl, by simpa using hu.trans_le (ha i).2⟩

theorem nearby_distance (hm : 0 < m) {x y : Grid 2} (hx : x ∈ square m a)
    (hy : y ∈ square m b) (h : a = b ∨ axial a b) : dist y x ≤ 2/m := by
  have hp : 0 < (m:ℝ) := by positivity
  have hc : close a b 1 := h.elim (fun h => by subst b; simp [close]) axial.near
  rw [dist_pi_le_iff (by positivity)]
  intro i
  have h1 : |anchor m b i - anchor m a i| ≤ 1/m := by
    unfold anchor
    split <;> rw [← sub_div,abs_div,abs_of_pos hp]
    · exact div_le_div_of_nonneg_right hc.1 hp.le
    exact div_le_div_of_nonneg_right hc.2 hp.le
  obtain ⟨hx₁,hx₂⟩ := mem_block.mp hx i
  obtain ⟨hy₁,hy₂⟩ := mem_block.mp hy i
  rw [Real.dist_eq,abs_le]
  rw [show 2/(m:ℝ)=1/m+1/m by ring]
  obtain ⟨hl,hu⟩ := abs_le.mp h1
  constructor <;> linarith

#print axioms in_square
#print axioms locate_in
#print axioms square_inside
#print axioms nearby_distance

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S V : Set E} {m : ℕ} {z : Vertex}
    {e : ι → Grid 2 ≃ₜ E} {U : ι → Set E} {i : ι}
    {a b L K r ε : ℝ} [Fintype ι] [Nonempty ι]

variable {α : Type*} [Fintype α] {Y : α → E} {F : Finset α}
def panel (e : ι → Grid 2 ≃ₜ E) (i : ι) (m : ℕ) (z : Vertex) : E → ℝ :=
  ((e i).symm ⁻¹' square m z).indicator (portion (patch e) i)

omit [Nonempty ι] in
theorem panel_part (e : ι → Grid 2 ≃ₜ E) (i : ι) (m : ℕ) (z : Vertex) :
    Part (panel e i m z) := by
  have h := portion_part (fun j => (patch_open e j).measurableSet) i
  refine ⟨h.measurable.indicator ((e i).symm.measurable (measurable_block _ _)),
    fun x => indicator_nonneg (fun _ _ => h.lower _) x,fun x => ?_⟩
  by_cases hx : x ∈ (e i).symm ⁻¹' square m z
  · simpa only [panel,indicator_of_mem hx] using h.upper x
  · simp only [panel,indicator_of_notMem hx,zero_le_one]

omit [Nonempty ι] in
theorem panel_bound (h : Windows μ D e a b L) (i : ι) (hm : 0 < m) (hz : z ∈ board m) :
    matched μ (panel e i m z) volume (square m z) (e i) ((Fintype.card ι:ℝ)⁻¹*a) b := by
  intro S hs
  have ht : MeasurableSet (square m z) := measurable_block _ _
  have hp := portion_mass (μ:=μ) (fun j => (patch_open e j).measurableSet)
    i (hs.inter ((e i).symm.measurable ht))
  have hv := h.cell_volume i ht (square_inside hm hz) hs
  rw [share,panel,setIntegral_indicator ((e i).symm.measurable ht),mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left hv.1 (by positivity)).trans hp.1,hp.2.trans hv.2⟩

theorem panel_density (h : Windows μ D e a b L) (i : ι) (hm : 0 < m) :
    Density m (fun z => ∫ x, panel e i m z x ∂μ) ((Fintype.card ι:ℝ)⁻¹*a) b := by
  have ha := h.lower
  refine ⟨by positivity,h.upper,fun z hz => ?_⟩
  have hv := panel_bound h i hm hz univ MeasurableSet.univ
  simp only [share,setIntegral_univ,preimage_univ,inter_univ,square,
    volume_block _ (show 0 ≤ 1/(m:ℝ) by positivity)] at hv
  simpa only [div_pow,one_pow,mul_one_div] using hv

omit [Nonempty ι] [MeasurableSpace E] [BorelSpace E] in
theorem panel_sum (e : ι → Grid 2 ≃ₜ E) (i : ι) (hm : 0 < m) (x : E) :
    ∑ z ∈ board m, panel e i m z x = portion (patch e) i x := by
  by_cases hx : x ∈ patch e i
  · let z := locate m ((e i).symm x)
    have hz := locate_in hm (in_patch.mp hx)
    rw [Finset.sum_eq_single_of_mem z hz]
    · exact indicator_of_mem (show x ∈ (e i).symm ⁻¹' square m z from (in_square hm _ _).mpr rfl) _
    intro y _ hne
    exact indicator_of_notMem (show x ∉ (e i).symm ⁻¹' square m y from
      fun hy => hne ((in_square hm _ y).mp hy)) _
  have h0 : portion (patch e) i x = 0 := by simp [portion,hx]
  simp [panel,indicator,h0]

theorem panel_law (h : Windows μ D e a b L) (i : ι) (hm : 0 < m) :
    CellLaw μ (panel e i m) m (b/(m:ℝ)^2) := by
  refine ⟨fun z _ => panel_part e i m z, ?_, fun z hz => ((panel_density h i hm).bounds z hz).2⟩
  intro x
  rw [panel_sum _ _ hm]
  exact (portion_part (fun j => (patch_open e j).measurableSet) i).upper x

#print axioms panel_part
#print axioms panel_bound
#print axioms panel_density
#print axioms panel_sum
#print axioms panel_law

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
variable {E α : Type*} [MeasurableSpace E] [Fintype α]
    {μ : Measure E} [IsProbabilityMeasure μ] {w : E → ℝ}
    {g : Vertex → E → ℝ} {m : ℕ} {B : ℝ} {T : Finset Vertex} {S : Set E}

def visited (m : ℕ) (g : Vertex → E → ℝ) (Y : α → E) (F : Finset α) :=
  (board m).filter fun z => ∃ i ∈ F, 0 < g z (Y i)

omit [MeasurableSpace E] [Fintype α] in
theorem visited_sub (m : ℕ) (g : Vertex → E → ℝ) (Y : α → E) (F : Finset α) :
    visited m g Y F ⊆ board m := Finset.filter_subset _ _

omit [IsProbabilityMeasure μ] in
theorem CellLaw.visits (h : CellLaw μ g m B) (hw : ∀ x, ∑ z ∈ board m, g z x = w x)
    (Y : α → E) (F : Finset α) :
    (∑ i ∈ F, w (Y i)) / (Fintype.card α:ℝ) ≤
      ∑ z ∈ visited m g Y F, sampleMean Y (g z) := by
  simp only [sampleMean,← Finset.sum_div]
  rw [Finset.sum_comm (s := visited m g Y F)]
  refine div_le_div_of_nonneg_right ((Finset.sum_le_sum fun i hi => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) ?_)) (by positivity)
  · rw [← hw]
    exact le_of_eq (Finset.sum_subset (visited_sub _ _ _ _) (fun z hz hn =>
      le_antisymm (le_of_not_gt fun hpos =>
        hn (Finset.mem_filter.mpr ⟨hz,i,hi,hpos⟩)) ((h.part z hz).lower _))).symm
  · exact fun _ _ _ => Finset.sum_nonneg fun z hz =>
      (h.part z (Finset.mem_filter.mp hz).1).lower _

theorem CellLaw.inside (h : CellLaw μ g m B) (hw : ∀ x, ∑ z ∈ board m, g z x = w x)
    (ht : T ⊆ board m) (hs : MeasurableSet S)
    (hin : ∀ z ∈ T, ∀ x, 0 < g z x → x ∈ S) :
    ∑ z ∈ T, ∫ x, g z x ∂μ ≤ share μ w S := by
  rw [← total_share hw h.part]
  refine (Finset.sum_le_sum fun z hz => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg ht (fun z hz _ => (h.part _ hz).share_nonneg _ _))
  rw [share,← integral_indicator hs]
  exact le_of_eq (integral_congr_ae (ae_of_all _ (fun x => by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
    rw [indicator_of_notMem hx]
    exact le_antisymm (le_of_not_gt fun hp => hx (hin z hz x hp)) ((h.part z (ht hz)).lower x))))

#print axioms visited_sub
#print axioms CellLaw.visits
#print axioms CellLaw.inside

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S V : Set E} {m : ℕ} {z : Vertex}
    {e : ι → Grid 2 ≃ₜ E} {U : ι → Set E} {i : ι}
    {a b L K r ε : ℝ} [Fintype ι] [Nonempty ι]

variable {α : Type*} [Fintype α] {Y : α → E} {F : Finset α}

omit [MeasurableSpace E] [BorelSpace E] [Nonempty ι] in
theorem panel_cell {x : E} (hx : 0 < panel e i m z x) : (e i).symm x ∈ square m z := by
  by_contra hn
  rw [panel,indicator_of_notMem (show x ∉ (e i).symm ⁻¹' square m z from hn)] at hx
  exact lt_irrefl _ hx

omit [IsProbabilityMeasure μ] [Nonempty ι] [Fintype α] [BorelSpace E] in
theorem near_visits (h : Windows μ D e a b L) (hm : 0 < m)
    (hz : z ∈ visited m (panel e i m) Y F ∪ halo m (visited m (panel e i m) Y F))
    (x : E) (hx : 0 < panel e i m z x) :
    x ∈ region Y F (2*L/m) := by
  obtain ⟨v,hv,ha⟩ : ∃ v ∈ visited m (panel e i m) Y F, v = z ∨ axial v z := by
    rcases Finset.mem_union.mp hz with hz|hz
    · exact ⟨z,hz,.inl rfl⟩
    obtain ⟨v,hv,ha⟩ := (in_halo.mp hz).2.2
    exact ⟨v,hv,.inr ha⟩
  obtain ⟨j,hj,hg⟩ := (Finset.mem_filter.mp hv).2
  have hh := (h.speed i ((e i).symm x) ((e i).symm (Y j))).trans
    (mul_le_mul_of_nonneg_left (nearby_distance hm (panel_cell hg) (panel_cell hx) ha)
      h.bound.le)
  rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply,← mul_div_assoc,mul_comm L] at hh
  exact mem_pool.mpr ⟨j,hj,mem_closedBall.mpr hh⟩

#print axioms panel_cell
#print axioms near_visits

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S V : Set E} {m : ℕ} {z : Vertex}
    {e : ι → Grid 2 ≃ₜ E} {U : ι → Set E} {i : ι}
    {a b L K r ε : ℝ} [Fintype ι] [Nonempty ι]

variable {α : Type*} [Fintype α] {Y : α → E} {F : Finset α}

theorem panel_share (h : Windows μ D e a b L) (hm : 4 ≤ m)
    (he : 0 < ε) (he' : margin ((Fintype.card ι:ℝ)⁻¹*a) b ε) (i : ι)
    (hd : discrepancy m (ε/(m:ℝ)^2) (deviation μ (panel e i m) Y)) (F : Finset α) :
    (∑ j ∈ F, portion (patch e) i (Y j)) / (Fintype.card α:ℝ) ≤
      rebuilt μ Y (portion (patch e) i) (region Y F (2*L/m)) ∧
    accurate (∫ x, portion (patch e) i x ∂μ) (sampleMean Y (portion (patch e) i)) (1/m) := by
  have hp : 0 < m := by omega
  have hu := panel_density h i hp
  have hl := panel_law h i hp
  have hw := panel_sum e i hp
  have hb := hl.visits hw Y F
  have hi := hl.inside hw (Finset.union_subset (visited_sub m (panel e i m) Y F)
    (halo_inside m _)) (region_measurable Y F (2*L/m))
    (fun _ hz => near_visits h hp hz)
  have hr := hd.reach hu hm he he' (visited_sub m (panel e i m) Y F)
  have ht := hd.totals hu hm he he'
  have hn := (hd.positive_ratio hu hm he he').1
  have hc := hb.trans (hr.trans (mul_le_mul_of_nonneg_left hi (by linarith)))
  simp only [ratio,gridSum,total_sample hw,total_integral hw hl.part] at hc ht
  exact ⟨hc,ht⟩

omit [Nonempty ι] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem first_mixture (μ : Measure E) (e : ι → Grid 2 ≃ₜ E) (Y : α → E) (S : Set E) :
    mixture μ Y (weights e) 1 S = ∑ i, rebuilt μ Y (portion (patch e) i) S := by
  change (∑ z : ι × Address 2 0, rebuilt μ Y (weight e z.1 z.2) S) = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hq (q : Address 2 0) : weight e i q = portion (patch e) i :=
    funext (weight_first e i q)
  simp_rw [hq]
  change (∑ _ : Unit, rebuilt μ Y (portion (patch e) i) S) = _
  simp

#print axioms panel_share
#print axioms first_mixture

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S V : Set E} {m : ℕ} {z : Vertex}
    {e : ι → Grid 2 ≃ₜ E} {U : ι → Set E} {i : ι}
    {a b L K r ε : ℝ} [Fintype ι] [Nonempty ι]

variable {α : Type*} [Fintype α] {Y : α → E} {F : Finset α}

/-- A single use of the overlap estimate turns the normalized bounds
within each window into a global Hall inequality. -/
theorem padded_union [Nonempty α] (h : Windows μ D e a b L)
    {p : ℝ} (s : Hierarchy μ D (weights e) 2 p K) (hp : 0 < p) (hk : 0 < K)
    (hm : 4 ≤ m) (he : 0 < ε) (he' : margin ((Fintype.card ι:ℝ)⁻¹*a) b ε)
    (hy : ∀ j, Y j ∈ D)
    (hd : ∀ i, discrepancy m (ε/(m:ℝ)^2) (deviation μ (panel e i m) Y)) :
    enough μ Y ((2*L+K)/m) := by
  intro F _
  have hh i := panel_share h hm he he' i (hd i) F
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hh i).1)
  rw [← Finset.sum_div,Finset.sum_comm,← first_mixture] at ht
  have htot (j : α) : (∑ i, portion (patch e) i (Y j)) = 1 :=
    portion_total (h.cover ▸ hy j)
  simp only [htot,Finset.sum_const,nsmul_eq_mul,mul_one] at ht
  have ha (z : Grouping ι 2 (0+1)) :
      accurate (∫ x, weights e (0+1) z x ∂μ) (sampleMean Y (weights e (0+1) z)) (1/m) := by
    let w : ι × Address 2 0 := z
    have hw : weights e (0+1) z = portion (patch e) w.1 := funext (weight_first e w.1 w.2)
    rw [hw]
    exact (hh w.1).2
  have hr : 1/(m:ℝ) ∈ Icc (0:ℝ) (1/4) :=
    ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)⟩
  have hg : 0 ≤ K * mesh 0 * (1/(m:ℝ)) := by simp [mesh];positivity
  have hw := s.one hp 0 hr ha (region_measurable Y F (2*L/m))
    (region_measurable _ _ _) (region_grows _ _ _ hg) (region_thickens _ _ _ _)
  rw [s.at_root hy,show 2*L/m+K*mesh 0*(1/(m:ℝ))=(2*L+K)/m by simp [mesh,add_mul,div_eq_mul_inv]] at hw
  simpa only [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,region] using ht.trans hw

#print axioms padded_union

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Real
open scoped Classical
variable {m n : ℕ} {W b ε α : ℝ}

def scale (n : ℕ) := √(log n)

def count (W : ℝ) (n : ℕ) := ⌊(W * cloudRate 2 n)⁻¹⌋₊

theorem sharp_square (hn : 1 ≤ n) :
    cloudRate 2 n ^ 2 = scale n ^ 3 / n := by
  have hp : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  rw [cloudRate_plane,div_pow,sq_sqrt (by positivity),scale,sqrt_eq_rpow,
    ← rpow_mul_natCast hp,← rpow_mul_natCast hp]
  norm_num

theorem large_scale :
    ∀ᶠ n in atTop, 1 ≤ scale n ∧ log n = scale n ^ 2 := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually (eventually_ge_atTop 1)] with n hn
  change 1 ≤ log n at hn
  exact ⟨Real.one_le_sqrt.mpr hn,(Real.sq_sqrt (by linarith : 0 ≤ log n)).symm⟩

theorem count_precision (hW : 0 < W) :
    ∀ᶠ n in atTop, 4 ≤ count W n ∧ 1/(count W n:ℝ) ≤ 2*W*cloudRate 2 n ∧
      (count W n:ℝ) * (W*cloudRate 2 n) ≤ 1 := by
  have ht : Tendsto (fun n => W*cloudRate 2 n) atTop (𝓝 0) := by
    simpa using (vanishing_rate (d:=2) (by norm_num)).const_mul W
  filter_upwards [positive_rate 2,ht.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/4 by norm_num))] with n hn hs
  let x := W*cloudRate 2 n
  have hx : 0 < x := mul_pos hW hn
  have hm : 4 ≤ count W n := by
    refine Nat.le_floor ?_
    rw [le_inv_comm₀ (by norm_num) hx]
    exact (show x < 1/4 from hs).le.trans (by norm_num)
  have hp : (4:ℝ) ≤ count W n := by exact_mod_cast hm
  have h1 : (count W n:ℝ) ≤ x⁻¹ := Nat.floor_le (by positivity)
  have h2 : x⁻¹ < count W n + (1:ℝ) := Nat.lt_floor_add_one _
  refine ⟨hm,?_,(le_div_iff₀ hx).mp (by rwa [one_div])⟩
  rw [mul_assoc,one_div,inv_le_comm₀ (by linarith) (by positivity)]
  change (2*x)⁻¹ ≤ (count W n:ℝ)
  rw [mul_inv_rev];linarith

#print axioms sharp_square
#print axioms large_scale
#print axioms count_precision

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Real
open scoped Classical
variable {m n : ℕ} {W b ε α : ℝ}

theorem budget (hW : 1 ≤ W) (hn : 1 ≤ n) (hs : 1 ≤ scale n)
    (hm : 4 ≤ m) (hh : (m:ℝ) * (W*cloudRate 2 n) ≤ 1) :
    m+1 ≤ n ∧ W^2 * (m:ℝ)^2 * scale n^3 ≤ n := by
  have h0 := mul_nonneg (Nat.cast_nonneg m) (mul_nonneg (zero_le_one.trans hW)
    (show 0 ≤ cloudRate 2 n by rw [cloudRate_plane]; exact div_nonneg (rpow_nonneg (log_nonneg (by exact_mod_cast hn)) _) (by positivity)))
  have h1 := pow_le_pow_left₀ h0 hh 2
  rw [mul_pow,mul_pow,sharp_square hn,one_pow] at h1
  have h2 : W^2 * (m:ℝ)^2 * scale n^3 ≤ n := by
    rw [← div_le_one (show (0:ℝ) < n by exact_mod_cast hn)]
    convert h1 using 1
    ring
  refine ⟨?_,h2⟩
  have h3 : (m:ℝ)^2 ≤ n := by
    refine le_trans ?_ h2
    simpa only [one_mul,mul_one] using
      (mul_le_mul (mul_le_mul_of_nonneg_right (one_le_pow₀ hW (n:=2))
        (sq_nonneg (m:ℝ))) (one_le_pow₀ hs (n:=3)) zero_le_one (by positivity))
  have h4 : m^2 ≤ n := by exact_mod_cast h3
  have : 4*m ≤ m^2 := by simpa only [sq] using Nat.mul_le_mul_right m hm
  omega

theorem parameter_choice (hb : 0 < b) (he : 0 < ε) :
    ∃ W : ℝ, 1 ≤ W ∧ ∃ α > (0:ℝ), α ≤ 1 ∧
    1200*α*b*508 ≤ ε ∧ 1200*508 ≤ ε * α * W^2 := by
  let α := min 1 (ε/(1200*b*508))
  have ha : 0 < α := lt_min zero_lt_one (by positivity)
  refine ⟨max 1 (√(1200*508/(ε*α))),le_max_left _ _,α,ha,min_le_left _ _,?_,?_⟩
  · have h1 := (le_div_iff₀ (by positivity : 0 < 1200*b*508)).mp
      (show α ≤ ε/(1200*b*508) from min_le_right _ _)
    linarith
  rw [mul_comm (ε*α),← div_le_iff₀ (by positivity : 0 < ε*α)]
  exact (sq_sqrt (by positivity : 0 ≤ 1200*508/(ε*α))).symm.le.trans
    (pow_le_pow_left₀ (sqrt_nonneg _) (le_max_right _ _) _)

#print axioms budget
#print axioms parameter_choice

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Real
open scoped Classical
variable {m n : ℕ} {W b ε α : ℝ}

def target (ε : ℝ) (m : ℕ) := ε / (m:ℝ)^2 / 508

theorem target_eq (ε : ℝ) (m : ℕ) : 508*target ε m = ε/(m:ℝ)^2 := by
  unfold target;ring

theorem tuned (hb : 0 < b) (he : 0 < ε) :
    ∃ W > (0:ℝ), ∀ᶠ n in atTop, let m := count W n
      4 ≤ m ∧ 1/(m:ℝ) ≤ 2*W*cloudRate 2 n ∧
      (∃ α, Tuning n (scale n) (b/(m:ℝ)^2) (target ε m) α) ∧
      m+1 ≤ n ∧ log n ≤ scale n ^ 2 := by
  obtain ⟨W,hW,α,ha,ha',hl,he'⟩ := parameter_choice hb he
  have hw := zero_lt_one.trans_le hW
  refine ⟨W,hw,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),count_precision hw,large_scale] with n hn hm hs
  let m := count W n
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < count W n from by omega)
  obtain ⟨h1,h2⟩ := budget hW hn hs.1 hm.1 hm.2.2
  refine ⟨hm.1,hm.2.1,⟨α,hs.1,ha,ha',?_,?_⟩,h1,hs.2.le⟩
  · change _ * (b / (m:ℝ)^2) ≤ target ε m
    unfold target
    field_simp
    linarith
  have ht := (mul_le_mul_of_nonneg_right he' (show 0 ≤ (m:ℝ)^2 * scale n^3 from
    mul_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans hs.1) _))).trans
    (show ε * α * W^2 * ((m:ℝ)^2 * scale n^3) ≤ ε * α * n from by
      rw [mul_assoc (ε * α),← mul_assoc (W^2)]
      exact mul_le_mul_of_nonneg_left h2 (by positivity))
  change 1200 * scale n^3 ≤ target ε m * (n:ℝ) * α
  unfold target
  field_simp
  linarith

#print axioms target_eq
#print axioms tuned

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S V : Set E} {m : ℕ} {z : Vertex}
    {e : ι → Grid 2 ≃ₜ E} {U : ι → Set E} {i : ι}
    {a b L K r ε : ℝ} [Fintype ι] [Nonempty ι]

variable {α : Type*} [Fintype α] {Y : α → E} {F : Finset α}
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E} {W : ℝ}

theorem charts_accurate (h : Windows μ D e a b L) (hw : Draws P μ Z) (he : 0 < ε)
    (hs : ∀ᶠ n in atTop, let m := count W n
      4 ≤ m ∧ 1/(m:ℝ) ≤ 2*W*cloudRate 2 n ∧
      (∃ t, Tuning n (scale n) (b/(m:ℝ)^2) (target ε m) t) ∧
      m+1 ≤ n ∧ Real.log n ≤ scale n ^ 2) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ i,
      discrepancy (count W n) (ε/(count W n:ℝ)^2)
        (sampleDelta μ (panel e i (count W n)) Z n ω) := by
  have hi (i : ι) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, links (count W n) (scale n)
      (target ε (count W n)) (sampleDelta μ (panel e i (count W n)) Z n ω) := by
    refine eventual_links hw (B:=fun n => b/(count W n:ℝ)^2) ?_
    filter_upwards [hs] with n hn
    exact ⟨panel_law h i (by have := hn.1;omega),hn.2.2⟩
  filter_upwards [ae_all_iff.mpr hi] with ω hω
  filter_upwards [hs, eventually_all.mpr hω] with n hn hl
  intro i
  obtain ⟨_,ht⟩ := hn.2.2.1
  have hh := (hl i).loop_control (by unfold target;positivity) hn.2.2.2.1 hn.2.2.2.2 ht.large
  rw [target_eq] at hh
  exact hh.regions

theorem planar_sampling (h : Windows μ D e a b L)
    {p : ℝ} (s : Hierarchy μ D (weights e) 2 p K) (hp : 0 < p) (hk : 0 < K)
    (hw : Draws P μ Z) :
    ∃ C > (0:ℝ), ∀ᵐ ω ∂P, ∀ᶠ n in atTop, enough μ
      (fun i : Fin n => Z i.val ω) (C * cloudRate 2 n) := by
  have hl := h.lower
  have hL := h.bound
  obtain ⟨ε,he,he'⟩ := choose_margin (show 0 < (Fintype.card ι:ℝ)⁻¹*a by positivity) h.upper
  obtain ⟨W,hW,hs⟩ := tuned h.upper he
  refine ⟨(2*L+K)*(2*W),by positivity,?_⟩
  filter_upwards [hw.stays h.fixed,charts_accurate h hw he hs] with ω hω hg
  filter_upwards [eventually_gt_atTop (0:ℕ),hs,hg] with n hn hc hd
  have : NeZero n := ⟨hn.ne'⟩
  have hh := padded_union (Y:=fun i : Fin n => Z i.val ω) h s hp hk hc.1 he he'
    (fun j => hω j.val) hd
  refine hh.mono ?_
  rw [mul_assoc (2*L+K),div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hc.2.1 (by positivity)

#print axioms charts_accurate
#print axioms planar_sampling

end NonLocalLib.Kernel.MassAssignment.Plane
