module

public import NonLocalLib.Kernel.MatchTails
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mass corrections along a hierarchy of overlapping windows
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
variable {E ι J : Type*} [MeasurableSpace E] [Fintype ι]
    {μ : Measure E} {w : E → ℝ} {z : ι → E} {r : ℝ} {S V : Set E}

def share (μ : Measure E) (w : E → ℝ) (S : Set E) := ∫ x in S, w x ∂μ

/-- The mass of a cell is changed to its observed weight, leaving
the conditional distribution inside that cell fixed. -/
def rebuilt (μ : Measure E) (z : ι → E) (w : E → ℝ) (S : Set E) :=
  (sampleMean z w / (∫ x, w x ∂μ)) * share μ w S

theorem Part.share_nonneg (hw : Part w) (μ : Measure E) (S : Set E) :
    0 ≤ share μ w S := integral_nonneg hw.lower

theorem Part.observed_nonneg (hw : Part w) (z : ι → E) :
    0 ≤ sampleMean z w :=
  div_nonneg (Finset.sum_nonneg fun _ _ => hw.lower _) (by positivity)

theorem Part.rebuilt_nonneg (hw : Part w) (μ : Measure E) (z : ι → E) (S : Set E) :
    0 ≤ rebuilt μ z w S :=
  mul_nonneg (div_nonneg (hw.observed_nonneg z) (integral_nonneg hw.lower))
    (hw.share_nonneg _ _)

theorem Part.rebuilt_bound (hw : Part w) (hp : 0 < ∫ x, w x ∂μ)
    (ha : accurate (∫ x, w x ∂μ) (sampleMean z w) r) (S : Set E) :
    (1-r)*share μ w S ≤ rebuilt μ z w S ∧ rebuilt μ z w S ≤ (1+r)*share μ w S := by
  have hs := hw.share_nonneg μ S
  exact ⟨mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mpr ha.1) hs,
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr ha.2) hs⟩

theorem Part.rebuilt_compl [IsFiniteMeasure μ] (hw : Part w) (hp : 0 < ∫ x, w x ∂μ)
    (z : ι → E) (hS : MeasurableSet S) :
    rebuilt μ z w S + rebuilt μ z w Sᶜ = sampleMean z w := by
  rw [rebuilt,rebuilt,← mul_add,share,share,integral_add_compl hS hw.integrable,
    div_mul_cancel₀ _ hp.ne']

theorem Part.share_gap (hw : Part w) (μ : Measure E)
    [IsFiniteMeasure μ] (hS : MeasurableSet S) (hV : MeasurableSet V) (h : S ⊆ V) :
    share μ w V = share μ w S + share μ w (V \ S) ∧
    share μ w Sᶜ = share μ w Vᶜ + share μ w (V \ S) := by
  constructor
  · rw [share,share,share,← setIntegral_union (disjoint_sdiff_self_right) (hV.diff hS)
      hw.integrable.integrableOn hw.integrable.integrableOn,Set.union_sdiff_cancel h]
  have hu : Vᶜ ∪ (V \ S) = Sᶜ := by ext; simp only [mem_union,Set.mem_sdiff,mem_compl_iff]; grind
  have hd : Disjoint Vᶜ (V \ S) := Set.disjoint_left.mpr fun _ hx hv => hx hv.1
  rw [share,share,share,← setIntegral_union hd (hV.diff hS)
    hw.integrable.integrableOn hw.integrable.integrableOn,hu]

#print axioms Part.share_nonneg
#print axioms Part.observed_nonneg
#print axioms Part.rebuilt_nonneg
#print axioms Part.rebuilt_bound
#print axioms Part.rebuilt_compl
#print axioms Part.share_gap

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
variable {E ι J : Type*} [MeasurableSpace E] [Fintype ι]
    {μ : Measure E} {w : E → ℝ} {z : ι → E} {r : ℝ} {S V : Set E}

variable {F : Finset J} {v : J → E → ℝ}

omit [MeasurableSpace E] in
theorem total_sample (he : ∀ x, (∑ j ∈ F, v j x) = w x) (z : ι → E) :
    (∑ j ∈ F, sampleMean z (v j)) = sampleMean z w := by
  simp only [sampleMean,← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [he]

variable [IsFiniteMeasure μ]

theorem total_integral (he : ∀ x, (∑ j ∈ F, v j x) = w x)
    (hp : ∀ j ∈ F, Part (v j)) :
    (∑ j ∈ F, ∫ x, v j x ∂μ) = ∫ x, w x ∂μ := by
  rw [← integral_finsetSum F (fun j hj => (hp j hj).integrable)]
  simp only [he]

theorem total_share (he : ∀ x, (∑ j ∈ F, v j x) = w x)
    (hp : ∀ j ∈ F, Part (v j)) (μ : Measure E) [IsFiniteMeasure μ] (S : Set E) :
    (∑ j ∈ F, share μ (v j) S) = share μ w S :=
  total_integral he hp

theorem aggregate (he : ∀ x, (∑ j ∈ F, v j x) = w x)
    (hp : ∀ j ∈ F, Part (v j))
    (ht : ∀ j ∈ F, 0 < ∫ x, v j x ∂μ)
    (ha : ∀ j ∈ F, accurate (∫ x, v j x ∂μ) (sampleMean z (v j)) r) (S : Set E) :
    (1-r)*share μ w S ≤ ∑ j ∈ F, rebuilt μ z (v j) S ∧
    (∑ j ∈ F, rebuilt μ z (v j) S) ≤ (1+r)*share μ w S := by
  rw [← total_share he hp μ S,Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j hj => ((hp j hj).rebuilt_bound (ht j hj) (ha j hj) S).1,
    Finset.sum_le_sum fun j hj => ((hp j hj).rebuilt_bound (ht j hj) (ha j hj) S).2⟩

theorem parent_accuracy (he : ∀ x, (∑ j ∈ F, v j x) = w x)
    (hp : ∀ j ∈ F, Part (v j))
    (ha : ∀ j ∈ F, accurate (∫ x, v j x ∂μ) (sampleMean z (v j)) r) :
    accurate (∫ x, w x ∂μ) (sampleMean z w) r := by
  rw [accurate,← total_integral he hp,← total_sample he z,Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j hj => (ha j hj).1,
    Finset.sum_le_sum fun j hj => (ha j hj).2⟩

#print axioms total_sample
#print axioms total_integral
#print axioms total_share
#print axioms aggregate
#print axioms parent_accuracy

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
variable {E ι J : Type*} [MeasurableSpace E] [Fintype ι]
    {μ : Measure E} {w : E → ℝ} {z : ι → E} {r : ℝ} {S V : Set E}

variable {F : Finset J} {v : J → E → ℝ}

theorem absorb_gap {a g r : ℝ} (hr : r ≤ 1/4) (hg : 0 ≤ g) (hl : 4*r*a ≤ g) :
    (1+r)*a ≤ (1-r)*(a+g) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) hg]

theorem transport_step [IsFiniteMeasure μ] (hw : Part w)
    (hm : 0 < ∫ x, w x ∂μ) (he : ∀ x, (∑ j ∈ F, v j x) = w x)
    (hp : ∀ j ∈ F, Part (v j)) (ht : ∀ j ∈ F, 0 < ∫ x, v j x ∂μ)
    (ha : ∀ j ∈ F, accurate (∫ x, v j x ∂μ) (sampleMean z (v j)) r)
    (hr : r ≤ 1/4) (hS : MeasurableSet S) (hV : MeasurableSet V) (h : S ⊆ V)
    (hg : 4*r*min (share μ w S) (share μ w Vᶜ) ≤ share μ w (V \ S)) :
    ∑ j ∈ F, rebuilt μ z (v j) S ≤ rebuilt μ z w V := by
  have hq := parent_accuracy he hp ha
  obtain ⟨h1,h2⟩ := hw.share_gap μ hS hV h
  have hz := hw.share_nonneg μ (V \ S)
  rcases le_total (share μ w S) (share μ w Vᶜ) with hor|hor
  · rw [min_eq_left hor] at hg
    apply (aggregate he hp ht ha S).2.trans
    apply le_trans _ (hw.rebuilt_bound hm hq V).1
    rw [h1]
    exact absorb_gap hr hz hg
  rw [min_eq_right hor] at hg
  have hc : rebuilt μ z w Vᶜ ≤ ∑ j ∈ F, rebuilt μ z (v j) Sᶜ := by
    apply (hw.rebuilt_bound hm hq Vᶜ).2.trans
    apply le_trans _ (aggregate he hp ht ha Sᶜ).1
    rw [h2]
    exact absorb_gap hr hz hg
  have hf : (∑ j ∈ F, rebuilt μ z (v j) S) + ∑ j ∈ F, rebuilt μ z (v j) Sᶜ =
      sampleMean z w := by
    rw [← Finset.sum_add_distrib,← total_sample he z]
    exact Finset.sum_congr rfl fun j hj => (hp j hj).rebuilt_compl (ht j hj) z hS
  linarith only [hc,hf,hw.rebuilt_compl hm z hV]

#print axioms absorb_gap
#print axioms transport_step

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {d L k : ℕ} {p K r β : ℝ}
    {B : ℕ → Type*} [∀ k, Fintype (B k)] {u : ∀ k, B k → E → ℝ}
    [Fintype ι] {z : ι → E}

def thickens (S V : Set E) (r : ℝ) := ∀ x ∈ S, ∀ y, dist y x ≤ r → y ∈ V

def passage (μ : Measure E) (w : E → ℝ) (L : ℝ) : Prop :=
  ∀ r ∈ Icc (0:ℝ) (1/4), ∀ S V : Set E, MeasurableSet S → MeasurableSet V →
    S ⊆ V → thickens S V (L*r) →
      4*r*min (share μ w S) (share μ w Vᶜ) ≤ share μ w (V \ S)

/-- A nested system of weights. Siblings may overlap. The geometric
hypotheses involve only the fixed law, never the observed points. -/
structure Hierarchy (μ : Measure E) (D : Set E) {B : ℕ → Type*} [∀ k, Fintype (B k)]
    (u : ∀ k, B k → E → ℝ) (d : ℕ) (p K : ℝ) where
  parent : ∀ k, B (k+1) → B k
  fixed : ∀ᵐ x ∂μ, x ∈ D
  base : ∀ i : B 0, ∀ x ∈ D, u 0 i x = 1
  total : ∀ k, ∀ x ∈ D, (∑ i, u k i x) = 1
  part : ∀ k, ∀ i : B k, Part (u k i)
  split : ∀ k, ∀ i : B k, ∀ x,
    (∑ j with parent k j = i, u (k+1) j x) = u k i x
  size : ∀ k, ∀ i : B k, p * mesh k ^ d ≤ ∫ x, u k i x ∂μ
  diameter : ∀ k, ∀ i : B k, ∀ x ∈ D, ∀ y ∈ D, 0 < u k i x → 0 < u k i y →
    dist x y ≤ K * mesh k
  crossing : ∀ k, ∀ i : B k, passage μ (u k i) (K * mesh k)

omit [BorelSpace E] [IsProbabilityMeasure μ] in
theorem Hierarchy.positive (s : Hierarchy μ D u d p K) (hp : 0 < p)
    (k : ℕ) (i : B k) : 0 < ∫ x, u k i x ∂μ :=
  lt_of_lt_of_le (mul_pos hp (pow_pos (mesh_pos k) d)) (s.size k i)

omit [BorelSpace E] in
theorem Hierarchy.mass_one (s : Hierarchy μ D u d p K) (k : ℕ) :
    (∑ i, ∫ x, u k i x ∂μ) = 1 := by
  rw [← integral_finsetSum _ (fun i _ => (s.part k i).integrable)]
  calc
    _ = ∫ _ : E, (1:ℝ) ∂μ := integral_congr_ae (s.fixed.mono (s.total k))
    _ = _ := by simp

def mixture (μ : Measure E) (z : ι → E) (u : ∀ k, B k → E → ℝ) (k : ℕ) (S : Set E) :=
  ∑ i, rebuilt μ z (u k i) S

omit [BorelSpace E] in
theorem Hierarchy.at_root [Nonempty ι] (s : Hierarchy μ D u d p K)
    (hz : ∀ i, z i ∈ D) (S : Set E) :
    mixture μ z u 0 S = μ.real S := by
  have he (i : B 0) : ∫ x, u 0 i x ∂μ = 1 := by
    rw [integral_congr_ae (g:=fun _ => (1:ℝ)) (s.fixed.mono (s.base i))]
    simp
  have hf (i : B 0) : sampleMean z (u 0 i) = 1 := by
    have ht : (Fintype.card ι:ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α:=ι)).ne'
    simp [sampleMean,fun j => s.base i _ (hz j),ht]
  rw [mixture]
  simp only [rebuilt,hf,he,div_one,one_mul,share]
  rw [← integral_finsetSum _ (fun i _ => (s.part 0 i).integrable)]
  rw [integral_congr_ae (g:=fun _ => (1:ℝ))
    (ae_restrict_of_ae (s.fixed.mono (s.total 0)))]
  simp

#print axioms Hierarchy.positive
#print axioms Hierarchy.mass_one
#print axioms Hierarchy.at_root

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {d L k : ℕ} {p K r β : ℝ}
    {B : ℕ → Type*} [∀ k, Fintype (B k)] {u : ∀ k, B k → E → ℝ}
    [Fintype ι] {z : ι → E}

omit [BorelSpace E] in
theorem Hierarchy.one (s : Hierarchy μ D u d p K) (hp : 0 < p)
    (k : ℕ) (hr : r ∈ Icc (0:ℝ) (1/4))
    (ha : ∀ j : B (k+1), accurate (∫ x, u (k+1) j x ∂μ) (sampleMean z (u (k+1) j)) r)
    {S V : Set E} (hS : MeasurableSet S) (hV : MeasurableSet V)
    (hs : S ⊆ V) (hsv : thickens S V (K * mesh k * r)) :
    mixture μ z u (k+1) S ≤ mixture μ z u k V := by
  rw [mixture,mixture,← Finset.sum_fiberwise _ (s.parent k)]
  refine Finset.sum_le_sum fun i _ => ?_
  exact transport_step (s.part k i) (s.positive hp k i) (s.split k i)
    (fun j _ => s.part _ j) (fun j _ => s.positive hp _ j) (fun j _ => ha j)
    hr.2 hS hV hs (s.crossing k i r hr S V hS hV hs hsv)

def region (z : ι → E) (F : Finset ι) (r : ℝ) := pool (fun i => closedBall (z i) r) F

omit [Fintype ι] in
theorem region_measurable (z : ι → E) (F : Finset ι) (r : ℝ) :
    MeasurableSet (region z F r) :=
  pool_measurable fun _ _ => measurableSet_closedBall

omit [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
theorem region_thickens (z : ι → E) (F : Finset ι) (r g : ℝ) :
    thickens (region z F r) (region z F (r+g)) g := by
  intro x hx y hy
  obtain ⟨i,hi,he⟩ := mem_pool.mp hx
  exact mem_pool.mpr ⟨i,hi,mem_closedBall.mpr ((dist_triangle y x (z i)).trans
    (by linarith [mem_closedBall.mp he]))⟩

omit [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
theorem region_grows (z : ι → E) (F : Finset ι) (r : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    region z F r ⊆ region z F (r+g) :=
  fun x hx => region_thickens z F r g x hx x (by simpa using hg)

#print axioms Hierarchy.one
#print axioms region_measurable
#print axioms region_thickens
#print axioms region_grows

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {d L k : ℕ} {p K r β : ℝ}
    {B : ℕ → Type*} [∀ k, Fintype (B k)] {u : ∀ k, B k → E → ℝ}
    [Fintype ι] {z : ι → E}

omit [IsProbabilityMeasure μ] in
theorem Hierarchy.last_weight (s : Hierarchy μ D u d p K) (hp : 0 < p)
    (hz : ∀ i, z i ∈ D) (F : Finset ι) (L : ℕ) (j : B L) :
    (∑ i ∈ F, u L j (z i)) / Fintype.card ι ≤
      rebuilt μ z (u L j) (region z F (K * mesh L)) := by
  have hw := s.part L j
  by_cases hh : ∃ i ∈ F, 0 < u L j (z i)
  · obtain ⟨i,hi,ha⟩ := hh
    have he : share μ (u L j) (region z F (K * mesh L)) = ∫ x, u L j x ∂μ := by
      rw [share,← integral_indicator (region_measurable _ _ _)]
      apply integral_congr_ae
      filter_upwards [s.fixed] with x hx
      by_cases h : 0 < u L j x
      · have hin : x ∈ region z F (K * mesh L) :=
          mem_pool.mpr ⟨i,hi,mem_closedBall.mpr (s.diameter _ j x hx _ (hz i) h ha)⟩
        exact indicator_of_mem hin _
      have hq := le_antisymm (not_lt.mp h) (hw.lower x)
      by_cases he' : x ∈ region z F (K * mesh L) <;> simp [he',hq]
    rw [rebuilt,he,div_mul_cancel₀ _ (s.positive hp L j).ne',sampleMean]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun _ _ _ => hw.lower _) (by positivity)
  have he : ∑ i ∈ F, u L j (z i) = 0 :=
    Finset.sum_eq_zero fun i hi =>
      le_antisymm (not_lt.mp fun ha => hh ⟨i,hi,ha⟩) (hw.lower _)
  rw [he,zero_div]
  exact hw.rebuilt_nonneg μ _ _

omit [IsProbabilityMeasure μ] in
theorem Hierarchy.leaf (s : Hierarchy μ D u d p K) (hp : 0 < p)
    (hz : ∀ i, z i ∈ D) (F : Finset ι) (L : ℕ) :
    ∑ _i ∈ F, (Fintype.card ι:ℝ)⁻¹ ≤ mixture μ z u L (region z F (K * mesh L)) := by
  have hb := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => s.last_weight hp hz F L j)
  rw [← Finset.sum_div,Finset.sum_comm] at hb
  simpa [fun i => s.total L _ (hz i),div_eq_mul_inv,mixture] using hb

#print axioms Hierarchy.last_weight
#print axioms Hierarchy.leaf

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {d L k : ℕ} {p K r β : ℝ}
    {B : ℕ → Type*} [∀ k, Fintype (B k)] {u : ∀ k, B k → E → ℝ}
    [Fintype ι] {z : ι → E}

variable [Nonempty ι]

theorem Hierarchy.move (s : Hierarchy μ D u d p K) (hp : 0 < p) (hK : 0 ≤ K)
    (hz : ∀ i, z i ∈ D) (F : Finset ι)
    (hb : β ∈ Icc (0:ℝ) 1) (he : estimates μ u z (slack β L) L)
    (k : ℕ) (hk : k ≤ L) (a : ℝ) :
    mixture μ z u k (region z F a) ≤
      μ.real (region z F (a + K * ∑ j ∈ Finset.range k, mesh j * slack β L (j+1))) := by
  induction k generalizing a with
  | zero => simp [s.at_root hz]
  | succ k ih =>
    let b := K * mesh k * slack β L (k+1)
    have ht := slack_bounds hb L (k+1)
    have hb' : 0 ≤ b := mul_nonneg (mul_nonneg hK (mesh_pos _).le) ht.1
    apply (s.one hp k ht (he _ hk) (region_measurable z F a)
      (region_measurable z F (a+b)) (region_grows z F a hb') (region_thickens z F a b)).trans
    rw [Finset.sum_range_succ]
    simpa only [b,mul_add,mul_assoc,add_assoc,add_left_comm,add_comm] using ih (by omega) (a+b)

theorem Hierarchy.quotas (s : Hierarchy μ D u d p K) (hp : 0 < p) (hK : 0 ≤ K)
    (hz : ∀ i, z i ∈ D) (hb : β ∈ Icc (0:ℝ) 1) (he : estimates μ u z (slack β L) L) :
    enough μ z (K * (mesh L + travel β L)) := by
  intro F _
  rw [mul_add]
  exact (s.leaf hp hz F L).trans (s.move hp hK hz F hb he L le_rfl _)

#print axioms Hierarchy.move
#print axioms Hierarchy.quotas

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Real
open scoped Classical
variable {n k L d : ℕ} {p A β : ℝ}

/-- The elementary hierarchy has an additional logarithmic cost in
dimension two. This function records that cost without identifying it
with the sharp planar scale. -/
def treeRate (d n : ℕ) :=
  if d = 2 then log n * (log n / n) ^ (d:ℝ)⁻¹ else cloudRate d n

def decay (d : ℕ) := if d = 2 then (1/2:ℝ) else 2/5

def budget (d : ℕ) (A : ℝ) := (4 + (log 2)⁻¹) * (2 * A ^ (d:ℝ)⁻¹)

theorem decay_range (d : ℕ) : decay d ∈ Icc (0:ℝ) 1 := by
  unfold decay
  split <;> norm_num

theorem decay_power (hd : 2 ≤ d) : (1/2:ℝ)^d ≤ (decay d)^2 := by
  unfold decay
  split
  · subst d
    exact le_rfl
  exact (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
    (by omega : 3 ≤ d)).trans (by norm_num)

theorem budget_pos (ha : 0 < A) (d : ℕ) : 0 < budget d A := by
  have hh := log_pos (by norm_num : (1:ℝ) < 2)
  unfold budget
  positivity

theorem window.budget_bound (h : window d A n L) (hd : 2 ≤ d)
    (ha : 1 ≤ A) (hn : 1 < n) (hl : 1 ≤ log n) :
    mesh L + travel (decay d) L ≤ budget d A * treeRate d n := by
  have hm := h.upper (by omega) (by linarith) hn
  have hx := log_pos (by norm_num : (1:ℝ) < 2)
  have hy : 0 < 4 + (log 2)⁻¹ := by positivity
  have hu := mesh_pos L
  unfold treeRate decay budget
  by_cases he : d = 2
  · rw [ite_eq_left he,ite_eq_left he,travel_equal]
    have hc := h.log_count (by omega) ha (by omega) hl
    rw [div_eq_mul_inv] at hc
    calc
      _ = (1 + (L:ℝ)/2) * mesh L := by ring
      _ ≤ ((4 + (log 2)⁻¹)*log n) * (2*A^(d:ℝ)⁻¹ * (log n / n)^(d:ℝ)⁻¹) := by
        apply mul_le_mul _ hm hu.le (mul_nonneg hy.le (zero_le_one.trans hl))
        linarith [Nat.cast_nonneg (α:=ℝ) L]
      _ = _ := by ring
  rw [ite_eq_right he,ite_eq_right he,cloudRate_higher (by omega) (by omega)]
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hm hy.le)
  nlinarith [travel_contracts L,mul_nonneg (inv_nonneg.mpr hx.le) hu.le]

#print axioms decay_range
#print axioms decay_power
#print axioms budget_pos
#print axioms window.budget_bound

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {d L k : ℕ} {p K r β : ℝ}
    {B : ℕ → Type*} [∀ k, Fintype (B k)] {u : ∀ k, B k → E → ℝ}
    [Fintype ι] {z : ι → E}

open Real
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E}

omit [BorelSpace E] [MetricSpace E] [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem Draws.stays (hw : Draws P μ Z) (hs : ∀ᵐ x ∂μ, x ∈ D) :
    ∀ᵐ ω ∂P, ∀ i, Z i ω ∈ D :=
  ae_all_iff.mpr fun i => (hw.law i).quasiMeasurePreserving.ae hs

/-- A simultaneous bound for every subset of the first n labels, obtained
from the sampling law, deterministic weights and layer inequalities. -/
theorem Hierarchy.random (s : Hierarchy μ D u d p K) (hd : 2 ≤ d)
    (hp : 0 < p) (hK : 0 < K) (hw : Draws P μ Z) :
    ∃ C > (0:ℝ), ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      enough μ (fun i : Fin n => Z i.val ω) (C * treeRate d n) := by
  let A := 1 + 256 / p
  have ha : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hat : 0 < A := zero_lt_one.trans_le ha
  have hap : 256 ≤ A*p := by
    rw [show A*p = p+256 by dsimp [A]; field_simp]
    linarith
  have hd' : 0 < d := by omega
  obtain ⟨depth,hs⟩ := depth_exists hd' hat
  have hr := hw.all_scales s.part s.mass_one hd' hp ha hap (decay_range d)
    (decay_power hd) s.size hs
  have hl : ∀ᶠ n : ℕ in atTop, 1 ≤ log n :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  refine ⟨K * budget d A,mul_pos hK (budget_pos hat d),?_⟩
  filter_upwards [hw.stays s.fixed,hr] with ω hω he
  filter_upwards [hs,hl,he,eventually_gt_atTop (1:ℕ)] with n hn hn' hq h1
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  rw [mul_assoc]
  exact (s.quotas hp hK.le (fun i : Fin n => hω i.val) (decay_range d) hq).mono
    (mul_le_mul_of_nonneg_left (hn.budget_bound hd ha h1 hn') hK.le)

#print axioms Draws.stays
#print axioms Hierarchy.random

end NonLocalLib.Kernel.MassAssignment
