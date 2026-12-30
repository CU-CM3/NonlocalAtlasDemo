module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import NonLocalLib.Kernel.MatchHierarchy
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volume of transition regions from line segments
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {ν : Measure E} [ν.IsAddHaarMeasure] {Q G A B : Set E} {t r D : ℝ}

def diagonal (Q G : Set E) (t : ℝ) :=
  {p : E × E | p.1 ∈ Q ∧ p.2 ∈ Q ∧ (1-t) • p.1 + t • p.2 ∈ G}

theorem diagonal_measurable (hQ : MeasurableSet Q) (hG : MeasurableSet G) :
    MeasurableSet (diagonal Q G t) :=
  (measurable_fst hQ).inter ((measurable_snd hQ).inter
    (hG.preimage (continuous_fst.const_smul (1-t) |>.add (continuous_snd.const_smul t)).measurable))

theorem slice_bound (x : E) (ht : 1/2 ≤ t) :
    ν ((fun y => (1-t) • x + t • y) ⁻¹' G) ≤
      ENNReal.ofReal ((2:ℝ)^Module.finrank ℝ E) * ν G := by
  have ht0 : 0 < t := by linarith
  have he : (fun y => (1-t) • x + t • y) ⁻¹' G =
      (fun y => t • y) ⁻¹' ((fun z => z + (1-t) • x) ⁻¹' G) := by
    ext y
    simp [add_comm]
  rw [he,ν.addHaar_preimage_smul ht0.ne',measure_preimage_add_right,
    abs_of_pos (by positivity),← inv_pow]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (by positivity) (by rw [inv_le_iff_one_le_mul₀ ht0]; linarith) _)) _

theorem diagonal_half (hQ : MeasurableSet Q) (hG : MeasurableSet G) (ht : 1/2 ≤ t) :
    (ν.prod ν) (diagonal Q G t) ≤
      ENNReal.ofReal ((2:ℝ)^Module.finrank ℝ E) * ν G * ν Q := by
  rw [Measure.prod_apply (diagonal_measurable hQ hG),← setLIntegral_const,
    ← lintegral_indicator hQ]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ Q
  · rw [indicator_of_mem hx]
    refine le_trans (measure_mono ?_) (slice_bound x ht)
    exact fun _ h => h.2.2
  · simp [diagonal,hx]

theorem diagonal_bound (hQ : MeasurableSet Q) (hG : MeasurableSet G) (t : ℝ) :
    (ν.prod ν) (diagonal Q G t) ≤
      ENNReal.ofReal ((2:ℝ)^Module.finrank ℝ E) * ν G * ν Q := by
  rcases le_total (1/2:ℝ) t with h|h
  · exact diagonal_half hQ hG h
  have he : Prod.swap ⁻¹' diagonal Q G (1-t) = diagonal Q G t := by
    ext p
    simp [diagonal,add_comm,and_left_comm]
  rw [← he,← Measure.map_apply measurable_swap (diagonal_measurable hQ hG),Measure.prod_swap]
  exact diagonal_half hQ hG (by linarith)

#print axioms diagonal_measurable
#print axioms slice_bound
#print axioms diagonal_half
#print axioms diagonal_bound

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {ν : Measure E} [ν.IsAddHaarMeasure] {Q G A B : Set E} {t r D : ℝ}

theorem hit_bound (hQ : MeasurableSet Q) (hG : MeasurableSet G)
    (hf : ν Q ≠ ∞) (hg : ν G ≠ ∞) (n : ℕ)
    (hh : A ×ˢ B ⊆ ⋃ j ∈ Finset.range (n+1), diagonal Q G (j/n)) :
    ν.real A * ν.real B ≤ (n+1:ℝ) * ((2:ℝ)^Module.finrank ℝ E * ν.real G * ν.real Q) := by
  have hm : (ν.prod ν) (Q ×ˢ Q) ≠ ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hf hf
  have hs : (⋃ j ∈ Finset.range (n+1), diagonal Q G (j/n)) ⊆ Q ×ˢ Q := by
    intro p hp
    obtain ⟨_,_,hj⟩ := mem_iUnion₂.mp hp
    exact ⟨hj.1,hj.2.1⟩
  rw [← measureReal_prod_prod]
  refine (measureReal_mono hh (measure_ne_top_of_subset hs hm)).trans ?_
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have hi (j : ℕ) : (ν.prod ν).real (diagonal Q G (j/n)) ≤
      (2:ℝ)^Module.finrank ℝ E * ν.real G * ν.real Q := by
    have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg) hf) (diagonal_bound hQ hG ((j:ℝ)/n))
    rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hu
    exact hu
  refine (Finset.sum_le_sum (fun j _ => hi j)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  simp

#print axioms hit_bound

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {ν : Measure E} [ν.IsAddHaarMeasure] {Q G A B : Set E} {t r D : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem chord_step (x y : E) (n j : ℕ) (hn : 0 < n) :
    dist ((1-((j+1:ℕ):ℝ)/n) • x + (((j+1:ℕ):ℝ)/n) • y)
        ((1-(j:ℝ)/n) • x + ((j:ℝ)/n) • y) = dist x y / n := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [dist_eq_norm_sub]
  have hm : (1-((j+1:ℕ):ℝ)/n) • x + (((j+1:ℕ):ℝ)/n) • y -
      ((1-(j:ℝ)/n) • x + ((j:ℝ)/n) • y) = (n:ℝ)⁻¹ • (y-x) := by
    rw [add_sub_add_comm,← sub_smul,← sub_smul,smul_sub]
    push_cast
    rw [show 1-((j:ℝ)+1)/n-(1-j/n) = -(n:ℝ)⁻¹ by field_simp; ring,
        show ((j:ℝ)+1)/n-j/n = (n:ℝ)⁻¹ by field_simp; ring,neg_smul]
    abel
  rw [hm,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    ← dist_eq_norm_sub,dist_comm,div_eq_inv_mul]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem chord_hits (hc : Convex ℝ Q) (hd : ∀ x ∈ Q, ∀ y ∈ Q, dist x y ≤ D)
    (ha : A ⊆ Q) (hb : B ⊆ Q) (hu : ∀ x ∈ Q, x ∈ A ∨ x ∈ B ∨ x ∈ G)
    (hs : ∀ x ∈ A, ∀ y ∈ B, r < dist y x) (hr : 0 ≤ r)
    {n : ℕ} (hn : 0 < n) (hD : D ≤ n*r) :
    A ×ˢ B ⊆ ⋃ j ∈ Finset.range (n+1), diagonal Q G (j/n) := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  by_contra h
  have hn' : 0 < (n:ℝ) := by positivity
  let z := fun j : ℕ => (1-(j:ℝ)/n) • x + ((j:ℝ)/n) • y
  have hz (j : ℕ) (hj : j ≤ n) : z j ∈ A := by
    induction j with
    | zero => simpa [z] using hx
    | succ j ih =>
      have hl : ((j+1:ℕ):ℝ)/n ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hj)
      have hq : z (j+1) ∈ Q :=
        hc (ha hx) (hb hy) (sub_nonneg.mpr hl) (by positivity) (by ring)
      rcases hu _ hq with h1|h2|h3
      · exact h1
      · have hs' := hs _ (ih (by omega)) _ h2
        dsimp [z] at hs'
        rw [chord_step _ _ _ _ hn] at hs'
        exact False.elim (hs'.not_ge ((div_le_iff₀ hn').mpr
          ((hd _ (ha hx) _ (hb hy)).trans (by rwa [mul_comm]))))
      · exact False.elim (h (mem_iUnion₂.mpr ⟨j+1,Finset.mem_range.mpr (by omega),
          ha hx,hb hy,h3⟩))
  have hya : y ∈ A := by simpa [z,hn'.ne'] using hz n le_rfl
  exact (hs y hya y hy).not_ge (by simpa)

#print axioms chord_step
#print axioms chord_hits

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {ν : Measure E} [ν.IsAddHaarMeasure] {Q G A B : Set E} {t r D : ℝ}

theorem reduce_product {a b g q c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hc : 1 ≤ c)
    (hq : q ≤ a+b+g) (hr : 0 < r) (hd : r ≤ D)
    (he : r*(a*b) ≤ 3*D*(c*g*q)) :
    r * min a b ≤ 9 * c * D * g := by
  have hD := hr.trans_le hd
  have hc' : 0 < c := by linarith
  rcases le_or_gt (min a b) g with h|h
  · exact mul_le_mul (hd.trans (le_mul_of_one_le_left hD.le (by linarith))) h
      (le_min ha hb) (by positivity)
  have hq' : q ≤ 3*max a b := by
    have hx := min_add_max a b
    linarith [(min_le_max : min a b ≤ max a b)]
  have hm : 0 < max a b := (hg.trans_lt h).trans_le ((min_le_max : min a b ≤ max a b))
  apply le_of_mul_le_mul_right _ hm
  calc
    _ = r*(a*b) := by rw [mul_assoc,min_mul_max]
    _ ≤ 3*D*(c*g*q) := he
    _ ≤ 3*D*(c*g*(3*max a b)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq' (by positivity)) (by positivity)
    _ = _ := by ring

#print axioms reduce_product

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {ν : Measure E} [ν.IsAddHaarMeasure] {Q G A B : Set E} {t r D : ℝ}

/-- A convex cell with a layer of width r separating A and B. No
regularity assumption on either one of the two sets is needed. -/
theorem convex_gap (hc : Convex ℝ Q) (hd : ∀ x ∈ Q, ∀ y ∈ Q, dist x y ≤ D)
    (hQ : MeasurableSet Q) (hG : MeasurableSet G) (hf : ν Q ≠ ∞)
    (ha : A ⊆ Q) (hb : B ⊆ Q) (hg : G ⊆ Q) (hu : ∀ x ∈ Q, x ∈ A ∨ x ∈ B ∨ x ∈ G)
    (hs : ∀ x ∈ A, ∀ y ∈ B, r < dist y x) (hr : 0 ≤ r) (hD : 0 ≤ D) :
    r * min (ν.real A) (ν.real B) ≤ 9 * 2^Module.finrank ℝ E * D * ν.real G := by
  have hp : 0 ≤ 9 * 2^Module.finrank ℝ E * D * ν.real G := by positivity
  rcases eq_or_lt_of_le hr with h|h
  · simpa [← h] using hp
  rcases A.eq_empty_or_nonempty with hA|⟨x,hx⟩
  · simpa [hA,min_eq_left (measureReal_nonneg : 0 ≤ ν.real B)] using hp
  rcases B.eq_empty_or_nonempty with hB|⟨y,hy⟩
  · simpa [hB,min_eq_right (measureReal_nonneg : 0 ≤ ν.real A)] using hp
  have hl := (hs _ hx _ hy).le.trans (hd y (hb hy) x (ha hx))
  have hf' := measure_ne_top_of_subset hg hf
  refine reduce_product measureReal_nonneg measureReal_nonneg measureReal_nonneg
    (one_le_pow₀ (by norm_num)) (q:=ν.real Q) ?_ h hl ?_
  · have hsub : Q ⊆ A ∪ (B ∪ G) := hu
    have hf'' := measure_ne_top_of_subset (show A ∪ (B ∪ G) ⊆ Q from
      union_subset ha (union_subset hb hg)) hf
    rw [add_assoc]
    exact (measureReal_mono hsub hf'').trans ((measureReal_union_le _ _).trans
      (add_le_add_right (measureReal_union_le _ _) _))
  let n := ⌊D/r⌋₊ + 1
  have hn : 0 < n := by omega
  have hn' : (n:ℝ) = ⌊D/r⌋₊ + (1:ℝ) := by simp [n]
  have hL : D ≤ (n:ℝ)*r := (div_le_iff₀ h).mp (by rw [hn']; exact (Nat.lt_floor_add_one _).le)
  have hU : r*(n+1:ℝ) ≤ 3*D := by
    rw [hn']
    linarith [(le_div_iff₀ h).mp (Nat.floor_le (div_nonneg hD hr))]
  have hj := hit_bound hQ hG hf hf' n (chord_hits hc hd ha hb hu hs hr hn hL)
  exact (mul_le_mul_of_nonneg_left hj hr).trans (by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hU (by positivity))

#print axioms convex_gap

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {ν : Measure E} [ν.IsAddHaarMeasure] {Q G A B : Set E} {t r D : ℝ}

variable {Y : Type*} [MeasurableSpace Y] [MetricSpace Y]
    {μ : Measure Y} {f : E → Y} {w : Y → ℝ} {a b L : ℝ}

/-- A two-sided mass comparison restricted to the given cell. -/
def matched (μ : Measure Y) (w : Y → ℝ) (ν : Measure E) (Q : Set E) (f : E → Y)
    (a b : ℝ) : Prop :=
  ∀ S : Set Y, MeasurableSet S →
    a * ν.real (Q ∩ f ⁻¹' S) ≤ share μ w S ∧ share μ w S ≤ b * ν.real (Q ∩ f ⁻¹' S)

def conductor (b a L : ℝ) (d : ℕ) := 36 * 2^d * (b / a) * L

omit [ν.IsAddHaarMeasure] [BorelSpace E] [FiniteDimensional ℝ E] [MetricSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem matched.small (h : matched μ w ν Q f a b) (hb : 0 ≤ b)
    {S V : Set Y} (hS : MeasurableSet S) (hV : MeasurableSet V) :
    min (share μ w S) (share μ w Vᶜ) ≤
    b * min (ν.real (Q ∩ f ⁻¹' S)) (ν.real (Q ∩ f ⁻¹' Vᶜ)) := by
  rw [mul_min_of_nonneg _ _ hb]
  exact min_le_min (h S hS).2 (h Vᶜ hV.compl).2

theorem matched.cross (h : matched μ w ν Q f a b)
    (ha : 0 < a) (hb : 0 < b) (hl : 0 < L) (hD : 0 < D)
    (hc : Convex ℝ Q) (hd : ∀ x ∈ Q, ∀ y ∈ Q, dist x y ≤ D)
    (hQ : MeasurableSet Q) (hf : ν Q ≠ ∞)
    (hL : ∀ x ∈ Q, ∀ y ∈ Q, dist (f y) (f x) ≤ L * dist y x) (hm : Measurable f)
    (hr : 0 ≤ r) {S V : Set Y} (hS : MeasurableSet S) (hV : MeasurableSet V)
    (hs : thickens S V (conductor b a L (Module.finrank ℝ E)*D*r)) :
    4*r*min (share μ w S) (share μ w Vᶜ) ≤ share μ w (V \ S) := by
  let c := 9 * (2:ℝ)^Module.finrank ℝ E
  have cp : 0 < c := by unfold c; positivity
  let R := 4 * (b/a) * c * D * r
  have hR : 0 ≤ R := by unfold R; positivity
  let U := fun T : Set Y => Q ∩ f ⁻¹' T
  have hg : R * min (ν.real (U S)) (ν.real (U Vᶜ)) ≤
      c * D * ν.real (U (V \ S)) := by
    apply convex_gap hc hd hQ (hQ.inter (hm (hV.diff hS))) hf
      inter_subset_left inter_subset_left inter_subset_left _ _ hR hD.le
    · intro x hx
      by_cases h1 : f x ∈ S
      · exact .inl ⟨hx,h1⟩
      by_cases h2 : f x ∈ V
      · exact .inr (.inr ⟨hx,h2,h1⟩)
      exact .inr (.inl ⟨hx,h2⟩)
    intro x hx y hy
    by_contra! hd'
    exact hy.2 (hs _ hx.2 _ ((hL x hx.1 y hy.1).trans <| (mul_le_mul_of_nonneg_left
      hd' hl.le).trans_eq (by unfold R c conductor; ring)))
  calc
    _ ≤ 4*r*(b * min (ν.real (U S)) (ν.real (U Vᶜ))) :=
      mul_le_mul_of_nonneg_left (h.small hb.le hS hV) (by positivity)
    _ = a / (c*D) * (R * min (ν.real (U S)) (ν.real (U Vᶜ))) := by
      unfold R; field_simp
    _ ≤ a / (c*D) * (c * D * ν.real (U (V \ S))) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = a * ν.real (U (V \ S)) := by field_simp
    _ ≤ _ := (h _ (hV.diff hS)).1

#print axioms matched.small
#print axioms matched.cross

end NonLocalLib.Kernel.MassAssignment
