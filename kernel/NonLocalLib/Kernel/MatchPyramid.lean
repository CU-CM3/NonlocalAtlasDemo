module

public import NonLocalLib.Kernel.MatchInterface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weighted hierarchy on a finite cover
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S V : Set E} {d k : ℕ}
    {e : ι → Grid d ≃ₜ E} {U : ι → Set E} {i : ι}
    {a b L K r : ℝ} [Fintype ι] [Nonempty ι]

universe vChart

def Grouping (ι : Type vChart) (d : ℕ) : ℕ → Type vChart
  | 0 => PUnit
  | k+1 => ι × Address d k

instance groupingFinite (ι : Type vChart) [Fintype ι] (d : ℕ) : ∀ k, Fintype (Grouping ι d k)
  | 0 => inferInstanceAs (Fintype PUnit)
  | k+1 => inferInstanceAs (Fintype (ι × Address d k))

def up (ι : Type vChart) (d : ℕ) : ∀ k, Grouping ι d (k+1) → Grouping ι d k
  | 0,_ => PUnit.unit
  | k+1,g =>
    let z : ι × Address d (k+1) := g
    (z.1,elder z.2)

def weights (e : ι → Grid d ≃ₜ E) :
    ∀ k, Grouping ι d k → E → ℝ
  | 0,_ => (⋃ i, patch e i).indicator (fun _ => 1)
  | k+1,g =>
    let z : ι × Address d k := g
    weight e z.1 z.2

omit [MeasurableSpace E] [BorelSpace E] [Nonempty ι] in
theorem weight_first (e : ι → Grid d ≃ₜ E) (i : ι) (q : Address d 0) (x : E) :
    weight e i q x = portion (patch e) i x := by
  by_cases hx : x ∈ patch e i
  · have hc := core_sub _ (in_patch.mp hx)
    simp [weight,tile_root,hc]
  simp [weight,portion,hx]

omit [MeasurableSpace E] [BorelSpace E] [Nonempty ι] in
theorem first_split (e : ι → Grid d ≃ₜ E) (g : Grouping ι d 0) (x : E) :
    (∑ z : Grouping ι d 1 with up ι d 0 z = g, weights e 1 z x) =
      weights e 0 g x := by
  rw [Finset.sum_filter]
  have he (z : Grouping ι d 1) : up ι d 0 z = g := by
    change (PUnit.unit : PUnit) = (show PUnit from g)
    exact Subsingleton.elim _ _
  simp only [he,ite_true]
  change (∑ z : ι × Address d 0, weight e z.1 z.2 x) =
    (⋃ i, patch e i).indicator (fun _ => 1) x
  rw [Fintype.sum_prod_type]
  have hq (i : ι) : (∑ q : Address d 0, weight e i q x) = portion (patch e) i x := by
    simp_rw [weight_first]
    change (∑ _ : Unit, portion (patch e) i x) = _
    simp
  simp_rw [hq]
  by_cases hx : x ∈ ⋃ i, patch e i
  · rw [indicator_of_mem hx]; exact portion_total hx
  have hs (i : ι) : x ∉ patch e i := fun h => hx (mem_iUnion.mpr ⟨i,h⟩)
  rw [indicator_of_notMem hx]
  exact Finset.sum_eq_zero fun i _ => indicator_of_notMem (hs i) _

#print axioms weight_first
#print axioms first_split

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S V : Set E} {d k : ℕ}
    {e : ι → Grid d ≃ₜ E} {U : ι → Set E} {i : ι}
    {a b L K r : ℝ} [Fintype ι] [Nonempty ι]

omit [MeasurableSpace E] [BorelSpace E] [Nonempty ι] in
theorem level_split (e : ι → Grid d ≃ₜ E) (k : ℕ) (g : Grouping ι d k) (x : E) :
    (∑ z : Grouping ι d (k+1) with up ι d k z = g, weights e (k+1) z x) =
      weights e k g x := by
  cases k with
  | zero => exact first_split e g x
  | succ k =>
    let a := (show ι × Address d k from g).1
    let q := (show ι × Address d k from g).2
    rw [Finset.sum_filter]
    change (∑ z : ι × Address d (k+1), @ite ℝ ((z.1,elder z.2) = (a,q))
      (Classical.propDecidable _) (weight e z.1 z.2 x) 0) = weight e a q x
    rw [Fintype.sum_prod_type,Finset.sum_eq_single a]
    · have hh := descend_mass q ((e a).symm x) (portion (patch e) a x)
      rw [Finset.sum_filter] at hh
      simpa [weight,indicator] using hh
    · intro b _ hb
      simp [hb]
    simp

omit [BorelSpace E] [Nonempty ι] [IsProbabilityMeasure μ] in
theorem Windows.total_weights (h : Windows μ D e a b L) (k : ℕ) (x : E) (hx : x ∈ D) :
    (∑ i, weights e k i x) = 1 := by
  induction k with
  | zero =>
    rw [h.cover] at hx
    change (∑ _ : PUnit, (⋃ i, patch e i).indicator (fun _ => (1:ℝ)) x) = 1
    simp [hx]
  | succ k ih =>
    rw [← Finset.sum_fiberwise _ (up ι d k)]
    simp_rw [level_split]
    exact ih

omit [Nonempty ι] in
theorem level_part (e : ι → Grid d ≃ₜ E) (k : ℕ) (g : Grouping ι d k) :
    Part (weights e k g) := by
  cases k with
  | zero =>
    rw [weights]
    exact ⟨measurable_const.indicator (MeasurableSet.iUnion fun i =>
      (patch_open e i).measurableSet),fun x => indicator_nonneg (fun _ _ => zero_le_one) x,
      fun x => by by_cases hx : x ∈ ⋃ i, patch e i <;> simp [hx]⟩
  | succ k =>
    let z : ι × Address d k := g
    exact weight_part e z.1 z.2

#print axioms level_split
#print axioms Windows.total_weights
#print axioms level_part

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S V : Set E} {d k : ℕ}
    {e : ι → Grid d ≃ₜ E} {U : ι → Set E} {i : ι}
    {a b L K r : ℝ} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
theorem Windows.scale_size (h : Windows μ D e a b L) (k : ℕ) (g : Grouping ι d k) :
    min 1 ((Fintype.card ι:ℝ)⁻¹*a) * mesh k ^ d ≤ ∫ x, weights e k g x ∂μ := by
  cases k with
  | zero =>
    have ht : weights e 0 g =ᵐ[μ] (fun _ => (1:ℝ)) := by
      filter_upwards [h.fixed] with x hx
      rw [h.cover] at hx
      simp [weights,hx]
    rw [integral_congr_ae ht]
    simp [mesh]
  | succ k =>
    let z : ι × Address d k := g
    refine le_trans ?_ (h.cell_size z.1 z.2)
    have ht := mesh_pos k
    have ha := h.lower
    have hm : mesh (k+1) ≤ mesh k := by rw [mesh_succ];linarith
    exact mul_le_mul (min_le_right _ _) (pow_le_pow_left₀ (mesh_pos _).le hm _)
      (pow_nonneg (mesh_pos _).le _) (by positivity)

omit [BorelSpace E] [Nonempty ι] [IsProbabilityMeasure μ] in
theorem Windows.scale_diam (h : Windows μ D e a b L)
    (hd : ∀ x ∈ D, ∀ y ∈ D, dist x y ≤ K) (hK : 2*L ≤ K)
    (k : ℕ) (g : Grouping ι d k) (x : E) (hx : x ∈ D) (y : E) (hy : y ∈ D)
    (hx' : 0 < weights e k g x) (hy' : 0 < weights e k g y) :
    dist x y ≤ K * mesh k := by
  cases k with
  | zero => simpa [mesh] using hd x hx y hy
  | succ k =>
    let z : ι × Address d k := g
    refine (h.cell_diam z.1 z.2 x y hx' hy').trans ?_
    rw [mesh_succ]
    linarith [mul_le_mul_of_nonneg_right hK (mesh_pos k).le]

theorem Windows.scale_passage (h : Windows μ D e a b L)
    (hp : passage μ (fun _ => 1) K)
    (hK : 2*conductor b ((Fintype.card ι:ℝ)⁻¹*a) L d ≤ K)
    (k : ℕ) (g : Grouping ι d k) : passage μ (weights e k g) (K*mesh k) := by
  cases k with
  | zero =>
    have ht (T : Set E) : share μ (weights e 0 g) T = share μ (fun _ => 1) T := by
      apply integral_congr_ae
      apply ae_restrict_of_ae
      filter_upwards [h.fixed] with x hx
      rw [h.cover] at hx
      simp [weights,hx]
    rw [mesh,pow_zero,mul_one]
    intro r hr S V hS hV hsub hs
    rw [ht,ht,ht]
    exact hp r hr S V hS hV hsub hs
  | succ k =>
    let z : ι × Address d k := g
    rw [mesh_succ,← mul_div_assoc,← div_mul_eq_mul_div]
    exact h.cell_passage z.1 z.2 (by linarith)

#print axioms Windows.scale_size
#print axioms Windows.scale_diam
#print axioms Windows.scale_passage

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Metric
variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S V : Set E} {d k : ℕ}
    {e : ι → Grid d ≃ₜ E} {U : ι → Set E} {i : ι}
    {a b L K r : ℝ} [Fintype ι] [Nonempty ι]

/-- Only the cover, the reference density bounds, diameter and
connectedness enter this construction. Random samples are not used. -/
theorem Windows.hierarchy (h : Windows μ D e a b L) (hc : IsPreconnected D)
    {M : ℝ} (hm : 0 < M) (hd : ∀ x ∈ D, ∀ y ∈ D, dist x y ≤ M) :
    ∃ p > (0:ℝ), ∃ K > (0:ℝ), Nonempty (Hierarchy μ D (weights e) d p K) := by
  obtain ⟨g,hg,hg'⟩ := h.overlap
  let m := (Fintype.card ι:ℝ)
  have hm' : 0 < m := by unfold m; exact_mod_cast Fintype.card_pos
  let t := min (g/4) (1/(m+1))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have hn : m*t < 1 := by
    have hle := (le_div_iff₀ (by positivity : 0 < m+1)).mp (show t ≤ 1/(m+1) from min_le_right _ _)
    linarith
  have ho (i j : ι) (hj : (patch e i ∩ patch e j).Nonempty) :
      4*t ≤ μ.real (patch e i ∩ patch e j) :=
    (show 4*t ≤ g by linarith [show t ≤ g/4 from min_le_left _ _]).trans (hg' i j hj)
  let p := min 1 (m⁻¹*a)
  let K := max (max M (2*L)) (max (max (2*M/t) (conductor b a L d/t))
    (2*conductor b (m⁻¹*a) L d))
  have hk : max M (2*L) ≤ K := le_max_left _ _
  have hu : M ≤ K := (le_max_left _ _).trans hk
  refine ⟨p,lt_min zero_lt_one (mul_pos (by positivity) h.lower),K,hm.trans_le hu,⟨?_⟩⟩
  refine ⟨up ι d,h.fixed,?_,h.total_weights,level_part e,level_split e,h.scale_size,
    h.scale_diam (fun x hx y hy => (hd _ hx _ hy).trans hu) ((le_max_right _ _).trans hk),
    h.scale_passage (h.glue hc hm hd ht hn ho ((le_max_left _ _).trans (le_max_right _ _)))
      ((le_max_right _ _).trans (le_max_right _ _))⟩
  intro i x hx
  rw [h.cover] at hx
  simp [weights,hx]

#print axioms Windows.hierarchy

end NonLocalLib.Kernel.MassAssignment
