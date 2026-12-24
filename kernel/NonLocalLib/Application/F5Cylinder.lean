module

public import NonLocalLib.Application.F5Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

/-!
# F5 · a cylinder is minimal exactly when its base is minimal

The product perimeter is written in coordinates (x,y,h,t): the ordered
endpoints are (x,t) and (y,t+h). Their squared Euclidean distance is
‖x-y‖²+h². The displacement parametrization has Jacobian one. The
proof uses perimeter comparisons directly and localizes them from boxes
to all bounded measurable domains.
-/

namespace NonLocalLib.Application.F5Cylinder
open MeasureTheory Set Filter Topology Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Vertical
open NonLocalLib.Application.F5Marginal NonLocalLib.Application.F5Layer NonLocalLib.Application.F5Control
open scoped ENNReal Classical

variable {n : ℕ} [NeZero n] {s L : ℝ} {B E : Set (Space n)}
    {A C D G : Set (Space n × ℝ)}
local notation "R" => Space n
local notation "P" => (Space n × Space n) × ℝ × ℝ
local notation "ν" => Measure.prod (volume : Measure R) (volume : Measure R)
local notation "π" => Measure.prod ν (Measure.prod (volume : Measure ℝ) (volume : Measure ℝ))

def endsAt (z : P) := ((z.1.1,z.2.2),(z.1.2,z.2.2+z.2.1))

def directed (s : ℝ) (A C : Set (R × ℝ)) (z : P) :=
  vert n s ‖z.1.1-z.1.2‖ z.2.1 * ENNReal.ofReal (jump A C (endsAt z))

def productPerimeter (s : ℝ) (A C : Set (R × ℝ)) := ∫⁻ z, directed s A C z ∂π

def productMinimum (s : ℝ) (C : Set (R × ℝ)) :=
  ∀ A, MeasurableSet A → Bornology.IsBounded A →
    ∀ D, MeasurableSet D → (∀ p ∉ A, p ∈ D ↔ p ∈ C) →
      productPerimeter s A C ≤ productPerimeter s A D

omit [NeZero n] in
theorem directed_meas (s : ℝ) (ha : MeasurableSet A) (hc : MeasurableSet C) :
    Measurable (directed s A C) := by
  have h₁ : Measurable (fun z : P => (endsAt z).1) := by unfold endsAt; fun_prop
  have h₂ : Measurable (fun z : P => (endsAt z).2) := by unfold endsAt; fun_prop
  have hj : Measurable (fun z : P => jump A C (endsAt z)) :=
    Measurable.ite ((h₁ ha).union (h₂ ha))
      ((((bit_meas hc).comp h₁).sub ((bit_meas hc).comp h₂)).max measurable_const)
      measurable_const
  unfold directed vert
  fun_prop

omit [NeZero n] in
theorem switch (s : ℝ) (hg : MeasurableSet G) (h : A ⊆ G)
    (hc : MeasurableSet C) (hd : MeasurableSet D) (ext : ∀ p ∉ A, p ∈ D ↔ p ∈ C) :
    productPerimeter s G D + productPerimeter s A C =
      productPerimeter s G C + productPerimeter s A D := by
  unfold productPerimeter
  rw [← lintegral_add_left (directed_meas s hg hd),
    ← lintegral_add_left (directed_meas s hg hc)]
  apply lintegral_congr
  intro z
  unfold directed jump
  by_cases he : touches A (endsAt z)
  · have h' : touches G (endsAt z) := he.imp (fun h₁ => h h₁) (fun h₂ => h h₂)
    simp only [ite_eq_left he,ite_eq_left h',add_comm]
  have h₁ : bit D (endsAt z).1 = bit C (endsAt z).1 :=
    if_congr (ext _ (fun h => he (.inl h))) rfl rfl
  have h₂ : bit D (endsAt z).2 = bit C (endsAt z).2 :=
    if_congr (ext _ (fun h => he (.inr h))) rfl rfl
  rw [h₁,h₂]

omit [NeZero n] in
theorem localize (s : ℝ) (hg : MeasurableSet G) (h : A ⊆ G)
    (hc : MeasurableSet C) (hd : MeasurableSet D) (ext : ∀ p ∉ A, p ∈ D ↔ p ∈ C)
    (hi : productPerimeter s G C ≠ ∞)
    (hm : productPerimeter s G C ≤ productPerimeter s G D) :
    productPerimeter s A C ≤ productPerimeter s A D :=
  (ENNReal.add_le_add_iff_left hi).mp
    ((add_le_add hm le_rfl).trans_eq (switch s hg h hc hd ext))

omit [NeZero n] in
theorem box_eq (s : ℝ) (hb : MeasurableSet B) (L : ℝ) (hc : MeasurableSet C) :
    productPerimeter s (box B L) C = perimeterUp s B L C := by
  have hm := directed_meas s (show MeasurableSet (box B L) from hb.prod measurableSet_Ioc) hc
  rw [productPerimeter, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun p => ?_
  have h : Measurable (fun q : ℝ × ℝ => directed s (box B L) C (p,q)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ h.aemeasurable]
  refine lintegral_congr fun u => ?_
  rw [spent, ofReal_integral_eq_lintegral_ofReal (pay_int hc B L p u)
    (Eventually.of_forall (pay_nn B L C p u)),
    ← lintegral_const_mul' _ _ (show vert n s ‖p.1-p.2‖ u ≠ ∞ from ENNReal.ofReal_ne_top)]
  exact lintegral_congr fun _ => rfl

omit [NeZero n] in
theorem sufficient (he : MeasurableSet E) (h : productMinimum s (column E)) : boxMin s E := by
  intro B hb hB L hl C hc ext
  have hcol : MeasurableSet (column E) := he.prod MeasurableSet.univ
  rw [← box_eq s hb L hcol, ← box_eq s hb L hc]
  apply h _ (hb.prod measurableSet_Ioc) (hB.prod (isBounded_Ioc _ _)) _ hc
  intro p hp
  simpa [column] using ext p hp

omit [NeZero n] in
theorem enclosure (hA : Bornology.IsBounded A) :
    ∃ r : ℝ, 0 < r ∧ A ⊆ box (ball (0:R) r) (2*r) := by
  obtain ⟨a,ha⟩ := hA.subset_ball 0
  let r := max a 1
  have hr : 0 < r := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨r,hr,fun p hp => ?_⟩
  have hu : ‖p‖ < r := by
    have hx := ha hp
    rw [mem_ball,dist_zero_right] at hx
    exact hx.trans_le (le_max_left _ _)
  have hy : ‖p.2‖ < r := (norm_snd_le p).trans_lt hu
  rw [Real.norm_eq_abs,abs_lt] at hy
  refine ⟨?_,?_⟩
  · rw [mem_ball,dist_zero_right]
    exact (norm_fst_le p).trans_lt hu
  change p.2 ∈ Ioc (-(2*r)/2) (2*r/2)
  exact ⟨by linarith,by linarith⟩

-- claim: F5-t10-1@1
/-- Theorem 10.1, p. 28. In Definitions 2.1 and 2.2 use measurable
representatives of the phases. Test in every bounded measurable domain
with exact agreement on its complement. The base and the product both
count only the directed phase-to-complement interaction. -/
theorem cylinder (hs : 0 < s) (h₁ : s < 1) (he : MeasurableSet E) :
    minimizes s E ↔ productMinimum s (column E) := by
  refine ⟨?_,fun h => base hs h₁ he (sufficient he h)⟩
  intro h A _ha hA C hc ext
  obtain ⟨r,hr,hr'⟩ := enclosure hA
  let B := ball (0:R) r
  have hb : MeasurableSet B := measurableSet_ball
  have hB : Bornology.IsBounded B := isBounded_ball
  have hcol : MeasurableSet (column E) := he.prod MeasurableSet.univ
  have hg : MeasurableSet (box B (2*r)) := hb.prod measurableSet_Ioc
  have hl : 0 < 2*r := by positivity
  refine localize s hg hr' hcol hc ext ?_ ?_
  · rw [box_eq s hb _ hcol]
    refine ne_top_of_le_ne_top ?_ (between hs hl B E).2
    exact ENNReal.mul_ne_top (mass_finite n hs)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (finite hs h₁ he h hB))
  rw [box_eq s hb _ hcol,box_eq s hb _ hc]
  refine boxes hs h₁ he h B hb hB _ hl C hc fun p hp => ?_
  simpa [column] using ext p (fun h => hp (hr' h))

#print axioms cylinder

end NonLocalLib.Application.F5Cylinder
