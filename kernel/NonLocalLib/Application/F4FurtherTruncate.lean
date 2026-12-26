module

public import NonLocalLib.Application.F4FurtherDistribution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, tail-admissible viscosity data

Explicit convergence at every patched test prevents a default value
for divergent integrals. The class includes every bounded datum and
also admits unbounded measurable exterior values. Upper truncation of
a nonnegative supersolution suffices for every fixed level estimate.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


open NonLocalLib.Kernel NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {a b σ s C T r t A : ℝ} {u v q : Space n → ℝ} {x : Space n} {Ω : Set (Space n)}

/-- Viscosity inequality with well-defined integrals, in an arbitrary open region. -/
structure Lower (a b σ C : ℝ) (u : X → ℝ) (Ω : Set X) : Prop where
  meas : Measurable u
  lsc : ∀ x ∈ Ω, LowerSemicontinuousAt u x
  tests : ∀ x ∈ Ω, ∀ r > (0:ℝ), closedBall x r ⊆ Ω → ∀ q : X → ℝ,
    ContDiffOn ℝ 2 q (closedBall x r) → q x = u x →
    (∀ y, dist y x < r → y ≠ x → q y < u y) →
      Integrable (integrand a b σ (patch u q x r) x) ∧
      extremal a b σ (patch u q x r) x ≤ C

theorem lower_of_bounded [NeZero n] (hs : 0 < σ) (hs' : σ < 2) (hu : Datum u)
    (hl : ∀ x ∈ Ω, LowerSemicontinuousAt u x)
    (h : LowerTests (extremal a b σ) u (fun _ => C) Ω) :
    Lower a b σ C u Ω := by
  refine ⟨hu.meas,hl,?_⟩
  intro x hx r hr hd q hq he ht
  exact ⟨integrable_lower hs hs' (patch_data hu hq) (patch_smooth hq hr u) _ _,
    h x hx r hr hd q hq he ht⟩

theorem mix_mono (ha : 0 < a) (hb : 0 < b) : Monotone (mix a b) := by
  intro x y h
  unfold mix
  exact sub_le_sub (mul_le_mul_of_nonneg_left (max_le_max h le_rfl) ha.le)
    (mul_le_mul_of_nonneg_left (max_le_max (neg_le_neg h) le_rfl) hb.le)

theorem extremal_mono (ha : 0 < a) (hb : 0 < b) (hσ : σ < 2)
    (h : Integrable (integrand a b σ u x)) (h' : Integrable (integrand a b σ v x))
    (he : u x = v x) (hle : ∀ z, u z ≤ v z) :
    extremal a b σ u x ≤ extremal a b σ v x := by
  refine mul_le_mul_of_nonneg_left (integral_mono h h' fun z => ?_) (by linarith)
  rw [integrand,integrand,delta_eq,delta_eq,he]
  exact mul_le_mul_of_nonneg_left (mix_mono ha hb (sub_le_sub (add_le_add (hle _) (hle _)) le_rfl))
    (weight_nonneg _ _)

def cut (T : ℝ) (u : X → ℝ) (z : X) := min (u z) T

theorem cut_data (hu : Measurable u) (hn : ∀ z, 0 ≤ u z) (hT : 0 < T) :
    Datum (cut T u) := by
  refine ⟨hu.min measurable_const,T,hT,?_⟩
  intro z
  exact (abs_of_nonneg (le_min (hn z) hT.le)).trans_le (min_le_right _ _)

theorem Lower.cap [NeZero n] (h : Lower a b σ C u (ball (0:X) r))
    (hn : ∀ z, 0 ≤ u z) (ha : 0 < a) (hab : a ≤ b)
    (hσ : 0 < σ) (hσ' : σ < 2) (hC : 0 ≤ C) (hT : 0 < T) :
    Supersolution a b σ C r (cut T u) := by
  have hd := cut_data h.meas hn hT
  have hb := ha.trans_le hab
  refine ⟨hd,fun z => le_min (hn _) hT.le,?_,?_⟩
  · intro z hz w hw
    have hh : w < min (u z) T := hw
    filter_upwards [h.lsc z hz _ (lt_min_iff.mp hh).1] with y hy
    exact lt_min hy (lt_min_iff.mp hh).2
  intro x hx δ hδ hball q hq he ht
  have hi := integrable_lower hσ hσ' (patch_data hd hq) (patch_smooth hq hδ _) a b
  by_cases he' : u x ≤ T
  · have heq : q x = u x := he.trans (min_eq_left he')
    have hu := h.tests _ hx _ hδ hball _ hq heq (fun y hy hne =>
      (ht y hy hne).trans_le (min_le_left _ _))
    refine (extremal_mono ha hb hσ' hi hu.1 ?_ ?_).trans hu.2
    · simp [patch,hδ]
    intro z
    unfold patch cut
    split
    · exact le_rfl
    exact min_le_left _ _
  have hT' : q x = T := he.trans (min_eq_right (le_of_not_ge he'))
  have hbnd (z : X) : patch (cut T u) q x δ z ≤ T := by
    unfold patch
    split
    next hz =>
      by_cases hz' : z = x
      · exact hz' ▸ hT'.le
      exact (ht _ hz hz').le.trans (min_le_right _ _)
    exact min_le_right _ _
  have hp : patch (cut T u) q x δ x = T := by simp [patch,hδ,hT']
  refine le_trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hσ'.le)
    (integral_nonpos (fun z => ?_))) hC
  rw [integrand,delta_eq,hp]
  apply mul_nonpos_of_nonneg_of_nonpos (weight_nonneg _ _)
  refine (mix_mono ha hb (show patch (cut T u) q x δ (x+z) +
    patch (cut T u) q x δ (x-z) - 2*T ≤ 0 by linarith [hbnd (x+z),hbnd (x-z)])).trans ?_
  simp [mix]

#print axioms Lower.cap

theorem cut_tail (u : X → ℝ) (r : ℝ) (ht : 0 < t) :
    Pucci.tail (cut (2*t) u) r t = Pucci.tail u r t := by
  unfold Pucci.tail
  congr 1
  ext z
  simp [Pucci.level,cut,lt_min_iff,show t < 2*t by linarith]

-- claim: F4-t10-3@1
/-- Theorem 10.3 with no global bound on u. The lower tests need
well-defined finite integrals, as in Definition 2.2. -/
theorem unit_distribution (n : ℕ) [NeZero n] (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s) :
    ∃ K > (0:ℝ), ∃ ε > (0:ℝ), ∀ σ ∈ Ico s 2, ∀ u : Space n → ℝ,
      (∀ z, 0 ≤ u z) → Lower a b σ 1 u (ball 0 2) → u 0 ≤ 1 →
      ∀ t : ℝ, 0 < t → Pucci.tail u 1 t ≤ K*t^(-ε) := by
  obtain ⟨K,hK,ε,hε,h⟩ := unit_weak_harnack n ha hab hs
  refine ⟨K,hK,ε,hε,?_⟩
  intro σ hσ u hn hu h0 t ht
  have hv := hu.cap hn ha hab (hs.trans_le hσ.1) hσ.2 zero_le_one
    (by positivity : 0 < 2*t)
  rw [← cut_tail u _ ht]
  exact h σ hσ 1 le_rfl _ hv ((min_le_left _ _).trans h0) _ ht

-- claim: F4-t10-4@1
/-- Theorem 10.4 with no global bound on u. The two constants are
chosen before the order, radius, source and supersolution. -/
theorem scaled_distribution (n : ℕ) [NeZero n] (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s) :
    ∃ K > (0:ℝ), ∃ ε > (0:ℝ), ∀ σ ∈ Ico s 2, ∀ r > (0:ℝ), ∀ C : ℝ, 0 ≤ C →
      ∀ u : Space n → ℝ, (∀ z, 0 ≤ u z) → Lower a b σ C u (ball 0 (2*r)) →
      ∀ t : ℝ, 0 < t → Pucci.tail u r t ≤ K*r^n*(u 0 + C*r^σ)^ε*t^(-ε) := by
  obtain ⟨K,hK,ε,hε,h⟩ := weak_harnack n ha hab hs
  refine ⟨K,hK,ε,hε,?_⟩
  intro σ hσ r hr C hC u hn hu t ht
  have hv := hu.cap hn ha hab (hs.trans_le hσ.1) hσ.2 hC (by positivity : 0 < 2*t)
  rw [← cut_tail u _ ht]
  refine (h σ hσ r hr C hC _ hv _ ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ?_ ?_ hε.le) (by positivity)) (by positivity))
  · exact add_nonneg (hv.nonneg _) (by positivity)
  exact add_le_add (min_le_left _ _) le_rfl

#print axioms unit_distribution
#print axioms scaled_distribution

end NonLocalLib.Application.F4.Weak
