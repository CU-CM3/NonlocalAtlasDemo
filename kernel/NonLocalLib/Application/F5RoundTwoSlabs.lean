module

public import NonLocalLib.Application.F5
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.F5

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def flat (S : Set X) (r δ : ℝ) : Prop :=
  ∃ v : X, ‖v‖ = 1 ∧ ∀ x ∈ S, ‖x‖ ≤ r → |⟪v, x⟫| ≤ δ

theorem tilted {S : Set X} {r a δ : ℝ} {e w : X}
    (he : ‖e‖ = 1) (hw : ⟪w,e⟫ = 0) (ha : 0 < a)
    (ht : ∀ x ∈ S, ‖x‖ ≤ r → |⟪e,x⟫ / a - ⟪w,x⟫| ≤ δ) :
    flat S r (a * δ) := by
  let z := e - a • w
  have hz : 1 ≤ ‖z‖ := by
    simpa [z, inner_sub_left, real_inner_smul_left, hw, real_inner_self_eq_norm_sq, he]
      using real_inner_le_norm z e
  have hp := zero_lt_one.trans_le hz
  refine ⟨‖z‖⁻¹ • z, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖⁻¹), inv_mul_cancel₀ hp.ne']
  intro x hx hr
  have h : ⟪z,x⟫ = a * (⟪e,x⟫ / a - ⟪w,x⟫) := by
    rw [show z = e - a • w from rfl,inner_sub_left,real_inner_smul_left]
    field_simp
  rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hp)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hz)).trans ?_
  rw [h, abs_mul, abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left (ht x hx hr) ha.le

-- claim: F5-t6-3@1
/-- Theorem 6.3, the limiting-graph step for classical surfaces. A
differentiable normalized height with horizontal slope and uniform
approximation on the half-ball imply improved flatness in rotated
coordinates at some fixed smaller radius. Producing the limiting graph
and proving its regularity from minimality remain separate. -/
theorem fromTangent [CompleteSpace X] {a : ℕ → ℝ} {e w : X} {S : ℕ → Set X}
    {f : X → ℝ} (he : ‖e‖ = 1) (hw : ⟪w,e⟫ = 0) (ha : ∀ k, 0 < a k)
    (h0 : f 0 = 0) (hf : HasFDerivAt f (InnerProductSpace.toDual ℝ X w) 0)
    (hc : ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ S k, ‖x‖ ≤ 1/2 → |⟪e,x⟫ / a k - f x| ≤ ε)
    {q : ℝ} (hq : 0 < q) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∀ᶠ k in atTop, flat (S k) r (a k * (q * r)) := by
  obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.mp (hf.isLittleO.bound (half_pos hq))
  let r := min (d/2) (1/2)
  have hr : 0 < r := lt_min (half_pos hd) (by norm_num)
  have hr₁ : r ≤ 1/2 := min_le_right _ _
  have hr₂ : r < d := (min_le_left _ _).trans_lt (half_lt_self hd)
  refine ⟨r, ⟨hr, by linarith⟩, ?_⟩
  filter_upwards [hc (q/2*r) (by positivity)] with k hk
  apply tilted he hw (ha k)
  intro x hx hrx
  have hh : |f x - ⟪w,x⟫| ≤ q/2*‖x‖ := by
    simpa [h0,Real.norm_eq_abs] using hd' (y := x) (by simpa using hrx.trans_lt hr₂)
  have h := abs_sub_le (⟪e,x⟫ / a k) (f x) ⟪w,x⟫
  linarith only [h, hk x hx (hrx.trans hr₁), hh, mul_le_mul_of_nonneg_left hrx (half_pos hq).le]

#print axioms fromTangent

-- claim: F5-t6-8@1
/-- Theorem 6.8, the compactness contradiction in rescaled coordinates.
Assume any escaping choice has a further sequence whose normalized graph
converges to a horizontal-variable linear form. Prove eventual containment
in the improved half-ball slab. The compactness and Liouville arguments
and rotation of each prior scale are inputs. -/
theorem halfScale {a : ℕ → ℝ} {e : X} {S : ℕ → Set X}
    (he : ‖e‖ = 1) (ha : ∀ k, 0 < a k) (α : ℝ)
    (compact : ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      ∃ τ : ℕ → ℕ, ∃ w : X, ⟪w,e⟫ = 0 ∧
        ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ S (σ (τ k)), ‖x‖ ≤ 1/2 →
          |⟪e,x⟫ / a (σ (τ k)) - ⟪w,x⟫| ≤ ε) :
    ∀ᶠ k in atTop, flat (S k) (1/2) (a k * ((2:ℝ)^(-α) / 2)) := by
  rw [eventually_atTop]
  by_contra! h
  choose σ hσ hbad using h
  have ht : Tendsto σ atTop atTop := tendsto_atTop_mono hσ tendsto_id
  obtain ⟨τ,w,hw,hc⟩ := compact σ ht
  obtain ⟨k,hk⟩ := (hc ((2:ℝ)^(-α) / 2) (by positivity)).exists
  exact hbad (τ k) (tilted he hw (ha _) hk)

#print axioms halfScale

-- claim: F5-t9-4@1
/-- Theorem 9.4, the half-space to slab reduction. A two-sided density
bound and small volume of disagreement with a half-space force every
tested boundary point into the slab. Applying the flatness theorem and
establishing the density estimate are separate steps. -/
theorem halfspaceSlab [MeasurableSpace X] {μ : Measure X}
    {S E U : Set X} {e : X} (he : ‖e‖ = 1) (r d : ℝ)
    (inside : ∀ x ∈ S, Metric.ball x r ⊆ U)
    (hd : ∀ x ∈ S, d ≤ μ.real (Metric.ball x r ∩ E) ∧ d ≤ μ.real (Metric.ball x r \ E))
    (hfin : μ U ≠ ⊤)
    (small : μ.real {y ∈ U | ¬ (y ∈ E ↔ 0 < ⟪e,y⟫)} < d) :
    ∀ x ∈ S, |⟪e,x⟫| ≤ r := by
  intro x hx
  let M := {y ∈ U | ¬ (y ∈ E ↔ 0 < ⟪e,y⟫)}
  have hM : μ M ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono fun _ h => h.1)
  have cmp (y : X) (hy : y ∈ Metric.ball x r) : |⟪e,y⟫ - ⟪e,x⟫| < r := by
    rw [← inner_sub_right]
    apply (abs_real_inner_le_norm _ _).trans_lt
    simpa [he, Metric.mem_ball, dist_eq_norm] using hy
  rw [abs_le]
  constructor
  · by_contra! lo
    apply small.not_ge
    refine (hd x hx).1.trans (measureReal_mono ?_ hM)
    intro y hy
    refine ⟨inside x hx hy.1, fun h => ?_⟩
    linarith [(abs_lt.mp (cmp y hy.1)).2,h.mp hy.2]
  · by_contra! hi
    apply small.not_ge
    refine (hd x hx).2.trans (measureReal_mono ?_ hM)
    intro y hy
    refine ⟨inside x hx hy.1, fun h => hy.2 (h.mpr ?_)⟩
    linarith [(abs_lt.mp (cmp y hy.1)).1]

#print axioms halfspaceSlab

end NonLocalLib.Application.F5
