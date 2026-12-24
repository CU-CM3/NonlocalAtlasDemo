module

public import NonLocalLib.Application.F7Pullback
public import NonLocalLib.Application.F7Charts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F7 · A bounded fractional Sobolev extension

Successively peel off a Lipschitz cutoff in each boundary chart and
reflect its localized function. The last cutoff vanishes on the whole
frontier, so extending that piece by zero is bounded. This argument
requires compactness of the boundary only, even for exterior domains.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F7Extension
open MeasureTheory Set Metric NonLocalLib.Application.F7Charts NonLocalLib.Application.F7Cutoff
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E]
    {s p : ℝ} {ψ χ : E → ℝ} {Ω : Set E} {L K : ℝ≥0} {c : E} {r : ℝ}

private theorem product (hψ : control ψ L) (hχ : control χ K) :
    control (fun x => ψ x * χ x) (L + K) := by
  refine ⟨LipschitzWith.of_dist_le_mul (fun x y => ?_), fun x => ?_⟩
  · simp only [NNReal.coe_add, Real.dist_eq]
    rw [show ψ x * χ x - ψ y * χ y = (ψ x - ψ y)*χ x + ψ y*(χ x - χ y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hχ.2 x).1, abs_of_nonneg (hψ.2 y).1, add_mul]
    have h₁ := hψ.1.dist_le_mul x y
    have h₂ := hχ.1.dist_le_mul x y
    rw [Real.dist_eq] at h₁ h₂
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hχ.2 x).2).trans h₁)
      ((mul_le_of_le_one_left (abs_nonneg _) (hψ.2 y).2).trans h₂)
  exact ⟨mul_nonneg (hψ.2 x).1 (hχ.2 x).1,
    (mul_le_of_le_one_left (hχ.2 x).1 (hψ.2 x).2).trans (hχ.2 x).2⟩

private theorem complement (h : control χ K) : control (fun x => 1 - χ x) K := by
  refine ⟨LipschitzWith.of_dist_le_mul (fun x y => ?_), fun x => ?_⟩
  · rw [Real.dist_eq, sub_sub_sub_cancel_left, ← Real.dist_eq, dist_comm]
    exact h.1.dist_le_mul x y
  exact ⟨sub_nonneg.mpr (h.2 x).2, sub_le_self _ (h.2 x).1⟩

private theorem bump (c : E) (hr : 0 < r) :
    ∃ (χ : E → ℝ) (K : ℝ≥0), control χ K ∧
      (∀ x ∈ ball c (r/2), χ x = 1) ∧ (∀ x ∉ ball c (2*r), χ x = 0) := by
  let K : ℝ≥0 := ⟨r⁻¹, by positivity⟩
  have h : LipschitzWith K (fun x : E => 2 - dist x c / r) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hr]
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((abs_dist_sub_le y x c).trans_eq (dist_comm y x))
      (by positivity)
  refine ⟨_, K, ⟨(h.max_const 0).min_const 1, ?_⟩, ?_, ?_⟩
  · exact fun _ => ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  · intro x hx
    have h₁ : dist x c / r ≤ 1 := by rw [div_le_iff₀ hr]; linarith [mem_ball.mp hx]
    exact min_eq_right ((by linarith : 1 ≤ 2 - dist x c / r).trans (le_max_left _ _))
  intro x hx
  have h₁ : 2 ≤ dist x c / r := by
    rw [le_div_iff₀ hr]
    exact le_of_not_gt (mt mem_ball.mpr hx)
  exact (congrArg (fun a : ℝ => min a 1) (max_eq_right (by linarith :
    2 - dist x c / r ≤ 0))).trans (min_eq_left zero_le_one)

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem zero_extend (hψ : control ψ L) (hz : ∀ x ∈ frontier Ω, ψ x = 0) :
    control (Ω.indicator ψ) L := by
  have aux : ∀ x ∈ Ω, ∀ y ∉ Ω, dist (ψ x) 0 ≤ L * dist x y := by
    intro x hx y hy
    obtain ⟨z,hz',hd⟩ := crossing hx hy
    exact (hz z hz') ▸ (hψ.1.dist_le_mul x z).trans (mul_le_mul_of_nonneg_left hd L.coe_nonneg)
  refine ⟨LipschitzWith.of_dist_le_mul (fun x y => ?_), fun x => ?_⟩
  · by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]
      by_cases hy : y ∈ Ω
      · rw [indicator_of_mem hy]; exact hψ.1.dist_le_mul x y
      rw [indicator_of_notMem hy]
      exact aux x hx y hy
    rw [indicator_of_notMem hx]
    by_cases hy : y ∈ Ω
    · rw [indicator_of_mem hy, dist_comm, dist_comm x]
      exact aux y hy x hx
    rw [indicator_of_notMem hy, dist_self]
    positivity
  by_cases hx : x ∈ Ω
  · rw [indicator_of_mem hx]
    exact hψ.2 x
  simp [hx]

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The extension target, stated in terms of the p-th power of the norm. -/
def piece (μ : Measure E) (Ω : Set E) (s p : ℝ) (χ : E → ℝ) :=
  ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : E → ℝ, Measurable f →
    ∃ F : E → ℝ, Measurable F ∧ (∀ x ∈ Ω, F x = χ x * f x) ∧
      total μ F s p ≤ C * total (μ.restrict Ω) f s p

private theorem patch (hp : 1 ≤ p) (hs : 0 < s) (hs' : s < 1)
    (ho : IsOpen Ω) (d : Chart Ω c)
    (hreg : ∀ x ∈ ball c (2*r), x ∈ ball c d.R ∧ d.fold x ∈ ball c d.R)
    (hχ : control χ K) (hz : ∀ x ∉ ball c (2*r), χ x = 0) :
    piece μ Ω s p χ := by
  let D : ℝ≥0∞ := 1 + (d.factor : ℝ≥0∞) ^ Module.finrank ℝ E
  have hD : D ≠ ∞ := by unfold D; finiteness
  have hP := d.lip_fold.continuous.measurable
  have ha : ∀ᵐ x ∂μ, x ∉ d.fold ⁻¹' Ω → χ x = 0 := by
    have hG : ∀ᵐ x ∂μ, x ∉ ball c d.R ∩ d.h ⁻¹' {0} := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using d.graph_null μ
    filter_upwards [hG] with x hx
    intro h
    apply hz
    intro hb
    obtain ⟨h₁,h₂⟩ := hreg x hb
    have hn : d.h x ≠ 0 := fun he => hx ⟨h₁, he⟩
    exact h ((d.local_graph _ h₂).mpr (d.positive hn))
  refine ⟨price μ s p K * F7Pullback.price E d.factor D s p,
    ENNReal.mul_ne_top (price_finite hs hs') (F7Pullback.price_finite hD), fun f hf =>
    ⟨fun x => χ x * f (d.fold x), hχ.1.continuous.measurable.mul (hf.comp hP), ?_, ?_⟩⟩
  · intro x hx
    by_cases hb : x ∈ ball c (2*r)
    · simp only [d.fixed ((d.local_graph x (hreg x hb).1).mp hx).le]
    simp [hz x hb]
  rw [mul_assoc]
  exact (localized hp hs hs' hχ (hf.comp hP) (hP ho.measurableSet) ha).trans
    (mul_le_mul_right (F7Pullback.pullback (zero_lt_one.trans_le hp) hs hf d.lip_fold
      (d.domination μ) ho.measurableSet) _)

private theorem assemble (hp : 1 ≤ p) (hs : 0 < s) (hs' : s < 1) (ho : IsOpen Ω)
    (d : ∀ i : frontier Ω, Chart Ω i.val) (r : frontier Ω → ℝ) (hr : ∀ i, 0 < r i)
    (hreg : ∀ i, ∀ x ∈ ball i.val (2*r i),
      x ∈ ball i.val (d i).R ∧ (d i).fold x ∈ ball i.val (d i).R)
    (t : Finset (frontier Ω)) (hψ : control ψ L)
    (hcov : ∀ x ∈ frontier Ω, ψ x ≠ 0 → ∃ i ∈ t, x ∈ ball i.val (r i/2)) :
    piece μ Ω s p ψ := by
  classical
  induction t using Finset.induction_on generalizing ψ L with
  | empty =>
    have hz : ∀ x ∈ frontier Ω, ψ x = 0 := by
      intro x hx
      by_contra h
      simpa using hcov x hx h
    have he := zero_extend hψ hz
    refine ⟨price μ s p L, price_finite hs hs', fun f hf =>
      ⟨fun x => Ω.indicator ψ x * f x, he.1.continuous.measurable.mul hf,
       fun x hx => by simp only [indicator_of_mem hx], ?_⟩⟩
    exact localized hp hs hs' he hf ho.measurableSet
      (Filter.Eventually.of_forall fun _ h => indicator_of_notMem h _)
  | @insert i t _ ih =>
    obtain ⟨β,K,hβ,hone,hzero⟩ := bump i.val (hr i)
    obtain ⟨C₁,hC₁,H₁⟩ := patch (μ := μ) hp hs hs' ho (d i) (hreg i)
      (product hψ hβ) (fun x hx => by simp [hzero x hx])
    have hc : ∀ x ∈ frontier Ω, ψ x * (1 - β x) ≠ 0 →
        ∃ j ∈ t, x ∈ ball j.val (r j/2) := by
      intro x hx h
      obtain ⟨j,hj,hb⟩ := hcov x hx (left_ne_zero_of_mul h)
      rcases Finset.mem_insert.mp hj with h'|h'
      · subst j
        simp [hone x hb] at h
      exact ⟨j,h',hb⟩
    obtain ⟨C₂,hC₂,H₂⟩ := ih (product hψ (complement hβ)) hc
    refine ⟨ENNReal.ofReal ((2:ℝ)^p)*(C₁+C₂), by finiteness, ?_⟩
    intro f hf
    obtain ⟨F,mF,hF,bF⟩ := H₁ f hf
    obtain ⟨G,mG,hG,bG⟩ := H₂ f hf
    refine ⟨fun x => F x+G x, mF.add mG, ?_, ?_⟩
    · intro x hx
      simp only [hF x hx, hG x hx]
      ring
    rw [mul_assoc, add_mul]
    exact (F7Pullback.total_add (zero_lt_one.trans_le hp) mF mG).trans
      (mul_le_mul_right (add_le_add bF bG) _)

-- claim: F7-result-4@1
/-- Theorem 5.4, p. 36. A bounded Lipschitz frontier suffices for
whole-space extension, with a constant independent of the function.
The two norm powers are allowed to take the value infinity. -/
theorem extension (hp : 1 ≤ p) (hs : 0 < s) (hs' : s < 1) (hΩ : LipschitzBoundary Ω) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : E → ℝ, Measurable f →
      ∃ F : E → ℝ, Measurable F ∧ EqOn F f Ω ∧
        total μ F s p ≤ C * total (μ.restrict Ω) f s p := by
  obtain ⟨d,r,t,hr,hreg,hcov⟩ := finite_cover hΩ
  have h : control (fun _ : E => (1:ℝ)) 0 := ⟨LipschitzWith.const _, by simp⟩
  obtain ⟨C,hC,H⟩ := assemble (μ := μ) hp hs hs' hΩ.1 d r hr hreg t h (fun x hx _ => hcov x hx)
  refine ⟨C,hC,fun f hf => ?_⟩
  obtain ⟨F,mF,hF,bF⟩ := H f hf
  exact ⟨F,mF,fun x hx => by simpa using hF x hx,bF⟩

#print axioms extension

end NonLocalLib.Application.F7Extension
