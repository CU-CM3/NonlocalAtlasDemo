module

public import NonLocalLib.Application.F7
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.F7

variable {X : Type*} [MeasurableSpace X]

/-- The q-th power of the Lq norm, retaining infinite values. -/
def lpMoment (μ : Measure X) (f : X → ℝ) (q : ℝ) :=
  ∫⁻ x, (ENNReal.ofReal |f x|)^q ∂μ

theorem momentInterpolation (μ : Measure X) {f : X → ℝ}
    (hf : Measurable f) {p r t : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (ht : 0 < t) (ht' : t < 1) :
    lpMoment μ f (p*t + r*(1-t)) ≤
      lpMoment μ f p ^ t * lpMoment μ f r ^ (1-t) := by
  have hx : 0 < 1-t := by linarith
  have hc : (t⁻¹).HolderConjugate (1-t)⁻¹ := by
    rw [Real.holderConjugate_iff, inv_inv, inv_inv]
    exact ⟨(one_lt_inv₀ ht).mpr ht', by ring⟩
  let g := fun x => ENNReal.ofReal |f x|
  have hg : Measurable g := by unfold g; fun_prop
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc
    (f := fun x => (g x ^ p)^t) (g := fun x => (g x ^ r)^(1-t))
    (by fun_prop) (by fun_prop)
  simp only [Pi.mul_apply, ENNReal.rpow_rpow_inv ht.ne', ENNReal.rpow_rpow_inv hx.ne',
    one_div,inv_inv] at h
  unfold lpMoment
  simp_rw [ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hp ht.le) (mul_nonneg hr hx.le),
    ENNReal.rpow_mul]
  exact h

-- claim: F7-result-5@1
/-- Theorem 6.5 and (6.21), interpolation after the critical estimate.
For any intermediate q, simultaneous Lp and Lp* bounds by M yield the
same bound in Lq. The critical seminorm estimate itself remains an input
through hstar, with r standing for np/(n-sp). -/
theorem subcriticalEmbedding (μ : Measure X) {u : X → ℝ}
    (hu : Measurable u) {p r q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (M : ℝ≥0∞) (hbase : lpMoment μ u p ≤ M^p) (hstar : lpMoment μ u r ≤ M^r) :
    lpMoment μ u q ≤ M^q := by
  rcases hpq.eq_or_lt with h|h
  · exact h ▸ hbase
  rcases hqr.eq_or_lt with h'|h'
  · exact h'.symm ▸ hstar
  let t := (r-q)/(r-p)
  have ht : 0 < t := div_pos (by linarith) (by linarith)
  have ht' : t < 1 := (div_lt_one (by linarith : 0 < r-p)).mpr (by linarith)
  have he : q = p*t + r*(1-t) := by
    have hx : 0 < r-p := by linarith
    unfold t
    field_simp
    ring
  rw [he,ENNReal.rpow_add_of_nonneg _ _ (by nlinarith) (by nlinarith),
    ENNReal.rpow_mul,ENNReal.rpow_mul]
  exact (momentInterpolation μ hu (by linarith) (by linarith) ht ht').trans
    (mul_le_mul' (ENNReal.rpow_le_rpow hbase ht.le)
      (ENNReal.rpow_le_rpow hstar (by linarith)))

#print axioms subcriticalEmbedding

-- claim: F7-result-6@1
/-- Corollary 7.2, pp. 53-54. Keep the very same subsequence from Lp
compactness. Uniform critical control of its differences from the limit
upgrades the convergence to every p < q < p*. Here r = p*. Construction
of the Lp subsequence and the critical embedding are separate steps. -/
theorem compactnessUpgrade (μ : Measure X) {u : ℕ → X → ℝ} {v : X → ℝ}
    (hu : ∀ n, Measurable (u n)) (hv : Measurable v) (φ : ℕ → ℕ)
    {p r : ℝ} (hp : 1 ≤ p)
    (hc : Tendsto (fun n => lpMoment μ (u (φ n) - v) p) atTop (𝓝 0))
    {K : ℝ≥0∞} (hK : K ≠ ∞) (hb : ∀ n, lpMoment μ (u (φ n) - v) r ≤ K)
    {q : ℝ} (hpq : p < q) (hqr : q < r) :
    Tendsto (fun n => lpMoment μ (u (φ n) - v) q) atTop (𝓝 0) := by
  let t := (r-q)/(r-p)
  have ht : 0 < t := div_pos (by linarith) (by linarith)
  have ht' : t < 1 := (div_lt_one (by linarith : 0 < r-p)).mpr (by linarith)
  have hx : 0 ≤ 1-t := by linarith
  have he : q = p*t + r*(1-t) := by
    have hd : 0 < r-p := by linarith
    unfold t
    field_simp
    ring
  have hh := ENNReal.Tendsto.mul_const
    ((ENNReal.continuous_rpow_const (y:=t)).continuousAt.tendsto.comp hc)
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg hx hK))
  simp only [Function.comp_def, ENNReal.zero_rpow_of_pos ht, zero_mul] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => bot_le) ?_
  intro n
  rw [he]
  exact (momentInterpolation μ ((hu _).sub hv) (by linarith) (by linarith) ht ht').trans
    (mul_le_mul_right (ENNReal.rpow_le_rpow (hb n) hx) _)

#print axioms compactnessUpgrade

end NonLocalLib.Application.F7
