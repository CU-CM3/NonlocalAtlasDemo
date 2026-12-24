module

public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P7 · Picard iteration for a causal force on the whole trajectory

Du, Tao and Tian (2018), §3.3, Theorem 2. With a shared initial
prehistory, the force difference up to time s sees only values
between 0 and s. No smallness requirement on L T is needed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P7Picard
open Set MeasureTheory Function Filter
open scoped NNReal

abbrev Paths (T : ℝ) (E : Type*) [TopologicalSpace E] := C(Icc (0 : ℝ) T, E)

variable {T L : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : E} {F : Paths T E → ℝ → E} {P : Paths T E → Paths T E}

structure IntegralMap (W : E) (L : ℝ)
    (F : Paths T E → ℝ → E) (P : Paths T E → Paths T E) : Prop where
  lip : 0 ≤ L
  history : ∀ (U V : Paths T E) s, s ∈ Icc (0 : ℝ) T → ∀ R : ℝ,
    (∀ r : Icc (0 : ℝ) T, (r : ℝ) ≤ s → dist (U r) (V r) ≤ R) →
      ‖F U s - F V s‖ ≤ L*R
  integrable : ∀ U t, t ∈ Icc (0 : ℝ) T → IntervalIntegrable (F U) volume 0 t
  equation : ∀ U (t : Icc (0 : ℝ) T), P U t = (∫ s in (0 : ℝ)..(t : ℝ), F U s) + W

theorem powerEstimate (h : IntegralMap W L F P) (U V : Paths T E) (n : ℕ)
    (t : Icc (0 : ℝ) T) :
    dist ((P^[n]) U t) ((P^[n]) V t) ≤
      (L * (t : ℝ))^n / (n.factorial : ℝ) * dist U V := by
  have hL := h.lip
  induction n generalizing t with
  | zero => simpa using (ContinuousMap.dist_apply_le_dist (f := U) (g := V) t)
  | succ n ih =>
    have ht := t.property
    let A := P^[n] U
    let B := P^[n] V
    let c := L * L^n / (n.factorial : ℝ) * dist U V
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h.equation, h.equation,
      dist_add_right, dist_eq_norm, ← intervalIntegral.integral_sub
        (h.integrable A _ ht) (h.integrable B _ ht)]
    have ic : Continuous (fun s : ℝ => c*s^n) := continuous_const.mul (continuous_id.pow n)
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_
      (ic.intervalIntegrable 0 t)) ?_
    · apply Filter.Eventually.of_forall
      intro s hs
      have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans ht.2⟩
      rw [show c*s^n = L*((L*s)^n / (n.factorial : ℝ) * dist U V) by
        unfold c; rw [mul_pow]; ring]
      apply h.history A B s hs'
      intro r hr
      apply (ih r).trans
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hL r.property.1)
          (mul_le_mul_of_nonneg_left hr hL) n) (by positivity)) dist_nonneg
    · apply le_of_eq
      rw [intervalIntegral.integral_const_mul, integral_pow,
        zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_succ]
      unfold c
      rw [mul_pow, pow_succ L]
      have hf : 0 < (n.factorial : ℝ) := by positivity
      field_simp

-- claim: P7-result-1@1
/-- Equation (12) and Theorem 2. On any bounded time interval, from
a causal Lipschitz force and a continuous-path integral map, obtain a
unique solution using an iterate that contracts by (LT)^n/n!. The
construction of this map for L∞ equivalence classes and the passage
to a twice differentiable displacement are separate. -/
theorem uniqueHistory [CompleteSpace E] (hT : 0 ≤ T) (h : IntegralMap W L F P) :
    ∃! U : Paths T E, ∀ t : Icc (0 : ℝ) T,
      U t = (∫ s in (0 : ℝ)..(t : ℝ), F U s) + W := by
  have hL := h.lip
  obtain ⟨n, hn⟩ := (FloorSemiring.tendsto_pow_div_factorial_atTop (L*T)).eventually
    (gt_mem_nhds zero_lt_one) |>.exists
  let C : ℝ≥0 := ⟨(L*T)^n/(n.factorial : ℝ), by positivity⟩
  have hc : ContractingWith C (P^[n]) := by
    refine ⟨hn, LipschitzWith.of_dist_le_mul fun U V => ?_⟩
    apply (ContinuousMap.dist_le (mul_nonneg C.2 (show 0 ≤ dist U V from dist_nonneg))).mpr
    intro t
    refine (powerEstimate h U V n t).trans ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hL t.property.1)
        (mul_le_mul_of_nonneg_left t.property.2 hL) n) (by positivity)) dist_nonneg
  let U := ContractingWith.fixedPoint (P^[n]) hc
  have hu : IsFixedPt (P^[n]) U := hc.fixedPoint_isFixedPt
  have hp : P U = U := hc.fixedPoint_unique (hu.map ((Function.Commute.refl P).iterate_right n))
  refine ⟨U, fun t => ?_, fun V hv => ?_⟩
  · rw [← h.equation U t, hp]
  · have hV : IsFixedPt P V := ContinuousMap.ext fun t => (h.equation V t).trans (hv t).symm
    exact hc.fixedPoint_unique (hV.iterate n)
#print axioms uniqueHistory

end NonLocalLib.Application.P7Picard
