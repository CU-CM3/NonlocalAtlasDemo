module

public import NonLocalLib.Application.H7FifthPole
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · One-step extraction of an L1 coefficient from the sampled transform
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open Real Filter Topology Set MeasureTheory
open scoped NNReal ENNReal
variable {α τ t s r p : ℝ} {x y z : ℂ} {μ : Measure ℝ}
open NonLocalLib.Application.H7Continue (b)
variable {j k m n : ℕ}
open NonLocalLib.Application.H7.OneSided
open NonLocalLib.Application.H9Continue
variable {K d θ δ R : ℝ} {q : ℂ}

def reciprocalClock (q : ℂ) := (1-q)⁻¹

def coeffTail (α τ : ℝ) (j : ℕ) (q : ℂ) :=
  reciprocalClock q * transform α τ j (reciprocalClock q)

def cellCoeff (α τ : ℝ) (j : ℕ) := ((b α j / τ^α:ℝ):ℂ)

theorem clock_disc (hq : q ∈ disc) : 0 < (reciprocalClock q).re := by
  have hn : ‖q‖ < 1 := by simpa [disc,Metric.mem_ball] using hq
  rw [reciprocalClock,Complex.inv_re]
  apply div_pos _ (Complex.normSq_pos.mpr (disc_ne_one hq))
  rw [Complex.sub_re,Complex.one_re]
  exact sub_pos.mpr (Complex.re_le_norm q |>.trans_lt hn)

theorem clock_disc_slit (hq : q ∈ disc) : reciprocalClock q ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (clock_disc hq))

theorem tail_diff (ha : 0 < α) (ha' : α < 1) (ht : 0 < τ) (j : ℕ) :
    DifferentiableOn ℂ (coeffTail α τ j) disc := by
  have hc : DifferentiableOn ℂ reciprocalClock disc :=
    ((differentiableOn_const 1).sub differentiableOn_id).inv fun _ h => disc_ne_one h
  exact hc.mul ((transform_holomorphic ha ha' ht j).comp hc (fun _ h => clock_disc_slit h))

theorem relax_identity (hs : 0 < s) :
    (relax s:ℂ)*(1-(Real.exp (-s):ℂ)) = (Real.exp (-s):ℂ) := by
  have hh : relax s*(1-Real.exp (-s)) = Real.exp (-s) := by
    have hp := Real.exp_pos s
    have hn := sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)
    rw [relax,Real.exp_neg]
    field_simp
  exact_mod_cast hh

theorem tail_step_aux {a q u v : ℂ} (h : a*(1-q) = 1) (e : v*(1-u) = u) :
    a*(1-q*u) = (1-u)*(a+v) := by
  linear_combination u*h - e

theorem tail_atom (hq : q ∈ disc) (hs : 0 < s) (j : ℕ) :
    reciprocalClock q * (atom j (reciprocalClock q) s -
      q * atom (j+1) (reciprocalClock q) s) = (cellMass j s : ℂ) := by
  have hn : reciprocalClock q + (relax s:ℂ) ≠ 0 := by
    intro e
    have hi := congrArg Complex.re e
    rw [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at hi
    linarith [clock_disc hq,relax_pos hs]
  have hh := tail_step_aux (inv_mul_cancel₀ (disc_ne_one hq)) (relax_identity hs)
  change reciprocalClock q * _ = _ * (reciprocalClock q+_) at hh
  rw [atom_value,atom_value,cellMass,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_sub,Complex.ofReal_one,pow_succ]
  field_simp
  linear_combination hh

theorem tail_step (ha : 0 < α) (ha' : α < 1) (ht : 0 < τ)
    (hq : q ∈ disc) (j : ℕ) :
    coeffTail α τ j q = cellCoeff α τ j + q * coeffTail α τ (j+1) q := by
  have hi := atom_integrable ha ha' ht j (clock_disc_slit hq)
  have hj := atom_integrable ha ha' ht (j+1) (clock_disc_slit hq)
  have he := integral_congr_ae (μ := spectrum α τ)
    ((spectrum_support α τ).mono fun _ hs => tail_atom hq hs j)
  rw [integral_const_mul,integral_sub hi (hj.const_mul q),integral_const_mul,
    integral_complex_ofReal,exact_moment ha ha' ht] at he
  unfold coeffTail transform cellCoeff
  linear_combination he

#print axioms tail_step

end NonLocalLib.Application.H7.Fifth
