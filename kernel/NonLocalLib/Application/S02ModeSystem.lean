module

public import NonLocalLib.Application.S02Triads
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S02 · Differentiating the exact Fourier equations of (3.7)

For a real Fourier polynomial the term |u|²u is u³. At mode n its
coefficient is the sum over i−j+k=n without wrapping of frequencies.
Only the Galerkin equation on the retained modes is needed.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S02.Allen

open MeasureTheory Real Set Filter Topology NonLocalLib.Kernel
open scoped ComplexConjugate RealInnerProductSpace
attribute [local instance] period_pos

variable {s : Finset ℤ} {ε T : ℝ} {a : ℝ → Coeff}

def speed (s : Finset ℤ) (ε : ℝ) (b : Coeff) (n : ℤ) : ℂ :=
  -(ε^2 * (n:ℝ)^2 : ℝ) • b n + b n - reaction s b n

structure Modes (s : Finset ℤ) (T ε : ℝ) (a : ℝ → Coeff) : Prop where
  cont : ∀ n ∈ s, ContinuousOn (fun t => a t n) (Icc 0 T)
  ode : ∀ t ∈ Ioo 0 T, ∀ n ∈ s, HasDerivAt (fun r => a r n) (speed s ε (a t) n) t

theorem energy_mode (p : Modes s T ε a) {t : ℝ} (ht : t ∈ Ioo 0 T)
    {n : ℤ} (hn : n ∈ s) :
    HasDerivAt (fun r => ‖a r n‖^2)
      (-2*ε^2 * ((n:ℝ)^2*‖a t n‖^2) + 2*‖a t n‖^2 -
        2*(reaction s (a t) n * conj (a t n)).re) t := by
  have hd := HasDerivAt.norm_sq (p.ode t ht n hn)
  have re (z x : ℂ) : ⟪z,x⟫ = (x * conj z).re := by
    rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
    rfl
  unfold speed at hd
  rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    re (a t n) (reaction s (a t) n)] at hd
  convert hd using 1
  ring

theorem Modes.mass_cont (p : Modes s T ε a) :
    ContinuousOn (fun r => mass s (a r)) (Icc 0 T) :=
  continuousOn_finsetSum s fun n hn => (p.cont n hn).norm.pow 2

theorem Modes.high_cont (p : Modes s T ε a) :
    ContinuousOn (fun r => high s (a r)) (Icc 0 T) :=
  continuousOn_finsetSum s fun n hn => continuousOn_const.mul ((p.cont n hn).norm.pow 2)

theorem Modes.mass_slope (p : Modes s T ε a) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∃ v : ℝ, HasDerivAt (fun r => mass s (a r)) v t ∧
    v ≤ 2 * (mass s (a t) - mass s (a t)^2) - 2*ε^2*gradient s (a t) := by
  refine ⟨_, HasDerivAt.fun_sum (fun n hn => energy_mode p ht hn), ?_⟩
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold gradient mass
  have d := dissipation s (a t)
  unfold mass at d
  linarith only [d]

theorem Modes.mass_limit (p : Modes s T ε a) (init : mass s (a 0) ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 T) : mass s (a t) ≤ 1 := by
  apply Evolution.logistic one_pos ht.1 (fun r => mass s (a r))
    (p.mass_cont.mono (Icc_subset_Icc_right ht.2)) init
  intro r hr
  obtain ⟨v,hv,le⟩ := p.mass_slope ⟨hr.1,hr.2.trans_le ht.2⟩
  exact ⟨v,mass s (a r)^2,hv,
    le.trans (sub_le_self _ (mul_nonneg (by positivity) (gradient_nonneg ..))),
    le_of_eq (one_mul _).symm⟩

theorem Modes.high_slope (p : Modes s T ε a) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∃ v : ℝ, HasDerivAt (fun r => high s (a r)) v t ∧
    v ≤ (2 + 8748 * embed * (mass s (a t) + gradient s (a t))) * high s (a t)
      - 2 * ε^2 * fourth s (a t) := by
  refine ⟨_, HasDerivAt.fun_sum (fun n hn => (energy_mode p ht hn).const_mul (weight n)),?_⟩
  have per (n : ℤ) :
      weight n * (-2*ε^2 * ((n:ℝ)^2*‖a t n‖^2) + 2*‖a t n‖^2 -
        2*(reaction s (a t) n * conj (a t n)).re) =
      -2*ε^2 * (((n:ℝ)^2 * ‖a t n‖^2) + (n:ℝ)^8 * ‖a t n‖^2) +
      2 * (weight n * ‖a t n‖^2) - 2 * (weight n * (reaction s (a t) n * conj (a t n)).re) := by
    unfold weight
    ring
  simp only [per, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have b := mul_le_mul_of_nonneg_left (embed_bound s (a t)) (high_nonneg s (a t))
  have d := mul_nonneg (sq_nonneg ε) (gradient_nonneg s (a t))
  have e := cubic_high s (a t)
  unfold mass fourth high gradient at *
  linarith only [b,d,e]

#print axioms Modes.mass_limit
#print axioms Modes.high_slope

end NonLocalLib.Application.S02.Allen
