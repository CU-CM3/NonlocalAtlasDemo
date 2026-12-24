module

public import NonLocalLib.Application.S02AllenSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S02 · Comparison for the time-dependent Fourier systems

Write the ordinary differential equations in the real Hilbert space
of trigonometric polynomials by testing with all retained polynomials.
The cubic is integrated on the circle, without sampling on a grid.
-/

@[expose] public section
noncomputable section

open Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open NonLocalLib.Kernel.Symbol

namespace NonLocalLib.Application.S02.Allen

attribute [local instance] period_pos

local notation "μ" => (AddCircle.haarAddCircle (T := 2 * π))

variable {s : Finset ℤ} {T ε δ : ℝ} {ρ : ℝ → ℝ} {m : ℤ → ℝ}

/-- A classical in time Fourier Galerkin solution. The multipliers
m describe the positive operator. The testing identity implements
orthogonal projection of the pointwise cubic. -/
structure System (s : Finset ℤ) (T ε : ℝ) (m : ℤ → ℝ) (a : ℝ → Coeff) : Prop where
  cont : ∀ n ∈ s, ContinuousOn (fun t => a t n) (Icc 0 T)
  real : ∀ t ∈ Icc 0 T, ∀ x, (polynomial s (a t) x).im = 0
  ode : ∀ t ∈ Ioo 0 T, ∃ v : Periodic,
    HasDerivAt (fun r => load s (a r)) v t ∧
      ∀ c : Coeff, ⟪v,load s c⟫ =
        -ε^2 * ⟪diag s m (a t),load s c⟫ + ⟪load s (a t),load s c⟫ - cubic s (a t) c

variable {a b : ℝ → Coeff}

theorem System.load_cont (p : System s T ε m a) :
    ContinuousOn (fun t => load s (a t)) (Icc 0 T) :=
  continuousOn_finsetSum s fun n hn => (p.cont n hn).smul continuousOn_const

theorem System.diag_cont (p : System s T ε m a) (q : ℤ → ℝ) :
    ContinuousOn (fun t => diag s q (a t)) (Icc 0 T) :=
  continuousOn_finsetSum s fun n hn => (continuousOn_const.mul (p.cont n hn)).smul continuousOn_const

def cost (s : Finset ℤ) (ε : ℝ) (b : ℝ → Coeff) (t : ℝ) :=
  ε^2 / 12 * ‖diag s biharmonic (b t)‖

theorem energy (h : Normalized ρ) (hm : AntitoneOn ρ (Ioc (0:ℝ) 1)) (hd : 0 < δ)
    (p : System s T ε (symbol ρ δ) a) (q : System s T ε lap b) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∃ v : ℝ, HasDerivAt (fun r => ‖load s (a r) - load s (b r)‖ ^ 2) v t ∧
      v ≤ 2 * ‖load s (a t) - load s (b t)‖ ^ 2 +
        2 * δ^2 * cost s ε b t * ‖load s (a t) - load s (b t)‖ := by
  obtain ⟨u, du, eu⟩ := p.ode t ht
  obtain ⟨v, dv, ev⟩ := q.ode t ht
  have D : HasDerivAt (fun r => load s (a r) - load s (b r)) (u-v) t := du.sub dv
  refine ⟨_, HasDerivAt.norm_sq D,?_⟩
  let c := a t - b t
  let w := load s c
  have hw : w = load s (a t) - load s (b t) := load_sub ..
  have hh : 0 ≤ ⟪diag s (symbol ρ δ) (a t), w⟫ -
      ⟪diag s (symbol ρ δ) (b t), w⟫ := by
    rw [← inner_sub_left, ← diag_sub]
    exact dissipative s c _ (symbol_pos h hm hd)
  have hl : ⟪diag s lap (b t),w⟫ - ⟪diag s (symbol ρ δ) (b t), w⟫ ≤
      δ^2 / 12 * ‖diag s biharmonic (b t)‖ * ‖w‖ := by
    rw [← inner_sub_left]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (residual s (b t) h hd) (norm_nonneg _))
  have h0 : ⟪load s (a t), w⟫ - ⟪load s (b t), w⟫ = ‖w‖^2 := by
    rw [← inner_sub_left, ← hw, real_inner_self_eq_norm_sq]
  rw [← hw, real_inner_comm, inner_sub_left]
  change 2 * (⟪u,load s c⟫ - ⟪v,load s c⟫) ≤ _
  rw [eu c, ev c]
  have hc : 0 ≤ cubic s (a t) c - cubic s (b t) c := monotone_cube ..
  unfold cost
  dsimp only [w] at hh hl h0 ⊢
  linarith only [mul_nonneg (sq_nonneg ε) hh,
    mul_le_mul_of_nonneg_left hl (sq_nonneg ε), h0, hc]

#print axioms energy

/-- The norm of the twice-differentiated local operator is integrated
in time. No pointwise in time upper bound uniform in the cutoff is used. -/
theorem compare (h : Normalized ρ) (hm : AntitoneOn ρ (Ioc (0:ℝ) 1)) (hd : 0 < δ)
    (hT : 0 < T) (p : System s T ε (symbol ρ δ) a) (q : System s T ε lap b)
    (eq : load s (a 0) = load s (b 0)) {K : ℝ}
    (hK : (∫ t in (0:ℝ)..T, ‖diag s biharmonic (b t)‖) ≤ K) :
    ‖load s (a T) - load s (b T)‖ ≤ exp ((2*T + ε^2/12*K)/2) * δ^2 := by
  let A := fun t => ∫ y in (0:ℝ)..t, cost s ε b y
  have cont : ContinuousOn (cost s ε b) (Icc 0 T) :=
    continuousOn_const.mul (q.diag_cont biharmonic).norm
  have prim : ContinuousOn A (Icc 0 T) := by
    have hI : IntegrableOn (cost s ε b) (uIcc 0 T) := by
      rw [uIcc_of_le hT.le]
      exact cont.integrableOn_Icc
    simpa only [A,uIcc_of_le hT.le] using intervalIntegral.continuousOn_primitive_interval hI
  have hA : A T ≤ ε^2/12*K := by
    unfold A cost
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hK (by positivity)
  have hin : ‖load s (a 0) - load s (b 0)‖ = 0 := by rw [eq,sub_self,norm_zero]
  rw [show 2 * T = 2 * 1 * T by ring]
  refine secondOrder hT.le zero_le_one
    (fun t => ‖load s (a t) - load s (b t)‖) A
    ((p.load_cont.sub q.load_cont).norm.pow 2) prim hin (by simp [A]) hA ?_
  intro t ht
  obtain ⟨v,hv,bound⟩ := energy h hm hd p q ht
  have I : IntervalIntegrable (cost s ε b) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1.le]
    exact cont.mono (Icc_subset_Icc_right ht.2.le)
  have J := Icc_mem_nhds ht.1 ht.2
  have hI : IntegrableOn (cost s ε b) (Icc 0 T) volume := cont.integrableOn_Icc
  refine ⟨v,cost s ε b t,hv, intervalIntegral.integral_hasDerivAt_right I
    ⟨_, J, hI.aestronglyMeasurable⟩
    (cont.continuousAt J), by unfold cost; positivity, ?_⟩
  simpa only [mul_one] using bound

#print axioms compare

-- claim: S02-theorem-5@1
/-- Theorem 5 with the explicitly recorded time integral bound on
the local solution. There is a common constant for every finite
Galerkin space and every positive horizon. Along any joint path, the
second part transfers convergence of the local discretization. The
period factor converts the Haar probability norm to the physical norm. -/
theorem allenLimit (h : Normalized ρ) (hm : AntitoneOn ρ (Ioc (0:ℝ) 1))
    (hT : 0 < T) (ε K : ℝ) :
    (∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ), 0 < δ → ∀ (s : Finset ℤ) (a b : ℝ → Coeff),
      System s T ε (symbol ρ δ) a → System s T ε lap b →
      load s (a 0) = load s (b 0) →
      (∫ t in (0:ℝ)..T, ‖diag s biharmonic (b t)‖) ≤ K →
      physicalNorm (load s (a T) - load s (b T)) ≤ C * δ^2) ∧
    (∀ (δ : ℕ → ℝ), (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ (s : ℕ → Finset ℤ) (a b : ℕ → ℝ → Coeff) (u : Periodic),
      (∀ n, System (s n) T ε (symbol ρ (δ n)) (a n)) →
      (∀ n, System (s n) T ε lap (b n)) →
      (∀ n, load (s n) (a n 0) = load (s n) (b n 0)) →
      (∀ n, (∫ t in (0:ℝ)..T, ‖diag (s n) biharmonic (b n t)‖) ≤ K) →
      Tendsto (fun n => load (s n) (b n T)) atTop (𝓝 u) →
      Tendsto (fun n => load (s n) (a n T)) atTop (𝓝 u)) := by
  let C := exp ((2*T + ε^2/12*K)/2)
  constructor
  · refine ⟨√(2 * π) * C, mul_pos (by positivity) (exp_pos _), ?_⟩
    intro δ hd s a b p q eq hk
    rw [physicalNorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (compare h hm hd hT p q eq hk) (by positivity)
  intro δ hd lim s a b u p q eq hk loc
  have bound : Tendsto (fun n => C * δ n ^ 2) atTop (𝓝 0) := by
    simpa using (lim.pow 2).const_mul C
  have diff : Tendsto (fun n => load (s n) (a n T) - load (s n) (b n T))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      compare h hm (hd n) hT (p n) (q n) (eq n) (hk n)) bound
  simpa only [sub_add_cancel,zero_add] using diff.add loc

#print axioms allenLimit

end NonLocalLib.Application.S02.Allen
