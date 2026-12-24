module

public import NonLocalLib.Application.M5
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Topology NonLocalLib.Kernel NonLocalLib.Kernel.TimeStep
open scoped ENNReal RealInnerProductSpace

namespace NonLocalLib.Application.M5.Accuracy

/-!
# M5 · Time error for the two semi-implicit updates

The cubic is evaluated with two old factors and one new factor.
Comparing an exact sample to the frozen cubic contributes a separate
first-order term. The remaining spatial truncation is handled by the
stencil and quadrature lemmas.
-/

variable {ι : Type*} {T τ Λ A B dx dy L : ℝ} {N : ℕ}

def atStep (τ : ℝ) (n : ℕ) := (n : ℝ)*τ

structure Path (ι : Type*) (T A : ℝ) where
  x : ℝ → ι → ℝ
  v : ℝ → ι → ℝ
  ap : 0 ≤ A
  dx : ∀ i t, t ∈ Icc 0 T →
    HasDerivWithinAt (fun s => x s i) (v t i) (Icc 0 T) t
  bound : ∀ t ∈ Icc 0 T, ∀ i, |x t i| ≤ A
  speed : ∀ t ∈ Icc 0 T, ∀ i, |v t i| ≤ A
  lip : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ i, |v t i - v s i| ≤ A * |t-s|

namespace Path

variable (w : Path ι T A)

def sample (τ : ℝ) (n : ℕ) := w.x (atStep τ n)

def rhs (τ : ℝ) (n : ℕ) (i : ι) :=
  w.v (atStep τ n) i - w.sample τ n i + (w.sample τ n i)^3

theorem inside (hτ : 0 ≤ τ) (finish : atStep τ N ≤ T) {n : ℕ} (hn : n ≤ N) :
    atStep τ n ∈ Icc 0 T :=
  ⟨mul_nonneg (by positivity) hτ, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hτ).trans finish⟩

private theorem temporal {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) (hst : s ≤ t) (i : ι) :
    |w.x t i - w.x s i| ≤ A * (t-s) ∧
    |w.x t i - w.x s i - (t-s)*w.v s i| ≤ A * (t-s)^2 := by
  have sub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs ht
  have d (r : ℝ) (hr : r ∈ Icc s t) :=
    (w.dx i r (sub hr)).mono sub
  constructor
  · rw [← Real.norm_eq_abs]
    exact norm_image_sub_le_of_norm_deriv_le_segment' d
      (fun r hr => by
        simpa only [Real.norm_eq_abs] using w.speed r (sub (Ico_subset_Icc_self hr)) i)
      t (right_mem_Icc.mpr hst)
  let y (r : ℝ) := w.x r i - r*w.v s i
  have dy (r : ℝ) (hr : r ∈ Icc s t) :
      HasDerivWithinAt y (w.v r i - w.v s i) (Icc s t) r := by
    have j : HasDerivAt (fun q => q*w.v s i) (w.v s i) r := by
      simpa using (hasDerivAt_id' r).mul_const (w.v s i)
    exact (d r hr).sub j.hasDerivWithinAt
  have b (r : ℝ) (hr : r ∈ Ico s t) : ‖w.v r i - w.v s i‖ ≤ A*(t-s) := by
    rw [Real.norm_eq_abs]
    have h := w.lip r (sub (Ico_subset_Icc_self hr)) s (sub (left_mem_Icc.mpr hst)) i
    rw [abs_of_nonneg (sub_nonneg.mpr hr.1)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (sub_le_sub hr.2.le le_rfl) w.ap)
  have e := norm_image_sub_le_of_norm_deriv_le_segment' dy b t (right_mem_Icc.mpr hst)
  unfold y at e
  rw [Real.norm_eq_abs, sub_sub_sub_comm, ← sub_mul, mul_assoc, ← sq] at e
  exact e

def defect (τ : ℝ) (D : (ι → ℝ) → ι → ℝ) (n : ℕ) (i : ι) :=
  let x := w.sample τ n i
  let y := w.sample τ (n+1) i
  let v := w.v (atStep τ n) i
  (y-x-τ*v)/τ + (w.rhs τ n i - D (w.sample τ n) i) + x^2*(y-x)

def factor (T A Λ L : ℝ) :=
  let D := (A*Real.exp (T*(Λ+1)) + A)*A
  T*(A+L+A^3)*Real.exp (T*(Λ+1+D))

def envelope (T A Λ L : ℝ) (p : ℝ × ℝ × ℝ) :=
  factor T A Λ L * (p.1 + p.2.1^2 + p.2.2^2)

theorem vanishes (T A Λ L : ℝ) :
    Tendsto (envelope T A Λ L) (𝓝 (0,0,0)) (𝓝 0) := by
  have c : Continuous (envelope T A Λ L) := by
    unfold envelope
    exact continuous_const.mul ((continuous_fst.add (continuous_snd.fst.pow 2)).add
      (continuous_snd.snd.pow 2))
  simpa [envelope] using c.tendsto ((0,0,0) : ℝ × ℝ × ℝ)

variable {S D : (ι → ℝ) → ι → ℝ}

theorem consistent (hτ : 0 < τ) (finish : atStep τ N ≤ T)
    (n : ℕ) (hn : n < N) (i : ι)
    (space : |w.rhs τ n i - D (w.sample τ n) i| ≤ L * (dx^2+dy^2)) (hl : 0 ≤ L) :
    |w.defect τ D n i| ≤ (A+L+A^3)*(τ+dx^2+dy^2) := by
  have a := inside hτ.le finish (Nat.le_of_lt hn)
  have b := inside hτ.le finish hn
  have eq : atStep τ (n+1) - atStep τ n = τ := by
    unfold atStep
    rw [Nat.cast_succ]
    ring
  have e := w.temporal a.1 b.2 (sub_nonneg.mp (hτ.le.trans_eq eq.symm)) i
  rw [eq] at e
  have g : |(w.sample τ (n+1) i - w.sample τ n i - τ*w.v (atStep τ n) i)/τ| ≤ A*τ := by
    rw [abs_div,abs_of_pos hτ,div_le_iff₀ hτ,mul_assoc,← sq]
    exact e.2
  have ap := w.ap
  have p : |(w.sample τ n i)^2*(w.sample τ (n+1) i-w.sample τ n i)| ≤ A^3*τ := by
    rw [abs_mul,abs_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (w.bound _ a i) 2)
      e.1 (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add g space)) p).trans ?_)
  linarith only [mul_nonneg hl hτ.le, mul_nonneg (by positivity : 0 ≤ A+A^3)
    (by positivity : 0 ≤ dx^2+dy^2)]

theorem estimate (hτ : 0 < τ) (finish : atStep τ N ≤ T)
    (hΛ : 0 ≤ Λ) (hl : 0 ≤ L) (growth : Growth S (τ*Λ)) (zero : ∀ i, S 0 i = 0)
    (rule : ∀ x i, S x i = x i + τ * D x i)
    (space : ∀ n < N, ∀ i,
      |w.rhs τ n i - D (w.sample τ n) i| ≤ L * (dx^2+dy^2))
    (u : ℕ → ι → ℝ) (init : u 0 = w.sample τ 0)
    (steps : ∀ n < N, Step S τ (u n) (u (n+1)) 0) :
    ∀ n ≤ N, ∀ i, |u n i - w.sample τ n i| ≤ envelope T A Λ L (τ,dx,dy) := by
  have ap := w.ap
  have start : ∀ i, |u 0 i| ≤ A := by
    rw [init]
    exact w.bound _ (inside hτ.le finish (Nat.zero_le _))
  let c := (A*Real.exp (T*(Λ+1))+A)*A
  have cp : 0 ≤ c := by unfold c; positivity
  have coef (n : ℕ) (hn : n < N) (i : ι) :
      |(u n i + w.sample τ n i)*w.sample τ (n+1) i| ≤ c := by
    have h := stable (N := n) hτ.le (by positivity) ap growth zero u start
      (fun j hj => steps j (hj.trans hn)) i
    have b : |u n i| ≤ A*Real.exp (T*(Λ+1)) := by
      refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ap)
      rw [show (n:ℝ)*(τ*Λ+τ) = atStep τ n * (Λ+1) by unfold atStep; ring]
      exact mul_le_mul_of_nonneg_right (inside hτ.le finish (Nat.le_of_lt hn)).2 (by positivity)
    rw [abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (add_le_add b (w.bound _
      (inside hτ.le finish (Nat.le_of_lt hn)) i))) (w.bound _ (inside hτ.le finish hn) i)
        (abs_nonneg _) (by positivity)
  have exactStep (n : ℕ) (_ : n < N) :
      Step S τ (w.sample τ n) (w.sample τ (n+1)) (w.defect τ D n) := by
    intro i
    rw [rule]
    unfold defect rhs
    field_simp
    ring
  intro n hn i
  have b (j : ℕ) (hj : j < n) := Nat.lt_of_lt_of_le hj hn
  have h := TimeStep.error (N := n) (R := (A+L+A^3)*(τ+dx^2+dy^2))
    hτ.le (by positivity) cp (by positivity) growth u (w.sample τ) (w.defect τ D) init
    (fun j hj => steps j (b j hj)) (fun j hj => exactStep j (b j hj))
    (fun j hj z => w.consistent hτ finish j (b j hj) z (space j (b j hj) z) hl)
    (fun j hj => coef j (b j hj)) i
  have ht := (inside hτ.le finish hn).2
  have hT := (inside hτ.le finish hn).1.trans ht
  refine h.trans ?_
  rw [show (n:ℝ)*(τ*Λ+τ+τ*c) = atStep τ n*(Λ+1+c) by unfold atStep; ring]
  have eq : envelope T A Λ L (τ,dx,dy) =
      (T*((A+L+A^3)*(τ+dx^2+dy^2)))*Real.exp (T*(Λ+1+c)) := by
    dsimp [envelope,factor,c]
    ring
  rw [eq, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right ht (by positivity))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht (by positivity)))
    (Real.exp_pos _).le (by positivity)

end Path

end NonLocalLib.Application.M5.Accuracy

end
