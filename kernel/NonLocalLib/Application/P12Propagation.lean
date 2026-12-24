module

public import NonLocalLib.Application.P12Time
public import NonLocalLib.Application.P12Theta
import Mathlib.Tactic.Module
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
open Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace NonLocalLib.Application.P12.Cohesion

/-!
# P12 · Error propagation for sampled bond forces

Compare at cell centers in the uniform norm. This avoids applying an L²
stability estimate for the continuous force directly to point samples.
Spatial Hölder control then recovers a bound for the reconstruction.
-/

variable {d : ℕ} {k : Law d} {T γ : ℝ} {N : ℕ} {τ h α β : ℝ}

/-- The displacement and velocity paths with uniform spatial Hölder
and time derivative bounds. The exact equation is imposed at the
sampling points below. -/
structure Reference (k : Law d) (T γ : ℝ) where
  x : ℝ → Space d → Space d
  v : ℝ → Space d → Space d
  a : ℝ → Space d → Space d
  j : ℝ → Space d → Space d
  mx : ∀ t ∈ Icc 0 T, Measurable (x t)
  mv : ∀ t ∈ Icc 0 T, Measurable (v t)
  dx : ∀ z t, t ∈ Icc 0 T →
    HasDerivWithinAt (fun r => x r z) (v t z) (Icc 0 T) t
  dv : ∀ z t, t ∈ Icc 0 T →
    HasDerivWithinAt (fun r => v r z) (a t z) (Icc 0 T) t
  da : ∀ z t, t ∈ Icc 0 T →
    HasDerivWithinAt (fun r => a r z) (j t z) (Icc 0 T) t
  γpos : 0 < γ
  H : ℝ
  pos : 0 ≤ H
  space : ∀ t ∈ Icc 0 T, ∀ y z,
    ‖x t y - x t z‖ + ‖v t y - v t z‖ ≤ H * ‖y-z‖ ^ γ
  M : ℝ
  mpos : 0 ≤ M
  time : ∀ t ∈ Icc 0 T, ∀ z, ‖a t z‖ ≤ M ∧ ‖j t z‖ ≤ M
  L : ℝ
  lpos : 0 ≤ L
  lip : ∀ r s, |k.D r - k.D s| ≤ L*|r-s|
  moment : Integrable (fun ξ => invRoot ξ ^ 2) k.μ

def time (τ : ℝ) (n : ℕ) := (n : ℝ)*τ

/-- Two weights cover both the velocity-first rule (1,0) and the
θ rule (θ,θ). U,V are the piecewise reconstructions. -/
structure Scheme (w : Reference k T γ) (N : ℕ) (τ h α β : ℝ) where
  τpos : 0 ≤ τ
  step : τ ≤ T
  endTime : time τ N ≤ T
  mesh : 0 ≤ h
  node : Space d → Space d
  near : ∀ z, ‖node z - z‖ ≤ h
  U : ℕ → Space d → Space d
  V : ℕ → Space d → Space d
  mU : ∀ n ≤ N, Measurable (U n)
  mV : ∀ n ≤ N, Measurable (V n)
  bounded : ∀ n ≤ N, ∃ B : ℝ, ∀ z, ‖U n z - w.x (time τ n) (node z)‖ +
    ‖V n z - w.v (time τ n) (node z)‖ ≤ B
  load : ℕ → Space d → Space d
  law : ∀ n ≤ N, ∀ z, w.a (time τ n) (node z) =
    k.force (w.x (time τ n)) (node z) + load n (node z)
  iu : ∀ z, U 0 z = w.x (time τ 0) (node z)
  iv : ∀ z, V 0 z = w.v (time τ 0) (node z)
  move : ∀ n < N, ∀ z, U (n+1) z - U n z = τ • weighted α (V n z) (V (n+1) z)
  kick : ∀ n < N, ∀ z, V (n+1) z - V n z = τ • weighted β
    (k.force (U n) (node z) + load n (node z))
    (k.force (U (n+1)) (node z) + load (n+1) (node z))

namespace Scheme

variable {w : Reference k T γ} (S : Scheme w N τ h α β)

def ex (n : ℕ) (z : Space d) := ‖S.U n z - w.x (time τ n) (S.node z)‖
def ev (n : ℕ) (z : Space d) := ‖S.V n z - w.v (time τ n) (S.node z)‖
def total (n : ℕ) := ⨆ z, S.ex n z + S.ev n z

include S in
theorem inside {n : ℕ} (hn : n ≤ N) : time τ n ∈ Icc 0 T := by
  exact ⟨mul_nonneg (by positivity) S.τpos, (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hn) S.τpos).trans S.endTime⟩

theorem point {n : ℕ} (hn : n ≤ N) (z : Space d) :
    S.ex n z + S.ev n z ≤ S.total n := by
  obtain ⟨B,hb⟩ := S.bounded n hn
  apply le_ciSup (f := fun z => S.ex n z + S.ev n z) _ z
  exact ⟨B, by rintro _ ⟨q,rfl⟩; exact hb q⟩

theorem nonneg {n : ℕ} (hn : n ≤ N) : 0 ≤ S.total n :=
  (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (S.point hn 0)

theorem init : S.total 0 = 0 := by
  simp [total, ex, ev, S.iu, S.iv]

theorem reconstruct {n : ℕ} (hn : n ≤ N) (z : Space d) :
    ‖S.U n z - w.x (time τ n) z‖ + ‖S.V n z - w.v (time τ n) z‖ ≤
      S.total n + w.H * h ^ γ := by
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (S.U n z) (w.x (time τ n) (S.node z))
    (w.x (time τ n) z)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (S.V n z) (w.v (time τ n) (S.node z))
    (w.v (time τ n) z)
  have h₃ := (w.space _ (S.inside hn) (S.node z) z).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (S.near z) w.γpos.le) w.pos)
  have b := S.point hn z
  unfold ex ev at b
  linarith only [h₁,h₂,h₃,b]

def acc (n : ℕ) (z : Space d) := k.force (S.U n) (S.node z) + S.load n (S.node z)

theorem force_error {n : ℕ} (hn : n ≤ N) (z : Space d) :
    ‖S.acc n z - w.a (time τ n) (S.node z)‖ ≤
      k.stability w.L * (S.total n + w.H * h ^ γ) := by
  rw [acc, S.law n hn z, add_sub_add_right_eq_sub]
  apply k.changeForce w.moment w.lpos w.lip (S.mU n hn) (w.mx _ (S.inside hn)) _ (S.node z)
  exact fun y => (le_add_of_nonneg_right (norm_nonneg _)).trans (S.reconstruct hn y)

/-- Residual bound for exact paths at both endpoints of every step. -/
def Local (R : ℝ) : Prop :=
  ∀ n < N, ∀ z : Space d,
    ‖residual α (fun t => w.x t (S.node z)) (fun t => w.v t (S.node z))
      (time τ n) (time τ (n+1))‖ ≤ τ*R ∧
    ‖residual β (fun t => w.v t (S.node z)) (fun t => w.a t (S.node z))
      (time τ n) (time τ (n+1))‖ ≤ τ*R

private theorem time_step (n : ℕ) : time τ (n+1) - time τ n = τ := by
  unfold time
  rw [Nat.cast_succ]
  ring

theorem local_first (ha : α ∈ Icc (0 : ℝ) 1) (hb : β ∈ Icc (0 : ℝ) 1) :
    S.Local (w.M*τ) := by
  intro n hn z
  have hs := (S.inside (Nat.le_of_lt hn)).1
  have ht := (S.inside hn).2
  have hst := sub_nonneg.mp ((S.τpos).trans_eq (time_step n).symm)
  have e : w.M * (time τ (n+1) - time τ n)^2 = τ * (w.M*τ) := by rw [time_step]; ring
  refine ⟨(firstOrder hs ht hst (w.dx _) (w.dv _) w.mpos
    (fun r hr => (w.time r hr _).1) ha).trans_eq e, ?_⟩
  exact (firstOrder hs ht hst (w.dv _) (w.da _) w.mpos
    (fun r hr => (w.time r hr _).2) hb).trans_eq e

/-- Uniform third derivatives of both components. -/
structure Third (w : Reference k T γ) where
  r : ℝ → Space d → Space d
  dj : ∀ z t, t ∈ Icc 0 T →
    HasDerivWithinAt (fun q => w.j q z) (r t z) (Icc 0 T) t
  M : ℝ
  pos : 0 ≤ M
  bound : ∀ t ∈ Icc 0 T, ∀ z, ‖w.j t z‖ ≤ M ∧ ‖r t z‖ ≤ M

theorem local_trapezoid (Q : Third w) (S : Scheme w N τ h (1/2) (1/2)) :
    S.Local (Q.M*τ^2) := by
  intro n hn z
  have hs := (S.inside (Nat.le_of_lt hn)).1
  have ht := (S.inside hn).2
  have hst := sub_nonneg.mp ((S.τpos).trans_eq (time_step n).symm)
  have e : Q.M * (time τ (n+1) - time τ n)^3 = τ * (Q.M*τ^2) := by rw [time_step]; ring
  refine ⟨(trapezoid hs ht hst (w.dx _) (w.dv _) (w.da _) Q.pos
    (fun r hr => (Q.bound r hr _).1)).trans_eq e, ?_⟩
  exact (trapezoid hs ht hst (w.dv _) (w.da _) (Q.dj _) Q.pos
    (fun r hr => (Q.bound r hr _).2)).trans_eq e

/-- A step in one component, with the two forcing errors separate. -/
private theorem difference {θ R A B s t : ℝ} (ht : t-s = τ) (hτ : 0 ≤ τ)
    (hθ : θ ∈ Icc (0 : ℝ) 1) {x v : ℝ → Space d} {u y a b : Space d}
    (move : y-u = τ • weighted θ a b)
    (ha : ‖a-v s‖ ≤ A) (hb : ‖b-v t‖ ≤ B)
    (defect : ‖residual θ x v s t‖ ≤ τ*R) :
    ‖y-x t‖ ≤ ‖u-x s‖ + τ*((1-θ)*A + θ*B + R) := by
  have e : y-x t = (u-x s) + τ • weighted θ (a-v s) (b-v t) - residual θ x v s t := by
    rw [residual, ht, show y = u + τ • weighted θ a b by rw [← move, add_comm, sub_add_cancel]]
    unfold weighted
    module
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) defect).trans ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]
  have hw : ‖weighted θ (a-v s) (b-v t)‖ ≤ (1-θ)*A + θ*B := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hθ.2), abs_of_nonneg hθ.1]
    exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ.2))
      (mul_le_mul_of_nonneg_left hb hθ.1)
  linarith only [mul_le_mul_of_nonneg_left hw hτ]

private theorem movement {n : ℕ} {R : ℝ} (hn : n < N) (z : Space d)
    (ha : α ∈ Icc (0 : ℝ) 1) (loc : S.Local R) :
    S.ex (n+1) z ≤ S.ex n z + τ*((1-α)*S.ev n z + α*S.ev (n+1) z + R) :=
  difference (x := fun t => w.x t (S.node z)) (v := fun t => w.v t (S.node z))
    (R := R) (A := S.ev n z) (B := S.ev (n+1) z)
    (u := S.U n z) (y := S.U (n+1) z) (a := S.V n z) (b := S.V (n+1) z)
    (time_step (τ := τ) n) S.τpos ha (S.move n hn z) le_rfl le_rfl (loc n hn z).1

private theorem acceleration {n : ℕ} {R : ℝ} (hn : n < N) (z : Space d)
    (hb : β ∈ Icc (0 : ℝ) 1) (loc : S.Local R) :
    S.ev (n+1) z ≤ S.ev n z + τ*((1-β)*(k.stability w.L * (S.total n + w.H * h ^ γ)) +
      β*(k.stability w.L * (S.total (n+1) + w.H * h ^ γ)) + R) :=
  difference (x := fun t => w.v t (S.node z)) (v := fun t => w.a t (S.node z))
    (R := R) (u := S.V n z) (y := S.V (n+1) z) (a := S.acc n z) (b := S.acc (n+1) z)
    (time_step (τ := τ) n) S.τpos hb (S.kick n hn z)
    (S.force_error (Nat.le_of_lt hn) z) (S.force_error hn z) (loc n hn z).2

def residualRate (w : Reference k T γ) (h R : ℝ) :=
  k.stability w.L * (w.H * h ^ γ) + 2*R

def Lambda (w : Reference k T γ) := 1 + k.stability w.L

theorem positiveLambda (w : Reference k T γ) : 0 ≤ Lambda w :=
  add_nonneg zero_le_one (k.stability_pos w.lpos)

theorem residualRate_nonneg {R : ℝ} (h₀ : 0 ≤ h) (hr : 0 ≤ R) :
    0 ≤ residualRate w h R := by
  have := w.pos
  have := k.stability_pos w.lpos
  unfold residualRate
  positivity

def Advance (θ L R : ℝ) : Prop :=
  ∀ n < N, S.total (n+1) ≤ S.total n + τ*((1-θ)*(L*S.total n)+θ*(L*S.total (n+1))+R)

theorem thetaAdvance {θ R : ℝ} (A : Scheme w N τ h θ θ) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (loc : A.Local R) : A.Advance θ (Lambda w) (residualRate w h R) := by
  intro n hn
  apply ciSup_le
  intro z
  have u := A.movement hn z hθ loc
  have v := A.acceleration hn z hθ loc
  have h₁ : A.ev n z ≤ A.total n :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (A.point (Nat.le_of_lt hn) z)
  have h₂ : A.ev (n+1) z ≤ A.total (n+1) :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (A.point hn z)
  unfold Lambda residualRate
  linarith only [u,v,A.point (Nat.le_of_lt hn) z,
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg A.τpos (sub_nonneg.mpr hθ.2)),
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg A.τpos hθ.1)]

theorem forwardAdvance {R : ℝ} (A : Scheme w N τ h 1 0)
    (hr : 0 ≤ R) (loc : A.Local R) :
    A.Advance 0 ((1+T) * Lambda w) ((1+T) * residualRate w h R) := by
  intro n hn
  apply ciSup_le
  intro z
  have u := A.movement hn z (right_mem_Icc.mpr zero_le_one) loc
  have v := A.acceleration hn z (left_mem_Icc.mpr zero_le_one) loc
  simp only [sub_self, sub_zero, one_mul, zero_mul, add_zero, zero_add] at u v ⊢
  have h₁ : A.ev n z ≤ A.total n :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (A.point (Nat.le_of_lt hn) z)
  have h₂ := A.nonneg (Nat.le_of_lt hn)
  have h₃ := k.stability_pos w.lpos
  have h₄ := w.pos
  have h₅ := A.mesh
  have g : A.ev (n+1) z ≤ A.total n +
      T*(k.stability w.L * (A.total n + w.H*h^γ) + R) :=
    v.trans (add_le_add h₁ (mul_le_mul_of_nonneg_right A.step (by positivity)))
  have hT := A.τpos.trans A.step
  unfold Lambda residualRate
  linarith only [u,v,A.point (Nat.le_of_lt hn) z, mul_le_mul_of_nonneg_left g A.τpos,
    mul_nonneg A.τpos (mul_nonneg hT (add_nonneg h₂ hr))]

theorem accumulated {θ L R : ℝ} (step : S.Advance θ L R)
    (hl : 0 ≤ L) (hr : 0 ≤ R) (small : τ*θ*L ≤ 1/2) :
    ∀ n ≤ N, S.total n ≤ Real.exp (time τ n * (L / (1/2))) *
      (time τ n * (R / (1/2))) := by
  intro n
  induction n with
  | zero => intro; simp [time, S.init]
  | succ n ih =>
    intro hn
    have h := Nat.le_of_lt hn
    have a := NonLocalLib.Application.P12Theta.absorb (S.nonneg h) S.τpos hl hr
      (by norm_num : (0:ℝ) < 1/2) (by linarith only [small]) (step n hn)
    have t₀ := (S.inside h).1
    have hτ := S.τpos
    have g : 1 ≤ Real.exp (time τ n * (L / (1/2))) := Real.one_le_exp_iff.mpr (by positivity)
    refine a.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (ih h) (le_mul_of_one_le_left (by positivity : 0 ≤ τ*(R/(1/2))) g))
      (Real.exp_pos _).le).trans_eq ?_)
    rw [show time τ (n+1) = τ + time τ n by unfold time; rw [Nat.cast_succ]; ring,
      add_mul, Real.exp_add]
    ring

def reconstructionBound (T L R H h γ : ℝ) :=
  Real.exp (T * (L / (1/2))) * (T * (R / (1/2))) + H * h ^ γ

def spatial (D : Set (Space d)) (f : Space d → Space d) :=
  Real.sqrt (∫ x in D, ‖f x‖^2)

def error (D : Set (Space d)) (n : ℕ) :=
  spatial D (fun z => S.U n z - w.x (time τ n) z) +
  spatial D (fun z => S.V n z - w.v (time τ n) z)

private theorem spatial_bound {D : Set (Space d)} [IsFiniteMeasure (volume.restrict D)]
    {f : Space d → Space d} (m : Measurable f) {L : ℝ} (hl : 0 ≤ L) (e : ∀ z, ‖f z‖ ≤ L) :
    spatial D f ≤ Real.sqrt (volume.real D) * L := by
  have b (z : Space d) : ‖f z‖^2 ≤ L^2 := pow_le_pow_left₀ (norm_nonneg _) (e z) 2
  have i : Integrable (fun z => ‖f z‖^2) (volume.restrict D) := by
    apply (integrable_const (L^2)).mono' (m.norm.pow_const (2 : ℕ)).aestronglyMeasurable
    refine .of_forall fun z => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact b z
  refine (Real.sqrt_le_sqrt (integral_mono i (integrable_const (L^2)) b)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Real.sqrt_mul measureReal_nonneg, Real.sqrt_sq hl]

theorem estimate {D : Set (Space d)} [IsFiniteMeasure (volume.restrict D)]
    {θ L R : ℝ} (step : S.Advance θ L R)
    (hl : 0 ≤ L) (hr : 0 ≤ R) (small : τ*θ*L ≤ 1/2) :
    ∀ n ≤ N, S.error D n ≤
      2 * Real.sqrt (volume.real D) * reconstructionBound T L R w.H h γ := by
  intro n hn
  have ht := S.inside hn
  have ht₀ := ht.1.trans ht.2
  let B := reconstructionBound T L R w.H h γ
  have hH := w.pos
  have hh := S.mesh
  have hp : 0 ≤ B := by unfold B reconstructionBound; positivity
  have e : S.total n + w.H * h ^ γ ≤ B := by
    apply add_le_add _ le_rfl
    refine (S.accumulated step hl hr small n hn).trans ?_
    have hs := ht.1
    apply mul_le_mul _ _ (by positivity) (Real.exp_pos _).le
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 (by positivity))
    · exact mul_le_mul_of_nonneg_right ht.2 (by positivity)
  have b (z : Space d) := (S.reconstruct hn z).trans e
  have u : Measurable (fun z => S.U n z - w.x (time τ n) z) := (S.mU n hn).sub (w.mx _ ht)
  have v : Measurable (fun z => S.V n z - w.v (time τ n) z) := (S.mV n hn).sub (w.mv _ ht)
  have i := spatial_bound (D := D) u hp (fun z => (le_add_of_nonneg_right (norm_nonneg _)).trans (b z))
  have j := spatial_bound (D := D) v hp (fun z => (le_add_of_nonneg_left (norm_nonneg _)).trans (b z))
  exact (add_le_add i j).trans_eq (by unfold B; ring)

def upper (D : Set (Space d)) (w : Reference k T γ)
    (L a C : ℝ) (q : ℕ) (p : ℝ × ℝ) :=
  2 * Real.sqrt (volume.real D) *
    reconstructionBound T L (a * residualRate w p.2 (C*p.1^q)) w.H p.2 γ

/-- For fixed horizon, this bound tends to zero jointly with the two
mesh widths. Its integer exponent is the time order. -/
theorem tends {D : Set (Space d)} {L a C : ℝ} {q : ℕ} (hq : q ≠ 0) :
    Tendsto (upper D w L a C q) (𝓝 (0,0)) (𝓝 0) := by
  have h : Continuous (fun p : ℝ × ℝ => p.2 ^ γ) :=
    continuous_snd.rpow_const (fun _ => Or.inr w.γpos.le)
  have c : Continuous (upper D w L a C q) := by
    unfold upper reconstructionBound residualRate
    have r : Continuous (fun p : ℝ × ℝ => k.stability w.L * (w.H * p.2 ^ γ) +
        2 * (C * p.1 ^ q)) :=
      (continuous_const.mul (continuous_const.mul h)).add
        (continuous_const.mul (continuous_const.mul (continuous_fst.pow q)))
    exact continuous_const.mul ((continuous_const.mul
      (continuous_const.mul ((continuous_const.mul r).div_const _))).add (continuous_const.mul h))
  simpa [upper, reconstructionBound, residualRate, Real.zero_rpow w.γpos.ne', hq] using
    (c.tendsto ((0,0) : ℝ × ℝ))

-- claim: P12-t3@2
/-- Velocity-first rule (14)–(15). The exponential constant depends
on the fixed horizon, not on the mesh or number of steps. -/
theorem forward {D : Set (Space d)} [IsFiniteMeasure (volume.restrict D)]
    (A : Scheme w N τ h 1 0) :
    A.Local (w.M*τ) ∧
    (∀ n ≤ N, A.error D n ≤ upper D w ((1+T)*Lambda w) (1+T) w.M 1 (τ,h)) ∧
    Tendsto (upper D w ((1+T)*Lambda w) (1+T) w.M 1) (𝓝 (0,0)) (𝓝 0) := by
  have ht := A.τpos.trans A.step
  have r := mul_nonneg w.mpos A.τpos
  have loc := A.local_first (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  refine ⟨loc, ?_, tends one_ne_zero⟩
  have h := A.estimate (D := D) (A.forwardAdvance r loc)
    (mul_nonneg (by positivity) (positiveLambda w))
    (mul_nonneg (by positivity) (residualRate_nonneg A.mesh r))
    (by norm_num)
  simpa only [upper, pow_one] using h

#print axioms forward

-- claim: P12-t4@2
/-- Rule (18)–(19). Both the first-order estimate and the improvement
at the trapezoidal weight follow from exact path derivatives. -/
theorem theta {D : Set (Space d)} [IsFiniteMeasure (volume.restrict D)]
    {θ : ℝ} (A : Scheme w N τ h θ θ) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (small : τ*θ*Lambda w ≤ 1/2) :
    A.Local (w.M*τ) ∧
    (∀ n ≤ N, A.error D n ≤ upper D w (Lambda w) 1 w.M 1 (τ,h)) ∧
    Tendsto (upper D w (Lambda w) 1 w.M 1) (𝓝 (0,0)) (𝓝 0) ∧
    (θ = 1/2 → ∀ Q : Third w,
      A.Local (Q.M*τ^2) ∧
      (∀ n ≤ N, A.error D n ≤ upper D w (Lambda w) 1 Q.M 2 (τ,h)) ∧
      Tendsto (upper D w (Lambda w) 1 Q.M 2) (𝓝 (0,0)) (𝓝 0)) := by
  have loc := A.local_first hθ hθ
  refine ⟨loc, ?_, tends one_ne_zero, ?_⟩
  · have h := A.estimate (D := D) (A.thetaAdvance hθ loc) (positiveLambda w)
      (residualRate_nonneg A.mesh (mul_nonneg w.mpos A.τpos)) small
    simpa only [upper, pow_one, one_mul] using h
  intro he Q
  subst θ
  have q := local_trapezoid Q A
  refine ⟨q, ?_, tends (by decide)⟩
  have h := A.estimate (D := D) (A.thetaAdvance hθ q) (positiveLambda w)
    (residualRate_nonneg A.mesh (mul_nonneg Q.pos (sq_nonneg _))) small
  simpa only [upper, one_mul] using h

#print axioms theta

end Scheme

end NonLocalLib.Application.P12.Cohesion

end
