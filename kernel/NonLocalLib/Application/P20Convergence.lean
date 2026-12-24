module

public import NonLocalLib.Application.P20Hydro
public import NonLocalLib.Application.P12Propagation
import Mathlib.Tactic.Module
public import NonLocalLib.Application.P20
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

namespace NonLocalLib.Application.P20.State

open NonLocalLib.Application.P12.Cohesion


/-!
# P20 · State-based finite differences, (35)–(37)

Use the exact velocity-first update, including the hydrostatic force.
The reference trajectory and its local time estimates are shared with
the tensile model. Comparing reconstructed displacements at a center
and its neighbors avoids any discrete sampling bound from L² alone.
-/

variable {d : ℕ} {k : Hydro d} {T γ : ℝ} {N : ℕ} {τ h : ℝ}

structure Exact (k : Hydro d) (T γ : ℝ) extends Reference k.toLaw T γ where
  bounded : ∀ t ∈ Icc 0 T, Hydro.Bounded (x t)

structure Sampled (w : Exact k T γ) (N : ℕ) (τ h : ℝ) where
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
    k.response (w.x (time τ n)) (node z) + load n (node z)
  iu : ∀ z, U 0 z = w.x (time τ 0) (node z)
  iv : ∀ z, V 0 z = w.v (time τ 0) (node z)
  move : ∀ n < N, ∀ z, U (n+1) z - U n z = τ • V (n+1) z
  kick : ∀ n < N, ∀ z, V (n+1) z - V n z = τ •
    (k.response (U n) (node z) + load n (node z))

namespace Sampled

variable {w : Exact k T γ} (S : Sampled w N τ h)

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

def acc (n : ℕ) (z : Space d) := k.response (S.U n) (S.node z) + S.load n (S.node z)

theorem force_error {n : ℕ} (hn : n ≤ N) (z : Space d) :
    ‖S.acc n z - w.a (time τ n) (S.node z)‖ ≤
      k.rate w.L * (S.total n + w.H * h ^ γ) := by
  rw [acc, S.law n hn z, add_sub_add_right_eq_sub]
  have ex := w.bounded _ (S.inside hn)
  have num : Hydro.Bounded (S.U n) := by
    obtain ⟨C,c⟩ := w.bounded _ (S.inside hn)
    refine ⟨S.total n + w.H * h ^ γ + C,fun y => ?_⟩
    exact (norm_le_norm_sub_add (S.U n y) (w.x (time τ n) y)).trans
      (add_le_add ((le_add_of_nonneg_right (norm_nonneg _)).trans (S.reconstruct hn y)) (c y))
  apply k.changeForce w.moment w.lpos w.lip (S.mU n hn) (w.mx _ (S.inside hn)) num ex _ (S.node z)
  exact fun y => (le_add_of_nonneg_right (norm_nonneg _)).trans (S.reconstruct hn y)

/-- Residual bound for exact paths at both endpoints of every step. -/
def Local (R : ℝ) : Prop :=
  ∀ n < N, ∀ z : Space d,
    ‖residual 1 (fun t => w.x t (S.node z)) (fun t => w.v t (S.node z))
      (time τ n) (time τ (n+1))‖ ≤ τ*R ∧
    ‖residual 0 (fun t => w.v t (S.node z)) (fun t => w.a t (S.node z))
      (time τ n) (time τ (n+1))‖ ≤ τ*R

private theorem time_step (n : ℕ) : time τ (n+1) - time τ n = τ := by
  unfold time
  rw [Nat.cast_succ]
  ring

theorem local_first :
    S.Local (w.M*τ) := by
  intro n hn z
  have hs := (S.inside (Nat.le_of_lt hn)).1
  have ht := (S.inside hn).2
  have hst := sub_nonneg.mp ((S.τpos).trans_eq (time_step n).symm)
  have e : w.M * (time τ (n+1) - time τ n)^2 = τ * (w.M*τ) := by rw [time_step]; ring
  refine ⟨(firstOrder hs ht hst (w.dx _) (w.dv _) w.mpos
    (fun r hr => (w.time r hr _).1) (right_mem_Icc.mpr zero_le_one)).trans_eq e, ?_⟩
  exact (firstOrder hs ht hst (w.dv _) (w.da _) w.mpos
    (fun r hr => (w.time r hr _).2) (left_mem_Icc.mpr zero_le_one)).trans_eq e

private theorem diff {θ A R s t : ℝ} (ht : t-s = τ) (hτ : 0 ≤ τ)
    {x v : ℝ → Space d} {u y a : Space d} (move : y-u = τ • a)
    (ha : ‖a-weighted θ (v s) (v t)‖ ≤ A)
    (defect : ‖residual θ x v s t‖ ≤ τ*R) :
    ‖y-x t‖ ≤ ‖u-x s‖ + τ*(A+R) := by
  have e : y-x t = (u-x s) + τ • (a-weighted θ (v s) (v t)) - residual θ x v s t := by
    rw [NonLocalLib.Application.P12.Cohesion.residual,ht,show y = u + τ • a by rw [← move,add_comm,sub_add_cancel]]
    module
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) defect).trans ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hτ]
  linarith only [mul_le_mul_of_nonneg_left ha hτ]

def spatialRate (w : Exact k T γ) (h τ : ℝ) :=
  k.rate w.L * (w.H * h ^ γ) + 2*(w.M*τ)

def speed (w : Exact k T γ) := (1+T) * (1+k.rate w.L)

theorem advance (loc : S.Local (w.M*τ)) {n : ℕ} (hn : n < N) :
    S.total (n+1) ≤ S.total n + τ*(speed w*S.total n + (1+T)*spatialRate w h τ) := by
  apply ciSup_le
  intro z
  have u : S.ex (n+1) z ≤ S.ex n z + τ*(S.ev (n+1) z + w.M*τ) := by
    refine diff (θ := 1) (R := w.M*τ) (A := S.ev (n+1) z)
      (x := fun t => w.x t (S.node z)) (v := fun t => w.v t (S.node z))
      (u := S.U n z) (y := S.U (n+1) z) (a := S.V (n+1) z)
      (time_step (τ := τ) n) S.τpos (S.move n hn z) ?_ (loc n hn z).1
    simp [weighted,ev]
  have v : S.ev (n+1) z ≤ S.ev n z +
      τ*(k.rate w.L * (S.total n + w.H*h^γ) + w.M*τ) := by
    refine diff (θ := 0) (R := w.M*τ) (A := k.rate w.L * (S.total n + w.H*h^γ))
      (x := fun t => w.v t (S.node z)) (v := fun t => w.a t (S.node z))
      (u := S.V n z) (y := S.V (n+1) z) (a := S.acc n z)
      (time_step (τ := τ) n) S.τpos (S.kick n hn z) ?_ (loc n hn z).2
    simpa only [weighted,sub_zero,one_smul,zero_smul,add_zero] using
      S.force_error (Nat.le_of_lt hn) z
  have h₁ : S.ev n z ≤ S.total n :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (S.point (Nat.le_of_lt hn) z)
  have h₂ := S.nonneg (Nat.le_of_lt hn)
  have h₃ := k.rate_pos w.lpos
  have h₄ := w.pos
  have h₅ := S.mesh
  have h₆ := mul_nonneg w.mpos S.τpos
  have g : S.ev (n+1) z ≤ S.total n +
      T*(k.rate w.L * (S.total n + w.H*h^γ) + w.M*τ) :=
    v.trans (add_le_add h₁ (mul_le_mul_of_nonneg_right S.step (by positivity)))
  have hT := S.τpos.trans S.step
  unfold speed spatialRate
  linarith only [u,v,S.point (Nat.le_of_lt hn) z,mul_le_mul_of_nonneg_left g S.τpos,
    mul_nonneg S.τpos (mul_nonneg hT (add_nonneg h₂ h₆))]

theorem accumulated {L R : ℝ}
    (step : ∀ n < N, S.total (n+1) ≤ S.total n + τ*(L*S.total n + R))
    (hl : 0 ≤ L) (hr : 0 ≤ R) :
    ∀ n ≤ N, S.total n ≤ Real.exp (time τ n * L) * (time τ n * R) := by
  intro n
  induction n with
  | zero => intro; simp [time,S.init]
  | succ n ih =>
    intro hn
    have h := Nat.le_of_lt hn
    have ht := (S.inside h).1
    have p := S.τpos
    have g : 1 ≤ Real.exp (time τ n * L) := Real.one_le_exp_iff.mpr (by positivity)
    have j : 1 ≤ Real.exp (τ*L) := Real.one_le_exp_iff.mpr (by positivity)
    have e : S.total n + τ*(L*S.total n + R) ≤ Real.exp (τ*L)*(S.total n + τ*R) := by
      linarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (τ*L)) (S.nonneg h),
        mul_le_mul_of_nonneg_right j (mul_nonneg p hr)]
    refine (step n hn).trans (e.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (ih h) (le_mul_of_one_le_left (mul_nonneg p hr) g))
      (Real.exp_pos _).le).trans_eq ?_))
    rw [show time τ (n+1) = τ + time τ n by unfold time; rw [Nat.cast_succ]; ring,
      add_mul,Real.exp_add]
    ring

def reconstructionBound (T L R H h γ : ℝ) := Real.exp (T*L) * (T*R) + H*h^γ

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
    {L R : ℝ}
    (step : ∀ n < N, S.total (n+1) ≤ S.total n + τ*(L*S.total n + R))
    (hl : 0 ≤ L) (hr : 0 ≤ R) :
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
    refine (S.accumulated step hl hr n hn).trans ?_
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

def upper (D : Set (Space d)) (w : Exact k T γ) (p : ℝ × ℝ) :=
  2 * Real.sqrt (volume.real D) *
    reconstructionBound T (speed w) ((1+T) * spatialRate w p.2 p.1) w.H p.2 γ

theorem tends {D : Set (Space d)} :
    Tendsto (upper D w) (𝓝 (0,0)) (𝓝 0) := by
  have h : Continuous (fun p : ℝ × ℝ => p.2 ^ γ) :=
    continuous_snd.rpow_const (fun _ => Or.inr w.γpos.le)
  have c : Continuous (upper D w) := by
    unfold upper reconstructionBound spatialRate
    have r : Continuous (fun p : ℝ × ℝ => k.rate w.L * (w.H * p.2 ^ γ) +
        2 * (w.M * p.1)) :=
      (continuous_const.mul (continuous_const.mul h)).add
        (continuous_const.mul (continuous_const.mul continuous_fst))
    exact continuous_const.mul ((continuous_const.mul
      (continuous_const.mul (continuous_const.mul r))).add (continuous_const.mul h))
  simpa [upper,reconstructionBound,spatialRate,Real.zero_rpow w.γpos.ne'] using
    (c.tendsto ((0,0) : ℝ × ℝ))

-- claim: P20-t3@1
/-- Theorem 3, (35)–(37), pp. 10–11. The sum of both reconstructed
L² errors is bounded uniformly over the time grid. For fixed horizon
the bound is linear in the time step and in the spatial Hölder power.
The two constitutive constants use bounds on the second derivatives
of the tensile and hydrostatic potentials. -/
theorem forward {D : Set (Space d)} [IsFiniteMeasure (volume.restrict D)] :
    S.Local (w.M*τ) ∧
    (∀ n ≤ N, S.error D n ≤ upper D w (τ,h)) ∧
    Tendsto (upper D w) (𝓝 (0,0)) (𝓝 0) := by
  have ht := S.τpos.trans S.step
  have r := mul_nonneg w.mpos S.τpos
  have k₀ := k.rate_pos w.lpos
  have q := w.pos
  have p := S.mesh
  refine ⟨S.local_first, ?_, tends⟩
  exact S.estimate (fun _ hn => S.advance S.local_first hn)
    (by unfold speed; positivity)
    (by unfold spatialRate; positivity)

#print axioms forward

end Sampled

end NonLocalLib.Application.P20.State
end
