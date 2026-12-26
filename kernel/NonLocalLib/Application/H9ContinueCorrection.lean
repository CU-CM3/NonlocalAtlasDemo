module

public import NonLocalLib.Application.H9ContinueMoments
public import NonLocalLib.Application.H9ContinueSector
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Starting corrections, Taylor modes and finite remainders

In a sum indexed by i = 0, …, m−1, the paper's index is ℓ = i+1.
The data D i are f^(ℓ)(0) in (7), and f^(ℓ−1)(0) in (26).
The integer p is 1 for the former and 0 for the latter.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {k n m N : ℕ} {τ δ R θ : ℝ}

def noInitial (a : ℕ → ℂ) (j : ℕ) := if j = 0 then 0 else a j

def correction (k : ℕ) (a : ℕ → ℂ) := prefixSum (noInitial a) (k-1)

def start (k : ℕ) (a : ℕ → ℂ) := startup (k-1) (noInitial a)

theorem start_zero (k : ℕ) (a : ℕ → ℂ) : start k a 0 = 0 := by
  simp [start,startup,noInitial]

theorem start_pos (hk : 1 ≤ k) (a : ℕ → ℂ) {j : ℕ} (hj : 0 < j) :
    start k a j = if j < k then a j else 0 := by
  have he : j ≤ k-1 ↔ j < k := by omega
  simp [start,startup,noInitial,hj.ne',he]

theorem start_expansion (k n : ℕ) (a : ℕ → ℂ) :
    Expansion n (correction k a) (start k a) :=
  Expansion.startup _ _ _

theorem prefix_entire (a : ℕ → E) (n : ℕ) (D : Set ℂ) :
    DifferentiableOn ℂ (prefixSum a n) D := by
  apply DifferentiableOn.fun_sum
  intro i _
  exact (differentiableOn_id.pow i).smul_const _

def constantTransform (k : ℕ) (a : ℕ → ℂ) (Y : E) (z : ℂ) :=
  (z/(1-z)+correction k a z) • Y

def constantSample (k : ℕ) (a : ℕ → ℂ) (Y : E) (j : ℕ) :=
  (switched j + start k a j) • Y

theorem constant_expansion (k n : ℕ) (a : ℕ → ℂ) (Y : E) :
    Expansion n (constantTransform k a Y) (constantSample k a Y) :=
  ((expansion_switched n).add (start_expansion k n a)).apply_const Y

theorem Sector.constant_diff (g : Sector τ δ R θ) (k : ℕ) (a : ℕ → ℂ) (Y : E) :
    DifferentiableOn ℂ (constantTransform k a Y) (sheet τ δ R θ) := by
  have h : DifferentiableOn ℂ (fun z => z/(1-z)) (sheet τ δ R θ) :=
    differentiableOn_id.div ((differentiableOn_const _).sub differentiableOn_id)
      (fun _ hz => sub_ne_zero.mpr (Ne.symm (g.no_pole hz)))
  exact (h.fun_add (prefix_entire _ _ _)).smul_const _

def taylorScale (τ : ℝ) (i : ℕ) : ℂ := (τ:ℂ)^(i+1) / ((i+1).factorial:ℂ)

def taylorTransform (τ : ℝ) (m : ℕ) (D : ℕ → E) (z : ℂ) :=
  ∑ i ∈ range m, taylorScale τ i • (moment (i+1) z • D i)

def taylorSample (τ : ℝ) (m : ℕ) (D : ℕ → E) (j : ℕ) :=
  ∑ i ∈ range m, taylorScale τ i • ((j:ℂ)^(i+1) • D i)

theorem taylor_zero (τ : ℝ) (m : ℕ) (D : ℕ → E) : taylorSample τ m D 0 = 0 := by
  simp [taylorSample]

theorem taylor_expansion (τ : ℝ) (m n : ℕ) (D : ℕ → E) :
    Expansion n (taylorTransform τ m D) (taylorSample τ m D) := by
  apply Expansion.finite_sum
  intro i _
  exact ((expansion_moment (i+1) n).apply_const (D i)).scale (taylorScale τ i)

theorem Sector.taylor_diff (g : Sector τ δ R θ) (m : ℕ) (D : ℕ → E) :
    DifferentiableOn ℂ (taylorTransform τ m D) (sheet τ δ R θ) := by
  apply DifferentiableOn.fun_sum
  intro i _
  exact (((moment_differentiable _).mono g.no_pole).smul_const (D i)).const_smul _

def startTransform (τ : ℝ) (k m p : ℕ) (b : ℕ → ℕ → ℂ) (D : ℕ → E) (z : ℂ) :=
  ∑ i ∈ range m, (τ:ℂ)^(i+p) • (correction k (b (i+1)) z • D i)

def startSample (τ : ℝ) (k m p : ℕ) (b : ℕ → ℕ → ℂ) (D : ℕ → E) (j : ℕ) :=
  ∑ i ∈ range m, (τ:ℂ)^(i+p) • (start k (b (i+1)) j • D i)

theorem starts_zero (τ : ℝ) (k m p : ℕ) (b : ℕ → ℕ → ℂ) (D : ℕ → E) :
    startSample τ k m p b D 0 = 0 := by
  simp [startSample,start_zero]

theorem starts_expansion (τ : ℝ) (k m p n : ℕ) (b : ℕ → ℕ → ℂ) (D : ℕ → E) :
    Expansion n (startTransform τ k m p b D) (startSample τ k m p b D) := by
  apply Expansion.finite_sum
  intro i _
  exact ((start_expansion k n (b (i+1))).apply_const (D i)).scale _

theorem starts_diff (τ : ℝ) (k m p : ℕ) (b : ℕ → ℕ → ℂ) (D : ℕ → E) (U : Set ℂ) :
    DifferentiableOn ℂ (startTransform τ k m p b D) U := by
  apply DifferentiableOn.fun_sum
  intro i _
  exact ((prefix_entire _ _ _).smul_const (D i)).const_smul _

def velocityTransform (τ : ℝ) (k : ℕ) (c : ℕ → ℂ) (Y : E) (z : ℂ) :=
  (τ:ℂ) • ((moment 1 z+correction k c z) • Y)

def velocitySample (τ : ℝ) (k : ℕ) (c : ℕ → ℂ) (Y : E) (j : ℕ) :=
  (τ:ℂ) • (((j:ℂ)+start k c j) • Y)

theorem velocity_expansion (τ : ℝ) (k n : ℕ) (c : ℕ → ℂ) (Y : E) :
    Expansion n (velocityTransform τ k c Y) (velocitySample τ k c Y) := by
  have h : Expansion n (moment 1) (fun j => (j:ℂ)) := by
    simpa only [pow_one] using expansion_moment 1 n
  exact ((h.add (start_expansion k n c)).apply_const Y).scale _

theorem Sector.velocity_diff (g : Sector τ δ R θ) (k : ℕ) (c : ℕ → ℂ) (Y : E) :
    DifferentiableOn ℂ (velocityTransform τ k c Y) (sheet τ δ R θ) :=
  ((((moment_differentiable 1).mono g.no_pole).fun_add (prefix_entire _ _ _)).smul_const _).const_smul _

#print axioms taylor_expansion

end NonLocalLib.Application.H9Continue
