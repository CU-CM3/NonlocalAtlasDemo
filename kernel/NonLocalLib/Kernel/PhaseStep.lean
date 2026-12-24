module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A velocity-first time step and fixed-horizon error bounds

Update velocity from the force at the old displacement, then update
displacement from the new velocity. Measuring displacement and velocity
errors by a sum of norms keeps the two factors (1 + τ L) and (1 + τ)
separate. This yields an exponential bound without dividing by 1 − τ.
-/

@[expose] public section

open Real

noncomputable section

namespace NonLocalLib.Kernel.PhaseStep

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {τ L R J T : ℝ} {F : H → H} {x y : H × H}

def error (x y : H × H) : ℝ := ‖x.1 - y.1‖ + ‖x.2 - y.2‖

def kick (τ : ℝ) (F : H → H) (x : H × H) : H × H :=
  (x.1, x.2 + τ • F x.1)

def drift (τ : ℝ) (x : H × H) : H × H :=
  (x.1 + τ • x.2, x.2)

def step (τ : ℝ) (F : H → H) (x : H × H) : H × H :=
  drift τ (kick τ F x)

/-- The two unscaled residuals use opposite time levels. -/
def defect (τ : ℝ) (F : H → H) (x y : H × H) : ℝ :=
  ‖y.1 - (x.1 + τ • y.2)‖ + ‖y.2 - (x.2 + τ • F x.1)‖

omit [NormedSpace ℝ H] in
theorem error_nonneg (x y : H × H) : 0 ≤ error x y := add_nonneg (norm_nonneg _) (norm_nonneg _)

omit [NormedSpace ℝ H] in
theorem triangle (x y z : H × H) : error x z ≤ error x y + error y z := by
  unfold error
  linarith [norm_sub_le_norm_sub_add_norm_sub x.1 y.1 z.1,
    norm_sub_le_norm_sub_add_norm_sub x.2 y.2 z.2]

theorem increment (hτ : 0 ≤ τ) (u v a b : H) :
    ‖u + τ • a - (v + τ • b)‖ ≤ ‖u - v‖ + τ * ‖a - b‖ := by
  rw [add_sub_add_comm, ← smul_sub]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hτ])

theorem kick_error (hτ : 0 ≤ τ) (hL : 0 ≤ L)
    (hf : ‖F x.1 - F y.1‖ ≤ L * ‖x.1 - y.1‖) :
    error (kick τ F x) (kick τ F y) ≤ (1 + τ * L) * error x y := by
  simp only [error, kick]
  have hi := increment hτ x.2 y.2 (F x.1) (F y.1)
  linarith [mul_le_mul_of_nonneg_left hf hτ,
    mul_nonneg (mul_nonneg hτ hL) (norm_nonneg (x.2 - y.2))]

theorem drift_error (hτ : 0 ≤ τ) (x y : H × H) :
    error (drift τ x) (drift τ y) ≤ (1 + τ) * error x y := by
  simp only [error, drift]
  linarith [increment hτ x.1 y.1 x.2 y.2, mul_nonneg hτ (norm_nonneg (x.1 - y.1))]

theorem defect_error (hτ : 0 ≤ τ) (F : H → H) (x y : H × H) :
    error (step τ F x) y ≤ (1 + τ) * defect τ F x y := by
  let z := (x.1, y.2)
  apply (triangle (step τ F x) (drift τ z) y).trans
  have hi := drift_error hτ (kick τ F x) z
  change error (drift τ (kick τ F x)) (drift τ z) + _ ≤ _
  apply (add_le_add_left hi _).trans
  simp only [error, kick, drift, z, defect, sub_self, norm_zero, zero_add, add_zero,
    norm_sub_rev (x.2 + τ • F x.1) y.2, norm_sub_rev (x.1 + τ • y.2) y.1]
  linarith [mul_nonneg hτ (norm_nonneg (y.1 - (x.1 + τ • y.2)))]

/-- One-step estimate using only the force difference for the two
attained displacements. R bounds the sum of residuals per unit time. -/
theorem compare (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hf : ‖F x.1 - F y.1‖ ≤ L * ‖x.1 - y.1‖) {z : H × H}
    (hd : defect τ F y z ≤ τ * R) :
    error (step τ F x) z ≤ exp (τ * (1 + L)) * (error x y + τ * R) := by
  have hs : error (step τ F x) (step τ F y) ≤ (1 + τ) * ((1 + τ * L) * error x y) :=
    (drift_error hτ _ _).trans
      (mul_le_mul_of_nonneg_left (kick_error hτ hL hf) (by positivity))
  have hd' := (defect_error hτ F y z).trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have h1 : 1 + τ ≤ exp τ := by simpa only [add_comm] using Real.add_one_le_exp τ
  have h2 : 1 + τ * L ≤ exp (τ * L) := by
    simpa only [add_comm] using Real.add_one_le_exp (τ * L)
  refine ((triangle (step τ F x) (step τ F y) z).trans (add_le_add hs hd')).trans ?_
  calc
    _ ≤ (1 + τ) * (1 + τ * L) * (error x y + τ * R) := by
      linarith [mul_nonneg (mul_nonneg (show 0 ≤ 1 + τ by positivity)
        (mul_nonneg hτ hL)) (mul_nonneg hτ hR)]
    _ ≤ exp τ * exp (τ * L) * (error x y + τ * R) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity))
        (add_nonneg (error_nonneg _ _) (by positivity))
    _ = _ := by rw [← exp_add, mul_add τ 1 L, mul_one]

variable {n N : ℕ} {A : ℕ → H → H} {u p w : ℕ → H × H}

/-- Propagate the error relative to a projected trajectory. The factor
exp(τ(1+L)) multiplies the initial discrepancy and every local defect. -/
theorem propagate (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hu : ∀ k < N, u (k+1) = step τ (A k) (u k))
    (hf : ∀ k < N, ‖A k (u k).1 - A k (p k).1‖ ≤ L * ‖(u k).1 - (p k).1‖)
    (hd : ∀ k < N, defect τ (A k) (p k) (p (k+1)) ≤ τ * R) (hn : n ≤ N) :
    error (u n) (p n) ≤ exp ((n : ℝ) * τ * (1 + L)) *
      (error (u 0) (p 0) + (n : ℝ) * τ * R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hu n hn]
    refine (compare hτ hL hR (hf n hn) (hd n hn)).trans ?_
    have he : 1 ≤ exp ((n : ℝ) * τ * (1 + L)) := Real.one_le_exp_iff.mpr (by positivity)
    have hr := le_mul_of_one_le_left (mul_nonneg hτ hR) he
    refine (mul_le_mul_of_nonneg_left
      (add_le_add (ih (Nat.le_of_succ_le hn)) hr) (exp_pos _).le).trans_eq ?_
    rw [Nat.cast_succ, show ((n : ℝ) + 1) * τ * (1 + L) =
      τ * (1 + L) + (n : ℝ) * τ * (1 + L) by ring, exp_add]
    ring

/-- Transfer the stability estimate from projected states to the actual
solution samples, retaining an independent projection term J. -/
theorem uniform (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hR : 0 ≤ R) (hT : (N : ℝ) * τ ≤ T)
    (hu : ∀ k < N, u (k+1) = step τ (A k) (u k))
    (hf : ∀ k < N, ‖A k (u k).1 - A k (p k).1‖ ≤ L * ‖(u k).1 - (p k).1‖)
    (hd : ∀ k < N, defect τ (A k) (p k) (p (k+1)) ≤ τ * R)
    (hw : ∀ k ≤ N, error (p k) (w k) ≤ J) :
    ∀ n ≤ N, error (u n) (w n) ≤ J + exp (T * (1 + L)) *
      (error (u 0) (p 0) + T * R) := by
  intro n hn
  have ht : (n : ℝ) * τ ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hτ).trans hT
  rw [add_comm J]
  refine (triangle (u n) (p n) (w n)).trans (add_le_add ?_ (hw n hn))
  refine (propagate hτ hL hR hu hf hd hn).trans ?_
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht (by positivity)))
    (add_le_add_right (mul_le_mul_of_nonneg_right ht hR) _)
    (add_nonneg (error_nonneg _ _) (by positivity)) (exp_pos _).le

open Filter Topology

omit [NormedSpace ℝ H] in
/-- A fixed positive horizon permits simultaneous refinement with arbitrary
relative rates. The time index range may grow. I is the projection constant,
and the initial discrepancy e need only tend to zero. -/
theorem fixed_horizon {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    {τ h e : ι → ℝ} {u w : ι → ℕ → H × H} {ε γ I Ct Cs : ℝ}
    (hγ : 0 < γ) (hτ : Tendsto τ l (𝓝 0)) (hh : Tendsto h l (𝓝 0))
    (he : Tendsto e l (𝓝 0))
    (hb : ∀ i, ∀ n ≤ N i, error (u i n) (w i n) ≤
      I * (h i) ^ γ + exp (T * (1 + L / ε ^ 2)) *
        (e i + T * (Ct * τ i + Cs * (h i) ^ γ / ε ^ 2))) :
    ∀ r : ℝ, 0 < r → ∀ᶠ i in l, ∀ n ≤ N i, error (u i n) (w i n) < r := by
  have hpow : Tendsto (fun i => (h i) ^ γ) l (𝓝 0) := by
    simpa [Real.zero_rpow hγ.ne'] using hh.rpow_const (p := γ) (Or.inr hγ.le)
  have hlim : Tendsto (fun i => I * (h i) ^ γ + exp (T * (1 + L / ε ^ 2)) *
        (e i + T * (Ct * τ i + Cs * (h i) ^ γ / ε ^ 2))) l (𝓝 0) := by
    simpa using (hpow.const_mul I).add ((he.add
      (((hτ.const_mul Ct).add ((hpow.const_mul Cs).div_const (ε ^ 2))).const_mul T)).const_mul
        (exp (T * (1 + L / ε ^ 2))))
  intro r hr
  filter_upwards [hlim.eventually (gt_mem_nhds hr)] with i hi
  exact fun n hn => (hb i n hn).trans_lt hi

end NonLocalLib.Kernel.PhaseStep
