module

public import NonLocalLib.Application.S13Grid
public import NonLocalLib.Application.S13Rates
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# S13 · From quantitative smoothness to error bounds for the two ETD maps

Only the terms in the sampled differential equation enter the argument.
The estimates compare the actual exponential updates to the samples.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S13Error
open NonLocalLib.Kernel.FiniteDiffusion S13 S13Grid Real Set

variable {τ A : ℝ}

theorem increase {g g' : ℝ → ℝ}
    (der : ∀ s ∈ Icc 0 τ, HasDerivAt g (g' s) s)
    (bd : ∀ s ∈ Icc 0 τ, |g' s| ≤ A) (ha : 0 ≤ A) {s : ℝ} (hs : s ∈ Icc 0 τ) :
    |g s - g 0| ≤ A*τ := by
  have q := norm_image_sub_le_of_norm_deriv_le_segment' (C := A)
    (fun t ht => (der t ht).hasDerivWithinAt)
    (fun t ht => (norm_eq_abs _).trans_le (bd t ⟨ht.1, ht.2.le⟩)) s hs
  rw [norm_eq_abs, sub_zero] at q
  exact q.trans (mul_le_mul_of_nonneg_left hs.2 ha)

/-- Subtract the tangent at the start. Both remaining endpoints and the
interior remainder are bounded using the second derivative. -/
theorem chord {g g' g'' : ℝ → ℝ}
    (der : ∀ s ∈ Icc 0 τ, HasDerivAt g (g' s) s)
    (sec : ∀ s ∈ Icc 0 τ, HasDerivAt g' (g'' s) s)
    (bd : ∀ s ∈ Icc 0 τ, |g'' s| ≤ A) (ha : 0 ≤ A) (ht : 0 < τ)
    {s : ℝ} (hs : s ∈ Icc 0 τ) :
    |(1-s/τ)*g 0 + s/τ*g τ - g s| ≤ (2*A)*τ^2 := by
  let rem := fun t => g t - t*g' 0
  have D (t) (h : t ∈ Icc 0 τ) : HasDerivAt rem (g' t - g' 0) t := by
    simpa [rem] using (der t h).fun_sub ((hasDerivAt_id' t).mul_const (g' 0))
  have est (t) (h : t ∈ Icc 0 τ) := increase D (fun _ z => increase sec bd ha z)
    (mul_nonneg ha ht.le) h
  have hs0 : 0 ≤ s/τ := div_nonneg hs.1 ht.le
  have hs1 : s/τ ≤ 1 := (div_le_one ht).mpr hs.2
  rw [show (1-s/τ)*g 0 + s/τ*g τ - g s =
    s/τ * (rem τ - rem 0) - (rem s - rem 0) by
      dsimp [rem]
      field_simp
      ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hs0]
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hs1).trans
    (est τ (right_mem_Icc.mpr ht.le))) (est s hs)).trans_eq (by ring)

variable {ι : Type*} [Fintype ι] {w : ι → ι → ℝ} {κ B R : ℝ}
  {u v : ι → ℝ}

/-- A trace of a solution on one step. The spatial derivative L is
specified by the PDE. The bounds in time are on the composite reaction.
They use one time derivative for ETD1 and two for ETDRK2. -/
structure Trace (high : Bool) (κ τ A : ℝ) (x L : ι → ℝ → ℝ) : Prop where
  box : ∀ i s, s ∈ Icc 0 τ → |x i s| ≤ 1
  pde : ∀ i s, s ∈ Icc 0 τ → HasDerivAt (x i) (L i s + x i s - x i s ^ 3) s
  smooth : ∀ i, ∃ f' : ℝ → ℝ,
    (∀ s ∈ Icc 0 τ, HasDerivAt (fun t => reaction κ (x i t)) (f' s) s) ∧
    (∀ s ∈ Icc 0 τ, |f' s| ≤ A) ∧
    (high = true → ∃ f'' : ℝ → ℝ, (∀ s ∈ Icc 0 τ, HasDerivAt f' (f'' s) s) ∧
      ∀ s ∈ Icc 0 τ, |f'' s| ≤ A)

variable {x L : ι → ℝ → ℝ} {high : Bool}

def load (w : ι → ι → ℝ) (κ : ℝ) (x L : ι → ℝ → ℝ) (i : ι) (s : ℝ) : ℝ :=
  reaction κ (x i s) + (L i s - diffusion w (fun j => x j s) i)

theorem stage (tr : Trace high κ τ A x L)
    (h₀ : ∀ i, x i 0 = u i) (h₁ : ∀ i, x i τ = v i) :
    Stage w κ τ u v (load w κ x L) := by
  refine ⟨x, fun i s hs => (tr.pde i s hs).continuousAt.continuousWithinAt, h₀, h₁, ?_⟩
  intro i s hs
  unfold load reaction
  convert tr.pde i s ⟨hs.1.le, hs.2⟩ using 1
  ring

theorem freeze (tr : Trace high κ τ A x L) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hr : 0 ≤ R) (h₀ : ∀ i, x i 0 = u i)
    (spatial : ∀ i s, s ∈ Ioc 0 τ → |L i s - diffusion w (fun j => x j s) i| ≤ B*R)
    (i : ι) (s : ℝ) (hs : s ∈ Ioc 0 τ) :
    |reaction κ (u i) - load w κ x L i s| ≤ (B+2*A)*(R+τ) := by
  obtain ⟨g,der,bd,_⟩ := tr.smooth i
  have est : |reaction κ (x i s) - reaction κ (x i 0)| ≤ A*τ :=
    increase der bd ha ⟨hs.1.le,hs.2⟩
  have ht := hs.1.trans_le hs.2
  rw [← h₀ i, load, ← sub_sub]
  rw [abs_sub_comm] at est
  exact (abs_sub _ _).trans ((add_le_add est (spatial i s hs)).trans (by
    nlinarith [mul_nonneg hb ht.le,mul_nonneg ha hr,mul_nonneg ha ht.le]))

theorem reference (tr : Trace true κ τ A x L) (ht : 0 < τ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hr : 0 ≤ R)
    (h₀ : ∀ i, x i 0 = u i) (h₁ : ∀ i, x i τ = v i)
    (spatial : ∀ i s, s ∈ Ioc 0 τ → |L i s - diffusion w (fun j => x j s) i| ≤ B*R) :
    Sample w κ τ (B+2*A) R u v := by
  refine ⟨fun i => (h₀ i) ▸ tr.box i 0 (left_mem_Icc.mpr ht.le),
    fun i => (h₁ i) ▸ tr.box i τ (right_mem_Icc.mpr ht.le),
    load w κ x L, stage tr h₀ h₁, freeze tr ha hb hr h₀ spatial, ?_⟩
  intro i s hs
  obtain ⟨g,der,_,ss⟩ := tr.smooth i
  obtain ⟨g',sec,bd⟩ := ss rfl
  have est := chord der sec bd ha ht (s:=s) ⟨hs.1.le,hs.2⟩
  rw [← h₀ i, ← h₁ i, load, ← sub_sub]
  exact (abs_sub _ _).trans ((add_le_add est (spatial i s hs)).trans (by
    nlinarith [mul_nonneg hb (sq_nonneg τ),mul_nonneg ha hr]))

variable {N : ℕ} {X U : ℕ → ι → ℝ}

/-- The first order map is unrestricted in time. The second order map
uses one additional derivative of the sampled nonlinearity. -/
theorem error (hw : ∀ i j, 0 ≤ w i j) (hk : 2 ≤ κ) (ht : 0 < τ)
    (small : high = true → τ ≤ 1) (ha : 0 ≤ A) (hb : 0 ≤ B) (hr : 0 ≤ R)
    (init : ∀ i, |U 0 i| ≤ 1) (start : X 0 = U 0)
    (step : ∀ n, X (n+1) =
      if high then etdTwo w κ τ (X n) else etdOne w κ τ (X n))
    (sol : ∀ n < N, ∃ x L, Trace high κ τ A x L ∧ (∀ i, x i 0 = U n i) ∧
      (∀ i, x i τ = U (n+1) i) ∧
      ∀ i s, s ∈ Ioc 0 τ → |L i s - diffusion w (fun j => x j s) i| ≤ B*R) :
    ∀ i, |X N i - U N i| ≤ exp (N*τ) *
      (if high then (κ+2)*(B+2*A)*(R+τ^2) else (B+2*A)*(R+τ)) := by
  have bx := maximumBound hw hk ht X (by rwa [start]) (by
    intro n
    rw [step n]
    split
    · exact Or.inr (second w κ ht _)
    · exact Or.inl (first w κ ht _))
  have hk0 : 0 < κ := by linarith
  cases high with
  | true =>
    simp only [ite_true] at step ⊢
    apply iterate (fun n i => X n i - U n i) ht (by positivity) (by simp [start])
    intro n hn a ha' bound
    obtain ⟨z,l,tr,h₀,h₁,sp⟩ := sol n hn
    rw [step n]
    exact corrector hw hk ht (small rfl) (by positivity) hr
      (reference tr ht ha hb hr h₀ h₁ sp) (second w κ ht _) (bx n) ha' bound
  | false =>
    simp only [Bool.false_eq_true, ite_false] at step ⊢
    apply iterate (fun n i => X n i - U n i) ht (by positivity) (by simp [start])
    intro n hn a ha' bound i
    obtain ⟨z,l,tr,h₀,h₁,sp⟩ := sol n hn
    have box (j) : |U n j| ≤ 1 := by rw [← h₀]; exact tr.box j 0 (left_mem_Icc.mpr ht.le)
    have cmp : ∀ j, |etdOne w κ τ (X n) j - U (n+1) j| ≤ a + τ*(a+(B+2*A)*(R+τ)) := by
      apply Stage.linear hw hk0 ht (first w κ ht _) (stage tr h₀ h₁) ha' (by positivity) bound
      intro j s hs
      exact (abs_sub_le _ (reaction κ (U n j)) _).trans
        (add_le_add ((lip hk (bx n j) (box j)).trans
         (mul_le_mul_of_nonneg_left (bound j) (by linarith))) (freeze tr ha hb hr h₀ sp j s hs))
    rw [step n]
    linarith only [cmp i, show 0 ≤ τ^2*a by positivity]

#print axioms error

/-- Centered spatial trace on a line through a grid node. Its third
derivative, like its first, vanishes at zero. The second derivative
at zero is twice the directional Hessian of the solution. -/
def Centered (g : ℝ → ℝ) (Q K : ℝ) : Prop :=
  ∃ g₁ g₂ g₃ g₄ : ℝ → ℝ,
    g 0 = 0 ∧ g₁ 0 = 0 ∧ g₂ 0 = 2*Q ∧ g₃ 0 = 0 ∧
    ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt g (g₁ s) s ∧ HasDerivAt g₁ (g₂ s) s ∧
      HasDerivAt g₂ (g₃ s) s ∧ HasDerivAt g₃ (g₄ s) s ∧ |g₄ s| ≤ K

theorem Centered.bound {g : ℝ → ℝ} {Q K : ℝ} (h : Centered g Q K) (hk : 0 ≤ K) :
    |g 1-Q| ≤ K := by
  obtain ⟨g₁,g₂,g₃,g₄,h0,z1,z2,z3,H⟩ := h
  have b₃ (s) (hs : s ∈ Icc (0:ℝ) 1) : |g₃ s| ≤ K := by
    simpa only [z3,sub_zero,mul_one] using
      increase (fun t ht => (H t ht).2.2.2.1) (fun t ht => (H t ht).2.2.2.2) hk hs
  have b₂ (s) (hs : s ∈ Icc (0:ℝ) 1) : |g₂ s - 2*Q| ≤ K := by
    simpa only [z2,mul_one] using increase (fun t ht => (H t ht).2.2.1) b₃ hk hs
  have d₁ (s) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun t => g₁ t - 2*Q*t) (g₂ s - 2*Q) s := by
    simpa only [mul_one] using (H s hs).2.1.fun_sub ((hasDerivAt_id' s).const_mul (2*Q))
  have b₁ (s) (hs : s ∈ Icc (0:ℝ) 1) : |g₁ s - 2*Q*s| ≤ K := by
    simpa only [z1,mul_zero,sub_zero,mul_one] using increase d₁ b₂ hk hs
  have d (s) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun t => g t - Q*(t*t)) (g₁ s - 2*Q*s) s := by
    convert (H s hs).1.fun_sub (((hasDerivAt_id' s).fun_mul (hasDerivAt_id' s)).const_mul Q)
      using 1
    ring
  simpa only [h0,mul_zero,sub_zero,mul_one] using increase d b₁ hk (right_mem_Icc.mpr zero_le_one)

#print axioms Centered.bound

variable {d : ℕ} {σ : Type*} [Fintype σ]

def quad (H : Fin d → Fin d → ℝ) (y : Fin d → ℝ) : ℝ :=
  ∑ p, ∑ q, H p q * (y p * y q)

/-- A finite property of the stencil alone. It can be checked on the
coordinate monomials before choosing any solution or time step. -/
def Moment (c : σ → ℝ) (y : σ → Fin d → ℝ) (ε : ℝ) : Prop :=
  ∀ p q, ∑ k, c k * (y k p * y k q) = if p = q then ε^2 else 0

variable {c : σ → ℝ} {y : σ → Fin d → ℝ} {ε : ℝ}

theorem Moment.exactQuad (m : Moment c y ε) (H : Fin d → Fin d → ℝ) :
    ∑ k, c k * quad H (y k) = ε^2 * ∑ p, H p p := by
  unfold quad
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  calc
    _ = ∑ q, H p q * ∑ k, c k * (y k p * y k q) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ε^2 * H p p := by simp [show ∀ p q, ∑ k, c k * (y k p * y k q) = if p = q then ε^2 else 0 from m, mul_ite, mul_comm]

theorem Moment.mass (m : Moment c y ε) : ∑ k, c k * sqNorm (y k) = d * ε^2 := by
  unfold sqNorm
  simp only [Finset.mul_sum, sq]
  rw [Finset.sum_comm]
  have key (p : Fin d) : ∑ k, c k * (y k p * y k p) = ε * ε := by
    simpa [sq] using m p p
  simp [key]

theorem Moment.fourth (m : Moment c y ε) (hc : ∀ k, 0 ≤ c k)
    (small : ∀ k, sqNorm (y k) ≤ R) :
    ∑ k, c k * sqNorm (y k)^2 ≤ (d * ε^2) * R := by
  rw [← m.mass, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [sq, ← mul_assoc]
  have h : 0 ≤ sqNorm (y k) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (small k) (mul_nonneg (hc k) h)

def pair (F : (Fin d → ℝ) → ℝ) (p y : Fin d → ℝ) (t : ℝ) : ℝ :=
  F (p + t • y) + F (p - t • y) - 2 * F p

variable [DecidableEq ι]

/-- Spatial comparison with a local solution. The tensor moment
eliminates the quadratic part, including all mixed derivatives. -/
theorem spatial (move : σ → Equiv.Perm ι) (hc : ∀ k, 0 ≤ c k)
    (m : Moment c y ε) (small : ∀ k, sqNorm (y k) ≤ R) (hb : 0 ≤ B)
    (i : ι) (u : ι → ℝ) (F : (Fin d → ℝ) → ℝ) (p : Fin d → ℝ)
    (H : Fin d → Fin d → ℝ) (center : F p = u i)
    (plus : ∀ k, F (p + y k) = u (move k i))
    (minus : ∀ k, F (p - y k) = u ((move k).symm i))
    (smooth : ∀ k, Centered (pair F p (y k)) (quad H (y k)) (B*sqNorm (y k)^2)) :
    |ε^2 * ∑ j, H j j - diffusion (weights move c) u i| ≤ B * (d * ε^2) * R := by
  rw [abs_sub_comm, stencil, ← m.exactQuad H, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k, B * (c k * sqNorm (y k)^2) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (hc k), mul_left_comm B]
      have b := (smooth k).bound (mul_nonneg hb (sq_nonneg _))
      simp only [pair,one_smul,plus k,minus k,center] at b
      exact mul_le_mul_of_nonneg_left b (hc k)
    _ ≤ B * (d * ε^2) * R := by
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (m.fourth hc small) hb

#print axioms spatial

/-- Coefficients of (2.2)–(2.3) for an isotropic mesh. -/
def coef (ε δ h : ℝ) (ρ : ℝ → ℝ) (y : σ → Fin d → ℝ) : σ → ℝ :=
  fun k => coefficient ε δ ρ (fun _ => h) (y k)

-- claim: S13-result-3@2
/-- Theorem 4.3 with an explicit second-moment condition on the periodic
stencil. The conclusion holds for each leading segment of the solution.
The constant uses the directional fourth derivative, the time derivatives
of the reaction and the support bound, not inverse powers of the mesh.
No validity of a truncated stencil's moment equations is presumed. -/
theorem local_limit (move : σ → Equiv.Perm ι) (p : ι → Fin d → ℝ)
    {δ h K : ℝ} (ρ : ℝ → ℝ) (hρ : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (m : Moment (coef ε δ h ρ y) y ε)
    (radius : ∀ k, sqNorm (y k) ≤ K * (δ^2+h^2))
    (hk : 2 ≤ κ) (ht : 0 < τ) (small : high = true → τ ≤ 1)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hk' : 0 ≤ K)
    (init : ∀ i, |U 0 i| ≤ 1) (start : X 0 = U 0)
    (step : ∀ n, X (n+1) =
      if high then etdTwo (grid move ε δ ρ (fun _ => h) y) κ τ (X n)
      else etdOne (grid move ε δ ρ (fun _ => h) y) κ τ (X n))
    (sol : ∀ n < N, ∃ (F : ℝ → (Fin d → ℝ) → ℝ) (H : ι → ℝ → Fin d → Fin d → ℝ),
      Trace high κ τ A (fun i s => F s (p i)) (fun i s => ε^2 * ∑ j, H i s j j) ∧
      (∀ i, F 0 (p i) = U n i) ∧ (∀ i, F τ (p i) = U (n+1) i) ∧
      ∀ i s, s ∈ Ioc 0 τ → ∀ k,
        F s (p i + y k) = F s (p (move k i)) ∧
        F s (p i - y k) = F s (p ((move k).symm i)) ∧
        Centered (pair (F s) (p i) (y k)) (quad (H i s) (y k)) (B * sqNorm (y k)^2)) :
    let C := B * (d * ε^2) * K + 2*A
    ∀ i, |X N i - U N i| ≤ exp (N*τ) *
      (if high then (κ+2)*C*(δ^2+h^2+τ^2) else C*(δ^2+h^2+τ)) := by
  have hc (k) : 0 ≤ coef ε δ h ρ y k := nonneg ε δ ρ hρ _ _
  refine error (weights_nonneg move hc) hk ht small ha (B := B * (d * ε^2) * K)
    (by positivity) (R := δ^2+h^2) (by positivity) init start step ?_
  intro n hn
  obtain ⟨F,H,tr,h₀,h₁,sl⟩ := sol n hn
  refine ⟨_,_,tr,h₀,h₁,?_⟩
  intro i s hs
  rw [mul_assoc (B * ((d:ℝ) * ε^2)) K]
  exact spatial move hc m radius hb i (fun j => F s (p j)) (F s) (p i) (H i s)
    rfl (fun k => (sl i s hs k).1) (fun k => (sl i s hs k).2.1) (fun k => (sl i s hs k).2.2)

#print axioms local_limit

end NonLocalLib.Application.S13Error
